'use strict';
const $ = id => document.getElementById(id);
const input = $('input'), output = $('output'), message = $('message');
const encoder = new TextEncoder();
function notify(text, error = false) {
  message.textContent = text;
  message.className = text ? `show ${error ? 'error' : 'success'}` : '';
}
function encodeBase64(text) {
  const bytes = encoder.encode(text);
  let binary = '';
  for (let i = 0; i < bytes.length; i += 8192) binary += String.fromCharCode(...bytes.subarray(i, i + 8192));
  return btoa(binary);
}
function decodeBase64(text) {
  if (!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text)) throw new Error('Base64 inválido.');
  const binary = atob(text);
  if (btoa(binary) !== text) throw new Error('Base64 inválido.');
  try { return new TextDecoder('utf-8', {fatal: true}).decode(Uint8Array.from(binary, c => c.charCodeAt(0))); }
  catch { throw new Error('El contenido decodificado no es UTF-8 válido.'); }
}
function padded(bytes, littleEndian) {
  const length = Math.ceil((bytes.length + 9) / 64) * 64;
  const buffer = new Uint8Array(length);
  buffer.set(bytes); buffer[bytes.length] = 0x80;
  const view = new DataView(buffer.buffer), bits = bytes.length * 8;
  if (littleEndian) { view.setUint32(length - 8, bits >>> 0, true); view.setUint32(length - 4, Math.floor(bits / 0x100000000), true); }
  else { view.setUint32(length - 8, Math.floor(bits / 0x100000000)); view.setUint32(length - 4, bits >>> 0); }
  return view;
}
function md5(bytes) {
  const view = padded(bytes, true);
  const shifts = [7,12,17,22,5,9,14,20,4,11,16,23,6,10,15,21];
  const constants = Array.from({length:64}, (_, i) => Math.floor(Math.abs(Math.sin(i + 1)) * 0x100000000) | 0);
  let a0=0x67452301, b0=0xefcdab89, c0=0x98badcfe, d0=0x10325476;
  for (let offset=0; offset<view.byteLength; offset+=64) {
    let a=a0,b=b0,c=c0,d=d0;
    for (let i=0; i<64; i++) {
      let f,g;
      if(i<16){f=(b&c)|(~b&d);g=i;} else if(i<32){f=(d&b)|(~d&c);g=(5*i+1)%16;} else if(i<48){f=b^c^d;g=(3*i+5)%16;} else {f=c^(b|~d);g=(7*i)%16;}
      const s=shifts[Math.floor(i/16)*4+i%4], x=(a+f+constants[i]+view.getInt32(offset+g*4,true))|0;
      [a,b,c,d]=[d,(b+((x<<s)|(x>>>(32-s))))|0,b,c];
    }
    a0=(a0+a)|0;b0=(b0+b)|0;c0=(c0+c)|0;d0=(d0+d)|0;
  }
  return [a0,b0,c0,d0].map(n => [0,8,16,24].map(s => ((n>>>s)&255).toString(16).padStart(2,'0')).join('')).join('');
}
function sha256(bytes) {
  const view=padded(bytes,false), k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], w=new Int32Array(64), rotr=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let offset=0;offset<view.byteLength;offset+=64){
    for(let i=0;i<16;i++)w[i]=view.getInt32(offset+i*4);
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}
    let [a,b,c,d,e,f,g,hh]=h;
    for(let i=0;i<64;i++){const t1=(hh+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+k[i]+w[i])|0, t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;hh=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}
    [a,b,c,d,e,f,g,hh].forEach((v,i)=>h[i]=(h[i]+v)|0);
  }
  return h.map(n=>(n>>>0).toString(16).padStart(8,'0')).join('');
}
const operations={upper:text=>text.toUpperCase(),lower:text=>text.toLowerCase(),encode:encodeBase64,decode:decodeBase64,md5:text=>md5(encoder.encode(text)),sha256:text=>sha256(encoder.encode(text))};
let pendingFileOperation = 0;
function showTab(fileMode) {
  pendingFileOperation++;
  $('textPanel').hidden=fileMode;$('textToolbar').hidden=fileMode;$('swap').hidden=fileMode;
  $('filePanel').hidden=!fileMode;$('fileToolbar').hidden=!fileMode;
  for(const [id,selected] of [['textTab',!fileMode],['fileTab',fileMode]]){const tab=$(id);tab.setAttribute('aria-selected',String(selected));tab.tabIndex=selected?0:-1;}
  notify('');$('status').textContent='Listo';
}
$('textTab').onclick=()=>showTab(false);$('fileTab').onclick=()=>showTab(true);
for(const id of ['textTab','fileTab'])$(id).addEventListener('keydown',event=>{
  if(event.key==='ArrowLeft'||event.key==='ArrowRight'){event.preventDefault();const fileMode=id==='textTab';showTab(fileMode);$(fileMode?'fileTab':'textTab').focus();}
});
$('chooseFile').onclick=()=>$('file').click();
document.querySelectorAll('[data-action]').forEach(button=>button.addEventListener('click',()=>{
  pendingFileOperation++;
  try { output.value=operations[button.dataset.action](input.value); notify(''); $('status').textContent='Resultado generado'; }
  catch(error){notify(error.message || 'No se pudo procesar el texto.',true); $('status').textContent='Error';}
}));
document.querySelectorAll('[data-file-hash]').forEach(button=>button.addEventListener('click',async()=>{
  const file=$('file').files[0], request=++pendingFileOperation;
  if(!file){notify('Seleccioná un archivo.',true);$('status').textContent='Error';return;}
  notify('');$('status').textContent='Leyendo archivo…';
  try {
    const bytes=new Uint8Array(await file.arrayBuffer());
    if(request!==pendingFileOperation)return;
    output.value=button.dataset.fileHash==='md5'?md5(bytes):sha256(bytes);
    $('status').textContent='Hash de archivo generado';
  } catch {
    if(request!==pendingFileOperation)return;
    notify('No se pudo leer o procesar el archivo.',true);$('status').textContent='Error';
  }
}));
$('file').addEventListener('change',()=>{pendingFileOperation++;notify('');const file=$('file').files[0];$('fileName').textContent=file?file.name:'Seleccioná un archivo para calcular su hash.';$('status').textContent=file?'Archivo seleccionado':'Listo';});
$('clearFile').onclick=()=>{pendingFileOperation++;$('file').value='';$('fileName').textContent='Seleccioná un archivo para calcular su hash.';output.value='';notify('');$('status').textContent='Listo';};
$('clear').onclick=()=>{pendingFileOperation++;input.value='';output.value='';notify('');$('status').textContent='Listo';input.focus();};
$('swap').onclick=()=>{pendingFileOperation++;[input.value,output.value]=[output.value,input.value];notify('');$('status').textContent='Contenido intercambiado';};
$('copy').onclick=async()=>{try{await navigator.clipboard.writeText(output.value);notify('Resultado copiado.');}catch{notify('No se pudo copiar. Seleccioná el resultado y copialo manualmente.',true);output.focus();output.select();}};
input.addEventListener('input',()=>{notify('');$('status').textContent='Texto editado';});
function setTheme(dark){document.documentElement.classList.toggle('dark',dark);$('theme').textContent=dark?'☀ Modo claro':'☾ Modo oscuro';$('theme').setAttribute('aria-label',dark?'Activar modo claro':'Activar modo oscuro');}
let savedTheme;try{savedTheme=localStorage.getItem('text-utils-theme');}catch{}
setTheme(savedTheme==='dark');
$('theme').onclick=()=>{const dark=!document.documentElement.classList.contains('dark');setTheme(dark);try{localStorage.setItem('text-utils-theme',dark?'dark':'light');}catch{}};
