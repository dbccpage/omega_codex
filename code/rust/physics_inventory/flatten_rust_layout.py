"""Remove authored Rust src directory layers while retaining original bytes and targets."""
from pathlib import Path
import argparse,collections,concurrent.futures,functools,hashlib,json,os,re,runpy,subprocess,tomllib,zipfile
ROOT=Path(__file__).resolve().parents[3]
RUST=ROOT/"code/rust"
OUT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def rel(p):return p.relative_to(ROOT).as_posix()
def lexical(p):return Path(os.path.abspath(p))
@functools.lru_cache(maxsize=None)
def mapped(p):
 p=lexical(p)
 if not p.is_relative_to(RUST):return p
 return RUST.joinpath(*(x for x in p.relative_to(RUST).parts if x!="src"))
@functools.lru_cache(maxsize=None)
def checked_parent(p):
 ancestor=p
 while not ancestor.exists():ancestor=ancestor.parent
 if not ancestor.resolve().is_relative_to(ROOT):raise ValueError("Outside repository: "+str(p))
def safe(p):
 p=lexical(p)
 if not p.is_relative_to(ROOT):raise ValueError("Outside repository: "+str(p))
 checked_parent(p.parent)
 if p.is_symlink():raise ValueError("Symlink in move: "+str(p))
 return p
def list_files():
 result=subprocess.run(["rg","--files","--hidden","code/rust","-g","!code/rust/target/**","-g","!code/rust/.lake/**","-g","!code/rust/physics_inventory/**","-g","!**/__pycache__/**","-g","!**/.git/**"],cwd=ROOT,capture_output=True,encoding="utf-8",errors="strict")
 if result.returncode:raise ValueError(result.stderr)
 return sorted({line.replace("\\","/") for line in result.stdout.splitlines()})
def prepare():
 names=list_files()
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  files=dict(pool.map(lambda n:(n,(ROOT/n).read_bytes()),names))
 moves={n:rel(mapped(ROOT/n)) for n in names if mapped(ROOT/n)!=ROOT/n}
 physical={ROOT/n for n in names}
 physical.update(p for n in names for p in (ROOT/n).parents)
 if len(set(moves.values()))!=len(moves):raise ValueError("Destination collision among moved files")
 for a,b in moves.items():
  if ROOT/b in physical and b not in moves:raise ValueError("Existing destination: "+b)
 manifests={n:tomllib.loads(b.decode("utf-8-sig")) for n,b in files.items() if n.endswith("Cargo.toml")}
 metadata=json.loads((OUT/"preflatten_metadata.json").read_text(encoding="utf-8-sig"))
 target_owners=collections.defaultdict(list)
 for pkg in metadata["packages"]:
  for t in pkg["targets"]:
   target_owners[str(lexical(Path(t["src_path"])))].append(lexical(Path(pkg["manifest_path"]).parent))
 def owner(n):
  candidates=[(ROOT/m).parent for m,v in manifests.items() if "package" in v and (ROOT/n).is_relative_to((ROOT/m).parent)]
  candidates.sort(key=lambda p:len(p.parts),reverse=True)
  return candidates[0] if candidates else next(iter(target_owners.get(str(lexical(ROOT/n)),[])),None)
 first_rows=[json.loads(s) for s in (OUT/"relocation_map.jsonl").read_text().splitlines()]
 first_map={r["from"]:r["to"] for r in first_rows if r["from"]!=r["to"]}
 first_roots=runpy.run_path(str(OUT/"reorganize_physics.py"))["ROOTS"]
 # Preserve synthetic fixture paths and historical identifiers: only existing references are mapped.
 known={ROOT/n for n in names}
 known.update(p for n in names for p in (ROOT/n).parents)
 @functools.lru_cache(maxsize=None)
 def actual(p):
  p=lexical(p)
  if p.is_relative_to(ROOT):
   n=rel(p)
   if n in first_map:return ROOT/first_map[n]
   for before,after in sorted(first_roots.items(),key=lambda item:len(item[0]),reverse=True):
    if n==before or n.startswith(before+"/"):
     candidate=ROOT/(after+n[len(before):])
     if candidate in known:return candidate
  if p in known:return p
  if p.is_relative_to(RUST):return None
  try:return p if p.exists() else None
  except OSError:return None
 edited={}
 print("Read "+str(len(files))+" workspace files; preparing explicit source paths.",flush=True)
 for index,(n,b) in enumerate(files.items(),1):
  if index%250==0:print("Prepared "+str(index)+"/"+str(len(files))+" files",flush=True)
  if Path(n).suffix not in (".rs",".toml",".py",".ps1",".sh",".yml",".yaml",".js",".ts") and Path(n).name not in ("Makefile","README.md","ARCHITECTURE.md"):continue
  s=b.decode("utf-8-sig");original=s;old=ROOT/n;new=mapped(old);mb=owner(n)
  if Path(n).name in ("README.md","ARCHITECTURE.md"):
   def doclink(m):
    value=m[2].split("#",1);target=actual(old.parent/value[0])
    if target is None:return m[0]
    return m[1]+os.path.relpath(mapped(target),new.parent).replace("\\","/")+("#"+value[1] if len(value)>1 else "")+m[3]
   s=re.sub(r"(\]\()([^\)]+)(\))",doclink,s)
  elif n.endswith("Cargo.toml"):
   value=manifests[n];oldbase=old.parent;newbase=new.parent
   def cargo_path(m):
    target=lexical(oldbase/m[2])
    return m[1]+os.path.relpath(mapped(target),newbase).replace("\\","/")+m[3]
   s=re.sub(r'(\b(?:path|build)\s*=\s*")([^"]+)(")',cargo_path,s)
   if "workspace" in value:
    # Workspace members, excludes and default members are anchored at this manifest.
    for table in ("members","exclude","default-members"):
     pattern=r'(\b'+re.escape(table)+r'\s*=\s*\[)(.*?)(\])'
     def workspace_paths(m):
      def word(w):
       t=lexical(oldbase/w[1])
       return '"'+os.path.relpath(mapped(t),newbase).replace("\\","/")+'"'
      return m[1]+re.sub(r'"([^"]+)"',word,m[2])+m[3]
     s=re.sub(pattern,workspace_paths,s,flags=re.S)
   if "package" in value:
    package=value["package"];lib=value.get("lib",{})
    if "path" not in lib and (oldbase/"src/lib.rs").is_file():
     entry='path = "'+os.path.relpath(mapped(oldbase/"src/lib.rs"),newbase).replace("\\","/")+'"\n'
     if re.search(r"(?m)^\[lib\]\s*$",s):s=re.sub(r"(?m)^(\[lib\]\s*\n)",lambda m:m[1]+entry,s,count=1)
     else:s+="\n[lib]\n"+entry
    for table in value.get("bin",[]):
     if "path" in table or "name" not in table:continue
     choices=[oldbase/"src/bin"/(table["name"]+".rs"),oldbase/"src/bin"/table["name"]/"main.rs"]
     if table["name"]==package["name"]:choices.insert(0,oldbase/"src/main.rs")
     existing=next((p for p in choices if p.is_file()),None)
     if existing:
      escaped=re.escape(table["name"])
      pattern=r'(\[\[bin\]\]\s*\n(?:(?!\[).)*?name\s*=\s*"'+escaped+r'"[^\n]*\n)'
      entry='path = "'+os.path.relpath(mapped(existing),newbase).replace("\\","/")+'"\n'
      s=re.sub(pattern,lambda m:m[1]+entry,s,count=1,flags=re.S)
    bins={t["name"] for t in value.get("bin",[]) if "name" in t}
    binpaths={t.get("path") for t in value.get("bin",[])}
    if package.get("autobins",True):
     implicit=[]
     if (oldbase/"src/main.rs").is_file():implicit.append((package["name"],oldbase/"src/main.rs"))
     for p in sorted((oldbase/"src/bin").glob("*.rs")):implicit.append((p.stem,p))
     for p in sorted((oldbase/"src/bin").glob("*/main.rs")):implicit.append((p.parent.name,p))
     for binname,p in implicit:
      if binname not in bins and p.relative_to(oldbase).as_posix() not in binpaths:
       s+='\n[[bin]]\nname = "'+binname+'"\npath = "'+os.path.relpath(mapped(p),newbase).replace("\\","/")+'"\n'
   tomllib.loads(s)
  else:
   # Compiler-owned literal includes are relative to the including Rust file.
   def included(m):
    target=actual(old.parent/m[2])
    if target is None:return m[0]
    return m[1]+os.path.relpath(mapped(target),new.parent).replace("\\","/")+m[3]
   if n.endswith(".rs"):
    s=re.sub(r'((?:#\[\s*path\s*=\s*|include(?:_str|_bytes)?!\(\s*)")([^"]+)(")',included,s)
    if mb:
     def anchored(m):
      target=actual(mb/m[2].lstrip("/"))
      if target is None:return m[0]
      return m[1]+'"/'+os.path.relpath(mapped(target),mapped(mb)).replace("\\","/")+'"'
     s=re.sub(r'(env!\("CARGO_MANIFEST_DIR"\)\s*,\s*)"(/[^"]+)"',anchored,s)
   # Rewrite operational path strings, including joined components, against their real anchors.
   def literal(m):
    v=m[2]
    if "/" not in v and "\\" not in v and v!="src":return m[0]
    if not re.fullmatch(r"[A-Za-z0-9_./\\:@+-]+",v) or Path(v).is_absolute():return m[0]
    if not v or "\n" in v or "\r" in v or "://" in v or any(c in v for c in "{}*<>"):return m[0]
    line_end=s.find("\n",m.end())
    line=s[s.rfind("\n",0,m.start())+1:line_end if line_end>=0 else len(s)]
    if line.lstrip().startswith(("//","#","//!")) and not line.lstrip().startswith("#["):return m[0]
    if re.search(r"\b(?:ORIGIN|PROVENANCE|SOURCE_SHA|SOURCE_PIN)\b",line):return m[0]
    normalized=v.replace("\\\\","/").replace("\\","/")
    if normalized.startswith("code/rust"):
     target=actual(ROOT/normalized)
     if target is not None:result=rel(mapped(target))
     else:return m[0]
    elif mb and not normalized.startswith("/") and ("/" in normalized or normalized=="src"):
     target=actual(mb/normalized)
     if target is not None:result=os.path.relpath(mapped(target),mapped(mb)).replace("\\","/")
     else:
      # Some source locators are relative to the shared Rust source root.
      target=actual(RUST/normalized)
      anchor=RUST
      if target is None:
       target=actual(RUST/"src"/normalized)
       anchor=RUST/"src"
      if target is None:return m[0]
      result=os.path.relpath(mapped(target),mapped(anchor)).replace("\\","/")
    else:return m[0]
    if "\\\\" in v:result=result.replace("/","\\\\")
    return m[1]+result+m[3]
   s=re.sub(r"""(["'])((?:[A-Za-z0-9_.:@+-]+[/\\])+[A-Za-z0-9_./\\:@+-]*|src)(\1)""",literal,s)
  if n=="code/rust/tests/e2e_campaign/test_tier1_tier2.py":
   s=s.replace('panic!("crate directory {root:?} has no parent");','panic!("crate directory {root:?} has no Rust source ancestor");')
  if s!=original:edited[rel(new)]=s.encode("utf-8")
 # Direct repository path consumers outside the Rust tree.
 result=subprocess.run(["rg","-l","code/rust/src",".github","apps","code","-g","*.py","-g","*.yml","-g","*.ps1","-g","*.sh","-g","*.toml","-g","*.ts","-g","*.js","-g","!code/rust/**","-g","!**/fixtures/**","-g","!**/records/**","-g","!**/archive/**","-g","!**/snapshots/**","-g","!**/node_modules/**"],cwd=ROOT,capture_output=True,encoding="utf-8")
 if result.returncode not in (0,1):raise ValueError(result.stderr)
 for line in result.stdout.splitlines():
  p=ROOT/line;n=rel(p);b=p.read_bytes();s=b.decode("utf-8-sig")
  def external(m):
   target=actual(ROOT/m[0])
   return rel(mapped(target)) if target is not None else m[0]
  t=re.sub(r"code/rust/src(?:/[A-Za-z0-9_./-]*)?",external,s)
  if t!=s:files[n]=b;edited[n]=t.encode("utf-8")
 # Active policy locations change; pinned historical baselines and records stay frozen.
 p=ROOT/"governance/policy.json";n=rel(p);b=p.read_bytes()
 s=b.decode("utf-8").replace("code/rust/src/governance","code/rust/governance").replace("code/rust/src/engine/**","code/rust/engine/**")
 if s!=b.decode("utf-8"):files[n]=b;edited[n]=s.encode("utf-8")
 payload={**{moves[n]:files[n] for n in moves},**edited}
 rows=[dict(source=n,target=moves.get(n,n),before_sha256=sha(b),after_sha256=sha(payload[moves.get(n,n)])) for n,b in files.items() if n in moves or moves.get(n,n) in edited]
 (OUT/"flattening_map.jsonl").write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in rows))
 with zipfile.ZipFile(OUT/"flattening_payload.zip","w",zipfile.ZIP_DEFLATED) as z:
  for n,b in payload.items():z.writestr(n,b)
 with zipfile.ZipFile(OUT/"flattening_preimages.zip","w",zipfile.ZIP_DEFLATED) as z:
  for r in rows:
   # Byte-identical moves are reversible from the target; save changed preimages.
   if r["before_sha256"]!=r["after_sha256"]:z.writestr(r["source"],files[r["source"]])
 report=dict(applied=False,moved_files=len(moves),edited_files=len(edited),manifests=len(manifests),removed_src_directories=len({p for n in moves for p in (ROOT/n).parents if p.name=="src" and p.is_relative_to(RUST)}))
 (OUT/"flattening_plan.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2),flush=True)
def apply():
 rows=[json.loads(s) for s in (OUT/"flattening_map.jsonl").read_text().splitlines()]
 report=json.loads((OUT/"flattening_plan.json").read_text())
 # Move only between checks; never change files under an active compiler.
 busy=subprocess.run(["powershell.exe","-NoProfile","-Command","$taskRoot = 'C:\\Users\\a343o\\.codex\\worktrees\\rust-layout-math-phase1\\omega_codex'; @(Get-CimInstance Win32_Process | Where-Object { $_.Name -match '^(cargo|rustc)\\.exe$' -and $_.CommandLine -like ('*'+$taskRoot+'*') }).Count; exit 0"],capture_output=True,encoding="utf-8").stdout.strip()
 if busy!="0":print(json.dumps(dict(applied=False,deferred="active compiler",count=busy)),flush=True);return
 @functools.lru_cache(maxsize=None)
 def entries(parent):
  try:
   with os.scandir(parent) as scan:return {e.name.casefold() for e in scan}
  except FileNotFoundError:return set()
 def verify_before(r):
  old=safe(ROOT/r["source"]);new=safe(ROOT/r["target"])
  try:data=old.read_bytes();at_source=True
  except FileNotFoundError:data=new.read_bytes();at_source=False
  if sha(data) not in (r["before_sha256"],r["after_sha256"]):raise ValueError("Concurrent file change: "+r["source"])
  if old!=new and at_source and new.name.casefold() in entries(new.parent):raise ValueError("Existing target: "+r["target"])
  return at_source
 states=[]
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  for index,state in enumerate(pool.map(verify_before,rows),1):
   states.append(state)
   if index%500==0:print("Checked "+str(index)+"/"+str(len(rows))+" move preimages",flush=True)
 print("Applying validated file moves.",flush=True)
 for index,(r,at_source) in enumerate(zip(rows,states),1):
  old=safe(ROOT/r["source"]);new=safe(ROOT/r["target"])
  if old!=new and at_source:new.parent.mkdir(parents=True,exist_ok=True);old.rename(new)
  if index%500==0:print("Moved "+str(index)+"/"+str(len(rows))+" entries",flush=True)
 changed={r["target"] for r in rows if r["before_sha256"]!=r["after_sha256"]}
 with zipfile.ZipFile(OUT/"flattening_payload.zip") as z:
  for name in changed:
   p=safe(ROOT/name);p.write_bytes(z.read(name))
 dirs={p for r in rows if r["source"]!=r["target"] for p in (ROOT/r["source"]).parents if p.is_relative_to(RUST) and p!=RUST}
 for p in sorted(dirs,key=lambda p:len(p.parts),reverse=True):
  try:p.rmdir()
  except OSError:pass
 def verify_after(r):return r["target"] if sha((ROOT/r["target"]).read_bytes())!=r["after_sha256"] else None
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:errors=[name for name in pool.map(verify_after,rows) if name]
 if errors:raise ValueError("Post-move hashes: "+str(errors))
 report["applied"]=True
 (OUT/"flattening_plan.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2),flush=True)
if __name__=="__main__":
 parser=argparse.ArgumentParser();parser.add_argument("--apply",action="store_true");args=parser.parse_args()
 if args.apply:apply()
 else:prepare()
