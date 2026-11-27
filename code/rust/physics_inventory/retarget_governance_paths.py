"""Retarget real source references in active governance tooling after Rust flattening."""
from pathlib import Path
import hashlib,json,re,subprocess,zipfile
root=Path.cwd();out=root/"code/rust/physics_inventory"
rows=[json.loads(s) for s in (out/"flattening_map.jsonl").read_text().splitlines()]
def mapped(n):
 parts=n.split("/")
 return "/".join(parts[:2]+[p for p in parts[2:] if p!="src"]) if parts[:2]==["code","rust"] else n
paths={r["source"]:r["target"] for r in rows}
for r in rows:
 for p in (root/r["source"]).parents:
  if p.is_relative_to(root/"code/rust"):paths[p.relative_to(root).as_posix()]=mapped(p.relative_to(root).as_posix())
first=[json.loads(s) for s in (out/"relocation_map.jsonl").read_text().splitlines()]
for r in first:paths[r["from"]]=mapped(r["to"])
result=subprocess.run(["rg","--files","governance","-g","*.py","-g","*.ps1","-g","*.yml","-g","!**/records/**","-g","!**/snapshots/**","-g","!**/archive/**"],capture_output=True,encoding="utf-8")
if result.returncode not in (0,1):raise ValueError(result.stderr)
repairs=[]
for n in result.stdout.splitlines():
 p=root/n;b=p.read_bytes();s=b.decode("utf-8-sig")
 def replace(m):return paths.get(m[0].rstrip("/"),m[0].rstrip("/"))+("/" if m[0].endswith("/") else "")
 t=re.sub(r"code/rust/src(?:/[A-Za-z0-9_.-]+)*/?",replace,s)
 if t!=s:
  n=p.relative_to(root).as_posix();data=t.encode("utf-8")
  repairs.append((n,b,data))
with zipfile.ZipFile(out/"flattening_preimages.zip","a",zipfile.ZIP_DEFLATED) as z:
 saved=set(z.namelist())
 for n,b,data in repairs:
  key="post_flatten/"+n
  if key not in saved:z.writestr(key,b)
  (root/n).write_bytes(data)
with (out/"post_flatten_repairs.jsonl").open("a") as log:
 for n,b,data in repairs:log.write(json.dumps(dict(path=n,before_sha256=hashlib.sha256(b).hexdigest(),after_sha256=hashlib.sha256(data).hexdigest(),reason="Retarget existing Rust files and directories in active governance tools"))+"\n")
print("Updated "+str(len(repairs))+" active governance tools/tests; synthetic fixture paths preserved.",flush=True)
