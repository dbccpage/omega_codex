"""Physics source inventory. Python 3.11+, standard library only; no builds."""
from __future__ import annotations
import collections
import hashlib
import json
import re
import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "code/rust/src"
OUT = Path(__file__).resolve().parent
PRIMARY = set("quantum_physics qed omega_general_relativity majorana classical_action_wave chsh_norm_admission gleason_checks genesis_tm tfqm_tensor_composition wdp_quantum_supplements gauge_selection ravera_dfm least_action_replay fsp".split())
MATH = set("algebraic_fields linear_algebra number_theory finite_probability functional fusion_categories homology holonomy lie_theory category_theory higher_category_theory homotopy_type_theory sheaf_theory operad_theory combinatorics solvers mub divergence".split())
TOPICS = {
 "quantum": r"quantum|\bQM\b|tfqm|qubit|qutrit|schr[oö]dinger|\bCHSH\b|\bBell(?:[ _'-]|$)|\bBorn(?:[ _'-]|$)|entangle|contextuality|kochen.specker|lindblad|wavefunction|pauli|majorana|fermion|boson|anyon|hilbert",
 "relativity_gravity": r"relativ(?:ity|istic)|spacetime|space.time|\bRegge\b|Einstein|black.hole|cosmolog|spin.foam|gravit|Lorentz|Minkowski",
 "field_particle": r"electrodynamics|chromodynamics|\bQED\b|\bQCD\b|electroweak|\bDirac\b|Feynman|Yang.Mills|Chern.Simons|gauge.field|vacuum.polarization|Lamb.shift|Wilson.loop|Klein.Gordon",
 "classical_statistical": r"Hamiltonian|Lagrangian|least.action|classical.mechanic|thermodynam|statistical.mechanic|Boltzmann|\bIsing\b|\bHubbard\b|\bMaxwell\b|\bphysics\b|Planck|electromagnet|electric.field|magnetic.field|Coulomb|photon|optics|acoustics|fluid.dynamics|harmonic.oscillator|heat.equation|force_field|molecular_dynamics|normal_mode|potential_energy"
}
PAT = {k: re.compile(v, re.I) for k, v in TOPICS.items()}
FUN = re.compile(r"(?m)^[ \t]*(?:pub(?:\([^\n)]*\))?\s+)?(?:(?:const|async|unsafe)\s+)*fn\s+(\w+)")
RAW = re.compile(r'r(#{0,255})"')
CHAR = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'")

def rel(p):
 return p.relative_to(ROOT).as_posix()

def git(*args):
 return subprocess.check_output(["git", *args], cwd=ROOT, text=True, encoding="utf-8").strip()

def mask(text):
 """Offset-preserving lexical mask, not an AST/cfg/macro resolver."""
 result = list(text)
 i = 0
 while i < len(text):
  end = None
  if text.startswith("//", i):
   end = text.find("\n", i)
   if end < 0: end = len(text)
  elif text.startswith("/*", i):
   level, j = 1, i + 2
   while j < len(text) and level:
    if text.startswith("/*", j): level, j = level + 1, j + 2
    elif text.startswith("*/", j): level, j = level - 1, j + 2
    else: j += 1
   end = j
  elif text[i] == "r" and (raw := RAW.match(text, i)):
   term = '"' + raw[1]
   j = text.find(term, raw.end())
   end = len(text) if j < 0 else j + len(term)
  elif text[i] == '"':
   j = i + 1
   while j < len(text):
    if text[j] == "\\": j += 2
    elif text[j] == '"':
     j += 1
     break
    else: j += 1
   end = j
  elif text[i] == "'" and (char := CHAR.match(text, i)):
   end = char.end()
  if end is None: i += 1
  else:
   for j in range(i, min(end, len(text))):
    if text[j] != "\n": result[j] = " "
   i = end
 return "".join(result)

def functions(text):
 masked = mask(text)
 found = []
 for m in FUN.finditer(masked):
  start = m.start()
  while text[start].isspace(): start += 1
  brace = masked.find("{", m.end())
  semi = masked.find(";", m.end())
  if brace < 0 or 0 <= semi < brace: continue
  depth, end = 1, brace + 1
  while end < len(masked) and depth:
   depth += (masked[end] == "{") - (masked[end] == "}")
   end += 1
  line = text.count("\n", 0, start) + 1
  found.append({"name": m[1], "line": line, "end_line": text.count("\n", 0, end) + 1,
   "signature": " ".join(text[start:brace].split()), "source": text[start:end]})
 return found

def jsonl(path, rows):
 path.write_text("".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in rows), encoding="utf-8")


def enrich_targets(rows, manifests):
 """Manifest declarations only: do not claim cfg/module reachability."""
 targets = collections.defaultdict(list)
 libraries = {}
 for manifest, value in manifests.items():
  package = value.get("package", {}).get("name")
  if not package:
   continue
  directory = (ROOT / manifest).parent
  libpath = (directory / value.get("lib", {}).get("path", "src/lib.rs")).resolve()
  if libpath.exists():
   crate_name = value.get("lib", {}).get("name", package.replace("-", "_"))
   targets[rel(libpath)].append({"manifest": manifest, "package": package, "kind": "lib", "name": crate_name})
   libraries[manifest] = (libpath, crate_name)
  for kind in ("bin", "test", "example", "bench"):
   for target in value.get(kind, []):
    if "path" in target:
     path = (directory / target["path"]).resolve()
     if path.is_relative_to(ROOT):
      targets[rel(path)].append({"manifest": manifest, "package": package, "kind": kind, "name": target.get("name")})
  build = value.get("package", {}).get("build", True)
  buildpath = (directory / (build if isinstance(build, str) else "build.rs")).resolve()
  if buildpath.exists():
   targets[rel(buildpath)].append({"manifest": manifest, "package": package, "kind": "build_script", "enabled": build is not False})
 for row in rows:
  refs = targets.get(row["path"], [])
  row["declared_target_references"] = refs
  kinds = {r["kind"] for r in refs}
  if row["path"].endswith(".rs"):
   if "build_script" in kinds: row["role"] = "build_script"
   elif "bin" in kinds or "example" in kinds: row["role"] = "entrypoint"
   elif "test" in kinds or "bench" in kinds: row["role"] = "checker_or_test"
   elif "lib" in kinds: row["role"] = "library_root"
  row["module_path_candidate"] = None
  if row["role"] in ("rust_module", "library_root") and row["nearest_manifest"] in libraries:
   root, name = libraries[row["nearest_manifest"]]
   path = ROOT / row["path"]
   if path == root: row["module_path_candidate"] = name
   elif path.is_relative_to(root.parent):
    parts = list(path.relative_to(root.parent).with_suffix("").parts)
    if parts and parts[-1] in ("mod", "lib"): parts.pop()
    row["module_path_candidate"] = "::".join([name, *parts])
  if row["claim_vs_code"] == "pending_semantic_review" and row["path"].endswith(".rs"):
   names = [f["name"] for f in row["implemented_behavior"]["functions"]
            if f["name"] not in {"fmt", "from", "default", "authority_fence"}]
   row["implemented_behavior"]["summary"] = (
    "Defines source functions including " + ", ".join(names[:8]) + "; implementation excerpts and imports below record the operations. Physics interpretation and claim agreement await review."
    if names else "No named function body was extracted; inspect the listed declarations, imports, macros and source. No implemented physics behavior is inferred from the filename.")
 return rows


def main():
 revision = git("rev-parse", "HEAD")
 paths = sorted((p for p in SRC.rglob("*") if p.is_file()), key=rel)
 texts, hashes, manifests, errors = {}, {}, {}, []
 print(f"Enumerated {len(paths)} files at {revision}", flush=True)
 for p in paths:
  name = rel(p)
  try:
   data = p.read_bytes()
   hashes[name] = hashlib.sha256(data).hexdigest()
   texts[name] = data.decode("utf-8-sig") if b"\0" not in data else None
  except UnicodeDecodeError: texts[name] = None
  except OSError as error:
   texts[name] = None
   errors.append({"path": name, "error": str(error)})
  if p.name == "Cargo.toml" and texts.get(name) is not None:
   manifests[name] = tomllib.loads(texts[name])
 library_roots, math_deps = {}, set()
 for manifest, value in manifests.items():
  directory = (ROOT / manifest).parent
  if "package" in value:
   lib = directory / value.get("lib", {}).get("path", "src/lib.rs")
   library_roots[rel(lib.resolve())] = value["package"]["name"]
  if manifest.split("/")[3] in PRIMARY:
   for dep in value.get("dependencies", {}).values():
    if isinstance(dep, dict) and "path" in dep:
     target = (directory / dep["path"]).resolve()
     if target.is_relative_to(SRC) and target.relative_to(SRC).parts[0] in MATH:
      math_deps.add(rel(target))
 notes_path = OUT / "review_notes.jsonl"
 notes = {r["path"]: r for r in map(json.loads, notes_path.read_text(encoding="utf-8").splitlines())} if notes_path.exists() else {}
 rows, coverage = [], []
 for index, (name, text) in enumerate(texts.items(), 1):
  if index % 1000 == 0: print(f"Classified {index}/{len(texts)} files", flush=True)
  p, top = ROOT / name, name.split("/")[3]
  topics = [k for k, pattern in PAT.items() if pattern.search(name + "\n" + (text or ""))]
  reasons = (["known_physics_or_tfqm_associated_area"] if top in PRIMARY else []) + (["physics_term_or_dependency_reference"] if topics else [])
  if any(name.startswith(d + "/") for d in math_deps):
   reasons.append("direct_physics_dependency_package_member_not_proven_file_usage")
  coverage.append({"path": name, "sha256": hashes.get(name), "text_read": text is not None, "included": bool(reasons), "selection_reasons": reasons, "topics": topics})
  if not reasons: continue
  owner = next((rel(d / "Cargo.toml") for d in p.parents if d.is_relative_to(SRC) and rel(d / "Cargo.toml") in manifests), None)
  package = manifests.get(owner, {}).get("package", {}).get("name")
  lines = (text or "").splitlines()
  claim = [{"line": i, "text": s.strip()} for i, s in enumerate(lines, 1) if s.lstrip().startswith(("//!", "///"))][:14]
  if p.name == "Cargo.toml":
   claim = [{"line": i, "text": s.strip()} for i, s in enumerate(lines, 1) if s.startswith("description")]
  if not claim:
   claim = [{"line": i, "text": s.strip()} for i, s in enumerate(lines, 1) if s.lstrip().startswith("//") and not re.search(r"Origin:|Claim:|Mutation Accounting:|AuthorityEffect|Scope Fence:", s)][:5]
  role = "crate_manifest" if p.name == "Cargo.toml" else "documentation" if p.suffix == ".md" else "data_or_support"
  if p.suffix == ".rs":
   role = "checker_or_test" if "/checks/" in name or "/tests/" in name or p.stem.startswith("test_") else "entrypoint" if "/bin/" in name or "/entrypoints/" in name else "rust_module"
  boundary = "physics_or_tfqm_candidate" if top in PRIMARY else "supporting_math" if top in MATH else "physics_reference_or_consumer"
  if "/sciences/chemistry/" in name: boundary = "chemistry_physics_boundary"
  if p.suffix == ".rs":
   funcs = functions(text or "")
   interesting = sorted([f for f in funcs if f["name"] not in {"fmt", "from", "default", "authority_fence", "new", "try_new", "q", "qi64", "qs", "rat"}], key=lambda f: (not f["signature"].startswith("pub"), f["end_line"]-f["line"] < 6))
   samples = []
   for f in (interesting or funcs)[:3]:
    excerpt = "\n".join(f["source"].splitlines()[:18]).rstrip("\n")
    samples.append({"symbol": f["name"], "line": f["line"], "function_end_line": f["end_line"], "excerpt_end_line": f["line"] + len(excerpt.splitlines()) - 1, "code": excerpt, "excerpt_truncated": len(f["source"].splitlines()) > 18})
   actual = {"summary": "Source-extracted code evidence; semantic interpretation remains pending unless source_review is present.",
    "functions": [{k: v for k, v in f.items() if k != "source"} for f in funcs], "implementation_excerpts": samples,
    "imports": [{"line": i, "text": s.strip()} for i, s in enumerate(lines, 1) if re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?use\s+", s)],
    "type_and_module_declarations": [{"line": i, "text": s.strip()} for i, s in enumerate(lines, 1) if re.match(r"\s*(?:pub(?:\([^)]*\))?\s+)?(?:struct|enum|trait|mod)\s+", s)],
    "test_attribute_count_source_only": len(re.findall(r"#\[test\]", text or "")),
    "todo_or_unimplemented_lines": [i for i, s in enumerate(lines, 1) if re.search(r"\b(?:todo|unimplemented)!", s)]}
  elif role == "crate_manifest":
   value = manifests[name]
   actual = {"summary": "Declares Cargo package, target and dependency metadata; implements no physics.", "package": value.get("package"), "lib": value.get("lib"), "dependencies": value.get("dependencies", {}), "declared_tests": value.get("test", [])}
  else:
   actual = {"summary": "Text/data/support artifact; not an executed result." if text is not None else "Binary/non-UTF-8 artifact; bytes inventoried without semantic interpretation.",
    "opening_excerpt": [{"line": i, "text": s[:220]} for i, s in enumerate(lines[:5], 1)]}
  row = {"path": name, "filename": p.name, "directory": rel(p.parent), "top_level_area": top, "sha256": hashes.get(name),
   "line_count": len(lines) if text is not None else None, "nearest_manifest": owner, "nearest_package": package,
   "manifest_library_root_for": library_roots.get(name),
   "ownership_caveat": "Directory containment, not compiler reachability; cfg, #[path], includes and external targets require review.",
   "role": role, "topics": topics, "selection_reasons": reasons, "boundary_for_discussion": boundary, "placement_decision": "deferred_to_user_review",
   "claimed_purpose": {"evidence": claim, "caveat": "Author statements; names and metadata do not establish implemented behavior."},
   "implemented_behavior": actual, "claim_vs_code": "pending_semantic_review", "verification": "source_inspection_only_no_build_or_execution"}
  if name in notes:
   if notes[name]["sha256"] != hashes.get(name): raise ValueError("Stale review note: " + name)
   row["source_review"] = notes[name]
   row["implemented_behavior"]["summary"] = notes[name]["actual_behavior"]
   row["claim_vs_code"] = notes[name]["claim_vs_code"]
   row["boundary_for_discussion"] = notes[name].get("boundary", boundary)
  rows.append(row)
 enrich_targets(rows, manifests)
 jsonl(OUT / "physics_files.jsonl", rows)
 jsonl(OUT / "scan_coverage.jsonl", coverage)
 meta = {"schema": "omega.rust-physics-inventory.v1", "date": "2026-11-26", "revision_at_scan": revision, "source_root": "code/rust/src",
  "snapshot_kind": "working_tree_bytes_not_clean_commit_snapshot", "enumeration": "Path.rglob; no intentional directory exclusions; includes ignored/untracked regular files",
  "files_enumerated": len(paths), "files_included": len(rows), "source_reviewed_files": sum("source_review" in r for r in rows),
  "read_errors": errors, "non_text_files": sum(v is None for v in texts.values()), "builds_run": [],
  "by_area": dict(sorted(collections.Counter(r["top_level_area"] for r in rows).items())),
  "by_role": dict(sorted(collections.Counter(r["role"] for r in rows).items())),
  "manifest_target_reference_files": sum(bool(r["declared_target_references"]) for r in rows),
  "module_path_caveat": "Candidate paths from directory structure; no Rust module/cfg/macro reachability proof.",
  "by_boundary": dict(sorted(collections.Counter(r["boundary_for_discussion"] for r in rows).items())),
  "math_dependency_packages": sorted(math_deps),
  "method_limits": ["Discovery terms/package membership may overinclude or miss indirect physics relations.",
   "Lexical extraction is not Rust AST/cfg/macro resolution.", "Excerpts and test declarations are not execution or a full semantic audit.",
   "Mutation counts in comments were not independently verified.", "Dependency package membership does not establish file-level physics usage."]}
 (OUT / "scan_summary.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
 print(json.dumps(meta, ensure_ascii=False, indent=2), flush=True)

if __name__ == "__main__":
 main()
