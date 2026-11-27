"""One-shot physics layout migration; keeps preimages and a file disposition ledger."""
from pathlib import Path
import argparse,collections,hashlib,json,os,re,runpy,subprocess,tomllib,zipfile
ROOT=Path(__file__).resolve().parents[3]
SRC=ROOT/"code/rust/src"
OUT=Path(__file__).resolve().parent
QP="code/rust/src/quantum_physics"
NEW="code/rust/src/sciences/physics/quantum_physics"
ROOTS={
 QP:NEW,
 "code/rust/src/qed":NEW+"/electrodynamics",
 "code/rust/src/majorana":NEW+"/majorana",
 "code/rust/src/fsp":NEW+"/fermion_sign_problem",
 "code/rust/src/mub":NEW+"/mub",
 "code/rust/src/gleason_checks":NEW+"/verification/gleason_checks",
 "code/rust/src/chsh_norm_admission":NEW+"/foundations/chsh_norm_admission",
 "code/rust/src/classical_action_wave":NEW+"/semiclassical/classical_action_wave",
 "code/rust/src/ravera_dfm":NEW+"/field_theory/dressing_field_method",
 "code/rust/src/tfqm_tensor_composition":NEW+"/states/tensor_composition",
 "code/rust/src/omega_general_relativity":"code/rust/src/sciences/physics/relativity/general_relativity",
 "code/rust/src/least_action_replay":"code/rust/src/sciences/physics/verification/least_action_replay",
 "code/rust/src/wdp_quantum_supplements":NEW+"/supplements",
 "code/rust/src/gauge_selection":NEW+"/foundations/gauge_selection",
}
GROUPS={
 "states":"quantum_state density_matrix hilbert_space purification bell_state ghz_state w_state qubit_bloch_map ancilla_capacity superselection_sector sector_conditioning composition_tensor_mub bipartite_operator",
 "observables":"observable pauli local_operator_algebra packed_hermitian commuting_observables",
 "measurement":"measurement measurement_update instruments exact_instrument instrument_repeatability tomography classical_structure",
 "foundations/born_rule":"born_effect_valuation born_hermitian_valuation busch_effects gaussian_frame_readout power_rule_outcomes frame_function_polytope phase_readout",
 "foundations/bell":"finite_bell_extension finite_bell_preparation finite_chsh_correlations quantum_correlation composition_quantum_bound tensor_commuting_correlation_frontier no_signalling",
 "foundations/contextuality":"contextuality_obstruction kochen_specker parity_context_packet pauli_context_table",
 "foundations/reconstruction":"complex_structure_selector inner_product_uniqueness heisenberg_representation_uniqueness hilbert_lift_completion composition_tomography separating_predictions projective_preservers pairing_audit carrier_tests phase_blind_quotient stochastic_unitary_boundary dynamics_dichotomy operational_axiom_selection",
 "dynamics":"quantum_hamiltonian finite_schrodinger_step dynamics discrete_time_stone heisenberg_picture finite_report_dynamics quantum_walk perturbation_theory continuous_time_locality_limit richardson mass_phase_embedding time_sliced_action_shadow path_integral graded_path_sum coherent_interference cancellation_certificates holonomy_interference population_shadow phase_averaged_shadow",
 "channels":"quantum_channel exact_channel completely_positive_map kraus_operators cptp_channels_stinespring stinespring_dilation cptp_trajectory_verifier difference_transport_channel classical_storage",
 "histories":"decoherence_functional chain_histories everett relative_state_branching branch_finegraining",
 "information":"entropy entropy_bounds entropy_solver entanglement fidelity quantum_entropy_cone quantum_mutual_information quantum_relative_entropy process_matrix norm_approximation_frontier",
 "computing":"teleportation grover shor phase_estimation topological_quantum_computing",
 "error_correction":"cochain_repair_code toric_code stabilizer_code_distance repair_capacity threshold_repair_certificate product_defect_bound",
 "many_body":"adaptive_integrator lattice_gauge_manybody_benchmark signed_sampling",
 "matter":"anyon anyon_model modular_tensor_category r_matrix pair_exchange_characters pauli_spin_statistics_graph",
 "scattering":"s_matrix scattering_amplitude",
 "gravity":"quantum_regge_bridge finite_spinfoam finite_spinfoam_suite regge_gravity_ghz_chern_finite_maps spin_area_spectrum spin_structure_obstruction simplicial_entropy_schedule simplicial_grav regge_walk",
 "geometry":"u1_graph_connection u1_gauge_triviality quaternion_gauge_shadow complex_realification transport_isometry_orbits embedding_relativity",
 "field_models":"algebraic_qft meron_source_field meron_spatial_source meron_time_refinement",
 "representations":"mub wigner finite_wigner higher_dim",
 "refinement":"growth_refinement refinement_subsystem_tower tower_topological_completion",
 "obstructions":"gauge_cochain_complex trace_distance_quotient trace_observer_certificate residual_density_calculus qddc",
 "verification":"derivation_dag_witnesses causal_prices evidence_routes finite_witness observer_functor obstruction_calc packet_protocol qm_suite quantum_packet report_fiber suites textbook_problems tower_walk tower_walk_validator legacy_suites four_wall_reconstruction quantum_import_finite_maps",
 "entrypoints":"cli exact_token engine_bridge bridge",
}
MATH={
 "group_param":("functional/src/group_parameter.rs","engine_functional::group_parameter"),
 "exact_operator":("functional/src/operator_theory/exact_operator.rs","engine_functional::operator_theory::exact_operator"),
 "exact_hermitian":("functional/src/operator_theory/exact_hermitian.rs","engine_functional::operator_theory::exact_hermitian"),
 "hermitian_spectral":("functional/src/operator_theory/hermitian_spectral.rs","engine_functional::operator_theory::hermitian_spectral"),
 "trace_norm_certificate":("functional/src/operator_theory/trace_norm_certificate.rs","engine_functional::operator_theory::trace_norm_certificate"),
 "continuum":("functional/src/operator_theory/finite_commutator_obstruction.rs","engine_functional::operator_theory::finite_commutator_obstruction"),
 "dagger_category":("category_theory/src/dagger_category.rs","engine_category_theory::dagger_category"),
 "frobenius_algebra":("category_theory/src/frobenius_algebra.rs","engine_category_theory::frobenius_algebra"),
 "yang_baxter_equation":("fusion_categories/src/yang_baxter_equation.rs","engine_fusion_categories::yang_baxter_equation"),
 "u1_phase_completion":("algebraic_fields/src/u1_phase_completion.rs","algebraic_fields::u1_phase_completion"),
 "exact_entropy":("finite_probability/rational_spectrum_entropy.rs","engine_finite_probability::rational_spectrum_entropy"),
 "majorization":("finite_probability/spectral_majorization.rs","engine_finite_probability::spectral_majorization"),
 "finite_geometry":("solvers/src/finite_geometry.rs","engine_solvers::finite_geometry"),
 "tower":("number_theory/src/cyclotomic_carrier_tower.rs","engine_number_theory::cyclotomic_carrier_tower"),
 "domain::gaussian_rational":("algebraic_fields/src/gaussian_identities.rs","algebraic_fields::gaussian_identities"),
 "domain::cyclotomic_tower":("algebraic_fields/src/finite_cyclotomic_tower.rs","algebraic_fields::finite_cyclotomic_tower"),
 "domain::primitive_difference":("number_theory/src/finite_difference.rs","engine_number_theory::finite_difference"),
 "domain::primitives":("finite_probability/normalization_witness.rs","engine_finite_probability::normalization_witness"),
}
GROUPS["foundations/reconstruction"]+=" commutator"
GROUPS["information"]+=" no_cloning"
GROUPS["dynamics"]+=" unitary_operator"
CHEM="code/rust/src/sciences/chemistry"
CHEMFILES=set("quantum_chemistry quantum_chemistry_chain hamiltonian_chemistry hartree_fock density_functional_theory electron_correlation basis_set orbital slater_determinant".split())
def sha(data):return hashlib.sha256(data).hexdigest()
def rel(p):return p.relative_to(ROOT).as_posix()
def safe(p):
 p=p.resolve()
 if not p.is_relative_to((ROOT/"code/rust").resolve()):raise ValueError("outside Rust source: "+str(p))
 return p
def rewrite_groups(body,prefix=""):
 body=body.strip()
 parts=[];depth=0;start=0
 for i,c in enumerate(body):
  if c=="{":depth+=1
  elif c=="}":depth-=1
  elif c=="," and depth==0:
   parts.append(body[start:i]);start=i+1
 parts.append(body[start:])
 out=[]
 for part in parts:
  part=part.strip()
  if not part:continue
  if "{" in part:
   at=part.index("{");before=part[:at].strip().rstrip(":")
   inner=part[at+1:part.rfind("}")]
   out+=rewrite_groups(inner,"::".join(x for x in [prefix,before] if x))
  else:
   leaf="::".join(x for x in [prefix,part] if x)
   leaf=re.sub(r"::self(?=\s+as\s+|$)","",leaf)
   out.append(leaf)
 return out

def apply_prepared():
 report=json.loads((OUT/"migration_plan.json").read_text(encoding="utf-8"))
 rows=[json.loads(s) for s in (OUT/"relocation_map.jsonl").read_text(encoding="utf-8").splitlines()]
 # The build guard runs immediately before source writes, not before preparation.
 result=subprocess.run(["powershell.exe","-NoProfile","-Command","$taskRoot = 'C:\\Users\\a343o\\.codex\\worktrees\\rust-layout-math-phase1\\omega_codex'; @(Get-CimInstance Win32_Process | Where-Object { $_.Name -match '^(cargo|rustc)\\.exe$' -and $_.CommandLine -like ('*'+$taskRoot+'*') }).Count; exit 0"],capture_output=True,encoding="utf-8",errors="replace")
 count=result.stdout.strip()
 if result.returncode or count not in ("0",):
  print(json.dumps({"applied":False,"deferred":"Another Rust build is active","process_count":count}),flush=True)
  return
 with zipfile.ZipFile(OUT/"migration_payload.zip") as archive:
  payload={n:archive.read(n) for n in archive.namelist()}
 for row in rows:
  old=safe(ROOT/row["from"]);new=safe(ROOT/row["to"])
  current=old if old.exists() else new
  if not current.exists() or sha(current.read_bytes()) not in (row["before_sha256"],row["after_sha256"]):
   raise ValueError("Concurrent source change: "+row["from"])
  if old!=new and old.exists() and new.exists():raise ValueError("Destination collision: "+row["to"])
 for name in report["new_files"]:
  p=safe(ROOT/name)
  if p.exists() and p.read_bytes()!=payload[name]:raise ValueError("New-file collision: "+name)
 for row in rows:
  if row["from"]!=row["to"]:
   old=safe(ROOT/row["from"]);new=safe(ROOT/row["to"])
   if old.exists():
    new.parent.mkdir(parents=True,exist_ok=True);old.rename(new)
 for name,data in payload.items():
  p=safe(ROOT/name);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
 for directory in sorted({p for r in rows if r["from"]!=r["to"] for p in (ROOT/r["from"]).parents if p.is_relative_to(SRC) and p!=SRC},key=lambda p:len(p.parts),reverse=True):
  try:directory.rmdir()
  except OSError:pass
 for row in rows:
  if sha((ROOT/row["to"]).read_bytes())!=row["after_sha256"]:raise ValueError("Post-move hash mismatch: "+row["to"])
 report["applied"]=True
 (OUT/"migration_plan.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
 print(json.dumps(report,indent=2),flush=True)


def main(apply=False):
 groups_pre={stem for stems in GROUPS.values() for stem in stems.split()}
 unknown=[p.stem for p in (ROOT/QP/"src").glob("*.rs") if p.stem not in groups_pre and p.stem not in MATH and p.stem not in ("lib","api")]
 if unknown:raise ValueError("Unassigned modules: "+", ".join(unknown))
 from concurrent.futures import ThreadPoolExecutor
 allpaths=[p for tree in [SRC,ROOT/"code/rust/tests"] for p in tree.rglob("*") if p.is_file()]
 pattern="engine_quantum_physics|quantum_physics|qed|majorana|gleason_checks|chsh_norm_admission|classical_action_wave|ravera_dfm|tfqm_tensor_composition|wdp_quantum_supplements|gauge_selection|omega_general_relativity|least_action_replay|src/fsp|src/mub"
 found=subprocess.run(["rg","-l","--hidden","-g","*.rs",pattern,"code/rust/src","code/rust/tests"],cwd=ROOT,encoding="utf-8",errors="replace",capture_output=True)
 if found.returncode not in (0,1):raise ValueError(found.stderr)
 selected={rel((ROOT/line).resolve()) for line in found.stdout.splitlines()}
 chosen=[p for p in allpaths if p.name in ("Cargo.toml","lib.rs") or rel(p) in selected or "/sciences/chemistry/" in rel(p) or any(rel(p).startswith(r+"/") for r in ROOTS)]
 print(f"Reading {len(chosen)} relevant source files from {len(allpaths)} enumerated files",flush=True)
 with ThreadPoolExecutor(max_workers=4) as pool:
  files=dict(pool.map(lambda p:(rel(p),p.read_bytes()),chosen))

 files["code/rust/Cargo.toml"]=(ROOT/"code/rust/Cargo.toml").read_bytes()
 manifests={n:tomllib.loads(b.decode("utf-8-sig")) for n,b in files.items() if n.endswith("Cargo.toml")}
 owners={}
 for name in files:
  owners[name]=next((n for n in sorted(manifests,key=len,reverse=True) if name.startswith(n.rsplit("/",1)[0]+"/")),None)
 groups={stem:group for group,stems in GROUPS.items() for stem in stems.split()}
 moves={}
 for old in files:
  mapped=old
  for before,after in sorted(ROOTS.items(),key=lambda p:len(p[0]),reverse=True):
   if old==before or old.startswith(before+"/"):mapped=after+old[len(before):];break
  if old.startswith(QP+"/src/"):
   sub=old[len(QP+"/src/"):]
   key=sub[:-3].replace("/", "::") if sub.endswith(".rs") else None
   if key in MATH:mapped="code/rust/src/"+MATH[key][0]
   elif "/" not in sub and sub.endswith(".rs") and sub not in ("lib.rs","api.rs"):
    stem=sub[:-3]
    if stem not in groups:raise ValueError("unassigned QM module: "+stem)
    mapped=NEW+"/src/"+groups[stem]+"/"+sub
   elif sub.startswith("mub/"):mapped=NEW+"/src/representations/"+sub
   elif sub.startswith("regge_walk/"):mapped=NEW+"/src/gravity/"+sub
   elif sub.startswith("quantum_import_finite_maps/"):mapped=NEW+"/src/verification/"+sub
  if old.startswith(QP+"/src/campaigns/"):mapped=NEW+"/src/verification/campaigns/"+old.split("/src/campaigns/",1)[1]
  if old==QP+"/src/domain/mod.rs":mapped=NEW+"/src/verification/domain_checks.rs"
  if old==QP+"/src/domain/finite_spinfoam_model.rs":mapped=NEW+"/src/gravity/finite_spinfoam_model.rs"
  if old.startswith(CHEM+"/src/") and Path(old).stem in CHEMFILES and Path(old).suffix==".rs":mapped=CHEM+"/src/quantum/"+Path(old).name
  if old.startswith("code/rust/src/qed/src/fqcd/"):
   tail=old.split("/fqcd/",1)[1]
   mapped=NEW+"/chromodynamics/src/"+("lib.rs" if tail=="mod.rs" else tail)
  if old.startswith(QP+"/src/data/") and any(t in Path(old).name for t in ["rational_","real_field_","quintic_","cyclotomic_fixtures","spectral_factor_binding"]):
   mapped="code/rust/src/algebraic_fields/fixtures/field_extensions/"+Path(old).name
  if mapped!=old:moves[old]=mapped
 if len(set(moves.values()))!=len(moves):raise ValueError("duplicate destinations")
 for old,new in moves.items():
  safe(ROOT/old);safe(ROOT/new)
  if (ROOT/new).exists() and new not in moves:raise ValueError("destination exists: "+new)
 parent_targets=collections.defaultdict(set)
 for old,new in moves.items():parent_targets[str((ROOT/old).parent.resolve())].add(str((ROOT/new).parent.resolve()))
 def mapped(path):
  name=rel(path.resolve()) if path.resolve().is_relative_to(ROOT) else None
  if name in moves:return ROOT/moves[name]
  options=parent_targets.get(str(path.resolve()),set())
  if len(options)==1:return Path(next(iter(options)))
  if name:
   for a,b in sorted(ROOTS.items(),key=lambda p:len(p[0]),reverse=True):
    if name==a or name.startswith(a+"/"):return ROOT/(b+name[len(a):])
  return path
 def module_path(path,oldname):
  # Specific state adapter is separated before the general math namespace.
  substitutions={"trace_norm_certificate::trace_distance_enclosure":"engine_quantum_physics::state_trace_distance::trace_distance_enclosure",**{k:v[1] for k,v in MATH.items()}}
  aliases=re.findall(r"(?:use|extern\s+crate)\s+engine_quantum_physics\s+as\s+(\w+)",files.get(oldname,b"").decode("utf-8-sig"))
  for alias in aliases:
   if path.startswith(alias+"::"):path="engine_quantum_physics::"+path[len(alias)+2:]
  qowner=oldname.startswith(QP+"/")
  if qowner and any(path==k or path.startswith(k+"::") for k in MATH):path="crate::"+path
  for key,target in sorted(substitutions.items(),key=lambda p:len(p[0]),reverse=True):
   for lead in (["engine_quantum_physics::"]+["crate::","super::"] if qowner else ["engine_quantum_physics::"]):
    if path==lead+key or path.startswith(lead+key+"::"):
     path=target+path[len(lead+key):];break
  path=path.replace("omega_qed::fqcd::","omega_qcd::")
  if oldname.startswith("code/rust/src/qed/"):path=path.replace("crate::fqcd::","omega_qcd::")
  own=owners.get(oldname)
  package=manifests.get(own,{}).get("package",{}).get("name")
  if oldname in moves and package and oldname[len(QP+"/src/"):-3].replace("/", "::") in MATH if oldname.startswith(QP+"/src/") else False:
   destination=moves[oldname]
   if "/functional/" in destination:newpkg="engine_functional"
   elif "/category_theory/" in destination:newpkg="engine_category_theory"
   elif "/fusion_categories/" in destination:newpkg="engine_fusion_categories"
   elif "/algebraic_fields/" in destination:newpkg="algebraic_fields"
   elif "/finite_probability/" in destination:newpkg="engine_finite_probability"
   elif "/number_theory/" in destination:newpkg="engine_number_theory"
   else:newpkg="engine_solvers"
   if path.startswith(newpkg+"::"):path="crate::"+path[len(newpkg)+2:]
  return path
 helper=runpy.run_path(str(OUT/"build_inventory.py"));mask=helper["mask"]
 print(f"Prepared {len(moves)} file destinations; reading source references",flush=True)
 texts={n:b.decode("utf-8-sig") for n,b in files.items() if n.endswith((".rs",".toml",".md"))}
 edited={};additions={}
 # Move the density-specific wrapper and its integration test out of the math providers.
 trace=texts[QP+"/src/trace_norm_certificate.rs"]
 marker="/// Certified distance for complete density operators, preserving coherences."
 at=trace.index(marker);end=trace.index("/// Square-root trace",at)
 wrapper=trace[at:end]
 texts[QP+"/src/trace_norm_certificate.rs"]=trace[:at]+trace[end:]
 additions[NEW+"/src/information/state_trace_distance.rs"]="//!\u0020Trace distance for validated complete quantum density states.\nuse engine_functional::operator_theory::trace_norm_certificate::{trace_norm_enclosure, TraceNormError};\nuse engine_number_theory::rational::rq;\n\n"+wrapper
 # A cross-layer unit test belongs with the physical entropy adapter.
 entname=QP+"/src/exact_entropy.rs";ent=texts[entname]
 fs=helper["functions"](ent)
 test=next(f for f in fs if f["name"]=="entropy_enclosures_have_declared_width_and_intersect_density_enclosures")
 lines=ent.splitlines(keepends=True);start=test["line"]-2
 while start>0 and not lines[start].strip().startswith("#[test]"):start-=1
 block="".join(lines[start:test["end_line"]])
 texts[entname]="".join(lines[:start]+lines[test["end_line"]:])
 budget=next(f["source"] for f in fs if f["name"]=="budget")
 additions[NEW+"/src/information/spectrum_entropy_comparison.rs"]="//!\u0020Quantum-state versus rational-spectrum entropy comparison.\n#[cfg(test)]\nmod tests {\nuse engine_finite_probability::rational_spectrum_entropy::*;\nuse engine_number_theory::integer_factorization::FactorizationBudget;\nuse engine_number_theory::rational::{ri,rq,Rational};\nuse num_bigint::BigInt;\n"+budget+"\n"+block+"\n}\n"
 # Generic square-root trace is now called from physical consumers across the crate boundary.
 texts[QP+"/src/trace_norm_certificate.rs"]=texts[QP+"/src/trace_norm_certificate.rs"].replace("pub(crate) fn positive_sqrt_trace","pub fn positive_sqrt_trace").replace("pub(crate) fn eigenvalue_ranges","pub fn eigenvalue_ranges")
 for index,(name,s) in enumerate(texts.items(),1):
  if index%1000==0:print(f"Processed {index}/{len(texts)} source documents",flush=True)
  original=files[name].decode("utf-8-sig");newname=moves.get(name,name)
  if name.endswith("Cargo.toml"):
   oldbase=(ROOT/name).parent;newbase=(ROOT/newname).parent
   def cargopath(m):
    value=m[2]
    target=mapped((oldbase/value).resolve())
    return m[1]+os.path.relpath(target,newbase).replace("\\","/")+m[3]
   s=re.sub(r'(\bpath\s*=\s*")([^"]+)(")',cargopath,s)
   if name=="code/rust/Cargo.toml":
    for a,b in ROOTS.items():s=s.replace('"'+a[len("code/rust/"):]+'"','"'+b[len("code/rust/"):]+'"')
    s=s.replace('"src/tfqm_*"','"'+NEW[len("code/rust/"):]+'/states/tensor_composition"')
    at=s.index("\n]",s.index("members = ["))
    s=s[:at]+'\n    "'+NEW[len("code/rust/"):]+'/chromodynamics",'+s[at:]
   if s!=original:edited[newname]=s
   continue
  if not name.endswith(".rs"):continue
  oldbase=(ROOT/name).parent;newbase=(ROOT/newname).parent
  # Repoint literal file includes and explicit module paths.
  def sourcepath(m):
   value=m[2]
   if value.startswith("/") or "\\" in value:return m[0]
   target=(oldbase/value).resolve()
   if target.is_relative_to(ROOT) and (target.exists() or rel(target) in moves):
    return m[1]+os.path.relpath(mapped(target),newbase).replace("\\","/")+m[3]
   return m[0]
  s=re.sub(r'((?:#\[\s*path\s*=\s*|include(?:_str|_bytes)?!\(\s*)")([^"]+)(")',sourcepath,s)
  oldmanifest=owners.get(name)
  if oldmanifest and oldmanifest in moves:
   mb=(ROOT/oldmanifest).parent;nb=(ROOT/moves[oldmanifest]).parent
   def anchored(m):
    target=mapped((mb/m[2].lstrip("/")).resolve())
    return m[1]+'"'+"/"+os.path.relpath(target,nb).replace("\\","/")+'"'
   s=re.sub(r'(env!\("CARGO_MANIFEST_DIR"\)\s*,\s*)"(/[^"]+)"',anchored,s)
  # Rewrite imports as explicit direct-owner paths, including nested use trees.
  masked=mask(s);changes=[]
  for m in re.finditer(r"(?m)^([ \t]*)(pub(?:\([^)]*\))?\s+)?use\s+([^;]+);",masked):
   raw=s[m.start(3):m.end(3)]
   leaves=rewrite_groups(raw)
   remapped=[]
   for leaf in leaves:
    before=leaf.split(" as ",1)[0].strip();after=module_path(before,name)
    alias=leaf[len(before):]
    if not alias and before.split("::")[-1]!=after.split("::")[-1] and not before.endswith("*"):
     alias=" as "+before.split("::")[-1]
    remapped.append(after+alias)
   if any(a!=b for a,b in zip(leaves,remapped)):
    pub=(m[2] or "");indent=m[1]
    changes.append((m.start(),m.end(),"\n".join(indent+pub+"use "+v+";" for v in remapped)))
  for a,b,v in reversed(changes):s=s[:a]+v+s[b:]
  # Qualified references outside imports, while preserving string/comment bytes.
  masked=mask(s);changes=[]
  pattern=r"\b(?:engine_quantum_physics|omega_qed|engine_functional|engine_category_theory|engine_finite_probability|engine_fusion_categories|engine_number_theory|algebraic_fields|engine_solvers|crate|super)::(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*"
  aliases=re.findall(r"use\s+engine_quantum_physics\s+as\s+(\w+)",s)
  if aliases:pattern=pattern.replace("engine_quantum_physics|","engine_quantum_physics|"+"|".join(map(re.escape,aliases))+"|",1)
  for m in re.finditer(pattern,masked):
   before=s[m.start():m.end()];after=module_path(before,name)
   if before!=after:changes.append((m.start(),m.end(),after))
  for a,b,v in reversed(changes):s=s[:a]+v+s[b:]
  if name.startswith(QP+"/src/") and name in moves and moves[name].startswith("code/rust/src/category_theory/"):
   s=re.sub(r"use\s+engine_functional::operator_theory::exact_hermitian::gi;\s*","",s)
   s=s.replace("gi(","GaussianRat::from_ints(")
  if name==QP+"/src/lib.rs":
   def qmod(m):
    visibility,stem=(m[1] or ""),m[2];old=QP+"/src/"+stem+".rs"
    if old not in files:old=QP+"/src/"+stem+"/mod.rs"
    if stem in MATH:return ""
    if old in moves:return '#[path = "'+os.path.relpath(ROOT/moves[old],(ROOT/newname).parent).replace("\\","/")+'"]\n'+visibility+"mod "+stem+";"
    return m[0]
   s=re.sub(r"(?m)^(pub\s+)?mod\s+(\w+);",qmod,s)
   s+='\n#[path = "information/state_trace_distance.rs"]\npub mod state_trace_distance;\n#[path = "information/spectrum_entropy_comparison.rs"]\nmod spectrum_entropy_comparison;\n'
  if name==QP+"/src/domain/mod.rs":
   s=s.replace("pub mod finite_spinfoam_model;", '#[path = "../gravity/finite_spinfoam_model.rs"]\npub mod finite_spinfoam_model;')
   for key in ["gaussian_rational","cyclotomic_tower","primitive_difference","primitives"]:
    s=s.replace("pub mod "+key+";","use "+MATH["domain::"+key][1]+" as "+key+";")
  if name==CHEM+"/src/lib.rs":
   s=re.sub(r"(?m)^pub mod (\w+);",lambda m:('#[path = "quantum/'+m[1]+'.rs"]\npub mod '+m[1]+';') if m[1] in CHEMFILES else m[0],s)
  if name=="code/rust/src/qed/src/lib.rs":s=s.replace("pub mod fqcd;","")
  # Current runtime source paths change; historical Origin/PROVENANCE lines do not.
  def livepath(m):
   value=m[1]
   if "Origin:" in value or "Claim:" in value:return m[0]
   for a,b in sorted(moves.items(),key=lambda p:len(p[0]),reverse=True):
    if value==a:return '"'+b+'"'
   for a,b in sorted(ROOTS.items(),key=lambda p:len(p[0]),reverse=True):
    if value==a or value.startswith(a+"/"):return '"'+b+value[len(a):]+'"'
   return m[0]
  s=re.sub(r'"([^"\n]*code/rust/src/[^"\n]*)"',livepath,s)
  if s!=original or name in [QP+"/src/trace_norm_certificate.rs",entname]:edited[newname]=s
 for n,s in list(additions.items()):
  if n.endswith(".rs"):
   for key,value in sorted(MATH.items(),key=lambda kv:len(kv[0]),reverse=True):s=s.replace("crate::"+key+"::",value[1]+"::")
   additions[n]=s
 # Add mathematical module declarations without placing physics dependencies in math.
 modules={
 "functional/src/operator_theory/mod.rs":["exact_hermitian","exact_operator","hermitian_spectral","trace_norm_certificate","finite_commutator_obstruction"],
 }
 additions["code/rust/src/functional/src/operator_theory/mod.rs"]="//! Exact finite operator mathematics, independent of quantum-state models.\n"+"\n".join("pub mod "+n+";" for n in modules["functional/src/operator_theory/mod.rs"])+"\n"
 roots={
 "functional/src/lib.rs":["operator_theory","group_parameter"],
 "category_theory/src/lib.rs":["dagger_category","frobenius_algebra"],
 "fusion_categories/src/lib.rs":["yang_baxter_equation"],
 "algebraic_fields/src/lib.rs":["gaussian_identities","finite_cyclotomic_tower","u1_phase_completion"],
 "finite_probability/lib.rs":["rational_spectrum_entropy","spectral_majorization","normalization_witness"],
 "number_theory/src/lib.rs":["cyclotomic_carrier_tower","finite_difference"],
 "solvers/src/lib.rs":["finite_geometry"],
 }
 for path,mods in roots.items():
  path="code/rust/src/"+path
  s=edited.get(path,texts[path])
  for mod in mods:
   if re.search(r"\bmod\s+"+mod+r"\s*;",s):raise ValueError("existing module: "+path+":"+mod)
   s+="\npub mod "+mod+";\n"
  edited[path]=s
 # New QCD package retains the existing module implementation and crate hook.
 qcd=NEW+"/chromodynamics"
 additions[qcd+"/Cargo.toml"]='[package]\nname = "omega_qcd"\nversion = "0.1.0"\nedition = "2021"\nlicense = "PolyForm-Noncommercial-1.0.0"\n\n[lib]\ndoctest = false\n\n[dependencies]\nnum-bigint = "0.4"\nnum-rational = "0.4"\nnum-traits = "0.2"\n\n[build-dependencies]\ngovernance = { path = "'+os.path.relpath(ROOT/"code/rust/src/governance",ROOT/qcd).replace("\\","/")+'" }\n'
 additions[qcd+"/build.rs"]=files["code/rust/src/qed/build.rs"].decode("utf-8-sig")
 # Cross-crate consumers must declare their new direct mathematical providers.
 newpackage_roots={v["package"]["name"]:(moves.get(n,n),v) for n,v in manifests.items() if "package" in v}
 newpackage_roots["omega_qcd"]=(qcd+"/Cargo.toml",tomllib.loads(additions[qcd+"/Cargo.toml"]))
 required=collections.defaultdict(set)
 for old in files:
  if not old.endswith(".rs"):continue
  if old not in moves and old not in texts:continue
  newname=moves.get(old,old);s=edited.get(newname,texts.get(old,""))
  owner=next((n for n,v in sorted(newpackage_roots.values(),key=lambda nv:len(nv[0]),reverse=True) if newname.startswith(n.rsplit("/",1)[0]+"/")),None)
  if not owner:continue
  package=next((p for p,(n,v) in newpackage_roots.items() if n==owner),None)
  for dep in ["engine_functional","engine_category_theory","engine_finite_probability","engine_fusion_categories","engine_number_theory","algebraic_fields","engine_solvers","omega_qcd"]:
   prior=files[old].decode("utf-8-sig")
   prior_owner=moves.get(owners.get(old),owners.get(old))
   if dep!=package and dep+"::" in s and (owner!=prior_owner or (newname in edited and dep+"::" not in prior)):required[owner].add(dep)
 for manifest,deps in required.items():
  original_path=next((n for n in manifests if moves.get(n,n)==manifest),None)
  value=manifests[original_path]
  existing=set(value.get("dependencies",{}))
  missing=deps-existing
  if missing:
   s=edited.get(manifest,texts[original_path]);entries=[]
   for dep in sorted(missing):
    target=newpackage_roots[dep][0]
    entries.append(dep+' = { path = "'+os.path.relpath((ROOT/target).parent,(ROOT/manifest).parent).replace("\\","/")+'" }')
   marker="[dependencies]"
   if marker in s:s=s.replace(marker,marker+"\n"+"\n".join(entries),1)
   else:s+="\n[dependencies]\n"+"\n".join(entries)+"\n"
   edited[manifest]=s
 print("Validated source transformations; checking dependency graph",flush=True)
 # Validate normal dependency graph before any filesystem changes.
 future={}
 for old,value in manifests.items():
  name=moves.get(old,old)
  future[name]=tomllib.loads(edited.get(name,texts[old]))
 future[qcd+"/Cargo.toml"]=tomllib.loads(additions[qcd+"/Cargo.toml"])
 graph={n:set() for n in future}
 for n,value in future.items():
  for dep in value.get("dependencies",{}).values():
   if isinstance(dep,dict) and "path" in dep:
    target=rel(((ROOT/n).parent/dep["path"]/"Cargo.toml").resolve())
    if target in future:graph[n].add(target)
 def visit(n,stack,done):
  if n in stack:raise ValueError("dependency cycle: "+" -> ".join(stack+[n]))
  if n in done:return
  for t in graph[n]:visit(t,stack+[n],done)
  done.add(n)
 done=set()
 for n in graph:visit(n,[],done)
 payload={**{moves.get(n,n):b for n,b in files.items() if n in moves},**{n:s.encode("utf-8") for n,s in edited.items()},**{n:s.encode("utf-8") for n,s in additions.items()}}
 dispositions=[{"from":n,"to":moves.get(n,n),"before_sha256":sha(b),"after_sha256":sha(payload[moves.get(n,n)])} for n,b in files.items() if n in moves or moves.get(n,n) in edited]
 newfiles=sorted(additions)
 report={"revision":subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,encoding="utf-8",errors="replace").strip(),"moved_files":len(moves),"edited_files":len(edited),"new_files":newfiles,"math_modules":len(MATH),"normal_dependency_graph":"acyclic","applied":False}
 (OUT/"migration_plan.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
 (OUT/"relocation_map.jsonl").write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in dispositions),encoding="utf-8")
 with zipfile.ZipFile(OUT/"migration_payload.zip","w",zipfile.ZIP_DEFLATED) as z:
  for n,b in payload.items():z.writestr(n,b)
 with zipfile.ZipFile(OUT/"migration_preimages.zip","w",zipfile.ZIP_DEFLATED) as z:
  for row in dispositions:z.writestr(row["from"],files[row["from"]])
 print(json.dumps(report,indent=2),flush=True)
 if apply:apply_prepared()

if __name__=="__main__":
 parser=argparse.ArgumentParser();parser.add_argument("--apply",action="store_true");parser.add_argument("--resume",action="store_true")
 args=parser.parse_args()
 if args.resume:apply_prepared()
 else:main(args.apply)
