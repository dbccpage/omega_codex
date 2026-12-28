from pathlib import Path
import hashlib,json
w=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
cold=Path(json.loads((w/'cold_extraction.json').read_text())['extraction'])
expected=json.loads((w/'cold_original_seal.json').read_text())
changed=[p for p,h in expected.items() if not (cold/p).is_file() or hashlib.file_digest((cold/p).open('rb'),'sha256').hexdigest()!=h]
result={'sealed_files':len(expected),'changed':changed,'full_census_sha256':hashlib.sha256((cold/'lean4/FullCensus.lean').read_bytes()).hexdigest()}
(w/'cold_final_seal.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result));assert not changed


from pathlib import Path
import hashlib,json,zipfile
r=Path.cwd()
old=r.parent/'research/2026_10_23_contextual_review/historical_release/contextual_prediction_v1_8_2_2026-10-23.zip'
out=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
proofs={}
with zipfile.ZipFile(old) as z:
 for p in sorted((r/'lean4').glob('*.lean')):
  if p.stem in {'Census','FullCensus','lakefile'}:continue
  rel=p.relative_to(r).as_posix();original=z.read(r.name+'/'+rel)
  proofs[rel]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'identical_to_v1_8_2':original==p.read_bytes()}
assert all(v['identical_to_v1_8_2'] for v in proofs.values()),proofs
(out/'unchanged_proofs.json').write_text(json.dumps(proofs,indent=2)+'\n')
print('All',len(proofs),'Lean proof/driver module sources byte-identical to previous v1.8.2 archive')


from pathlib import Path
import os,json,hashlib,zipfile,shutil
source=Path(r'C:\Users\a343o\source\repos\the_symbol_game\omega_engine_atlas\coda_atlas\F004_papers\012_rsi\001_contextual_prediction_and_self_certification')
w=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
parent=w.parent/'cp183'
parent.mkdir(exist_ok=False)
archive=source/(source.name+'_2026-10-23.zip')
with zipfile.ZipFile(archive) as z:
 for i in z.infolist():
  p=Path(i.filename)
  assert p.parts[0]==source.name and '..' not in p.parts and not p.is_absolute()
 z.extractall(parent)
cold=parent/source.name
assert not (cold/'lean4/.lake').exists()
try:os.link(archive,cold/archive.name)
except OSError:shutil.copyfile(archive,cold/archive.name)
entries={}
for line in (cold/'SHA256SUMS').read_text().splitlines():
 if not line or line.startswith('#'):continue
 digest,relative=line.split('  ',1)
 entries[relative]=digest
entries['SHA256SUMS']=hashlib.sha256((cold/'SHA256SUMS').read_bytes()).hexdigest()
(w/'cold_original_seal.json').write_text(json.dumps(entries,indent=2)+'\n')
record={'archive':str(archive),'extraction':str(cold),'no_initial_lake_cache':True,'sealed_files':len(entries),'sha256':hashlib.file_digest(archive.open('rb'),'sha256').hexdigest()}
(w/'cold_extraction.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))


from pathlib import Path
import hashlib,json,shutil,datetime
r=Path(r'C:\Users\a343o\source\repos\the_symbol_game\omega_engine_atlas\coda_atlas\F004_papers\012_rsi\001_contextual_prediction_and_self_certification')
w=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
e=r.parent/'research/2026_10_23_contextual_review'
hashfile=lambda p: hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
labels=['source_tests_verified','source_named_verified','source_full_census','source_execution_replay','repaired_review','pdf_build','archive_build','source_deposit','cold_extract','cold_tests','cold_independent_review','cold_deposit_lean','cold_seal','cold_future_reproduction']
runs={label:json.loads((w/(label+'.json')).read_text()) for label in labels}
assert all(x['exit_code']==0 for x in runs.values())
archive=r/(r.name+'_2026-10-23.zip')
extraction=json.loads((w/'cold_extraction.json').read_text())
seal=json.loads((w/'cold_final_seal.json').read_text())
future=json.loads((w/'cold_reproduction.json').read_text())
assert not seal['changed'] and future['unchanged_envelope']
assert hashfile(archive)==extraction['sha256']==future['sha256'][archive.name]
source=json.loads((r/'docs/source_verification_v1_8_3.json').read_text())
independent=json.loads((w/'cold_independent_results.json').read_text())
assert independent['fuzz']['cases']==1000 and not independent['fuzz']['mismatches']
for rel,digest in source['source_sha256'].items():assert hashfile(r/rel)==digest,rel
logs=e/'verification_logs';logs.mkdir(exist_ok=True)
for p in w.iterdir():
 if p.is_file() and p.suffix in {'.json','.txt','.py','.png'}:shutil.copyfile(p,logs/p.name)
old=e/'historical_release/contextual_prediction_v1_8_2_2026-10-23.zip'
record={'schema':'contextual-prediction.release-verification.v1','edition':'1.8.3','date_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review_target_commit':source['review_target_commit'],'working_tree_base_commit_observed':source['working_tree_base_commit'],'source_verification':source,'archive':{'path':str(archive),'bytes':archive.stat().st_size,'sha256':hashfile(archive)},'previous_archive':{'path':str(old),'bytes':old.stat().st_size,'sha256':hashfile(old)},'extraction':extraction,'extracted_tests':{'passed':218,'failed':0},'extracted_lean':{'fresh_package_build':True,'initial_lake_cache':False,'dependency_scope':'Pinned offline vendored dependencies, including their supplied compiled artifacts. Not a fresh bootstrap of Mathlib from source.','named_theorems':161,'full_declarations':941,'execution_comparisons':95,'approved_axioms':['propext','Quot.sound','Classical.choice']},'cold_independent_review':independent,'seal':seal,'later_date_reproduction':future,'runs':runs,'scope_limits':['Windows Python 3.12 and Lean 4.35.0; no native Linux run','CRLF and LF no-write regressions, with mocked Lean subprocess for orchestration only','Actual Lean compilation and census replay performed separately in source and extracted package','No new native Rust, live-provider or universal Python-refinement claim','No process-termination or concurrent-edit transaction guarantee'],'failed_attempts_preserved':{'source_tests':'Stale uncertainty source-hash binding after checker edit; refreshed explicitly, then passed','source_tests_sealed':'Test injection accidentally also intercepted backup restoration; fixture corrected','source_tests_release':'Test injection also intercepted manifest promotion; fixture narrowed to the staged ZIP'} }
record['review_packet_sha256']={p.relative_to(e/'supplied_packet').as_posix():hashfile(p) for p in sorted((e/'supplied_packet').rglob('*')) if p.is_file()}
(e/'verification.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8',newline='\n')
body=f'''# Contextual Prediction v1.8.3 — review repair and release verification

All three API and reproducibility findings are repaired. The user-supplied review targets v1.6.0 at `{source['review_target_commit']}`; the same defects were present in the local v1.8.2 release. This v1.8.3 repair is bound by exact source and archive hashes, not represented as a new Git commit or publication. Paper 000 remains unchanged.

| Check | Current result |
| --- | --- |
| Source Python suite | 218 passed, including 48 new API/release regressions |
| Freshly extracted Python suite | 218 passed |
| Supplied independent LP replay, source and extracted package | 1,000 exact checks each, zero SciPy disagreements: 435 optimal, 269 infeasible, 296 unbounded |
| Contextuality fixtures | Five exact source-bound certificates reproduced |
| Actual named Lean audit | 161 theorems, 49 without axioms |
| Actual full Lean audit | 941 declarations across 17 modules |
| Actual Lean/Python execution comparison | 95 complete outputs matched |
| Fresh extracted Lean/deposit verifier | Passed, starting with no package `.lake` cache |
| Original sealed bytes after complete verification | All 305 unchanged, including `FullCensus.lean` and the manifest |
| Full archive rebuild under simulated 2031-04-09 clock | Byte-identical archive and both manifests; pinned publication date 2026-10-23 |
| Documents | 17-page PDF; 50 matched formula occurrences; zero missing glyphs and overfull boxes; pages 1 and 15 visually inspected |
| Mathematical source change | All 17 Lean proof/driver module files byte-identical to v1.8.2 |

Only `propext`, `Quot.sound`, and `Classical.choice` occur in the censuses. These proof results are actual Lean executions, separate from the mocked subprocesses used to test census file-write behavior. The cold package build uses the pinned offline dependency bundle and its supplied compiled artifacts; it does not bootstrap Mathlib from source.

The optimal checker now accepts original integer/Fraction inputs and rejects malformed witnesses without raising. The outer defect checker is defensive as well. Full-census check mode is read-only, with regeneration reserved for `--write`; a final manifest check compares against original expectations even if a manifest were rewritten. The release tool pins names/timestamps to publication metadata, requires `--new-release` for version/date changes, validates staging before promotion, and restores the previous envelope on the tested ordinary promotion exception.

The CRLF/LF tests prohibit file-writing calls on both success and failure paths. This was verified on Windows, not Linux. The production-size later-date rebuild complements the small regression fixture. Replacement rollback is not a crash-atomic or concurrent-edit transaction guarantee.

Archive: `{archive.name}`  
Size: {archive.stat().st_size:,} bytes  
SHA-256: `{hashfile(archive)}`

The prior v1.8.2 archive is preserved under `historical_release/`; the review packet is preserved verbatim under `supplied_packet/`. `verification.json` binds their hashes, current source hashes, invocation commands, timings and log paths. `verification_logs/` retains successful and failed development attempts. One source-suite failure was a stale source binding; two intermediate regression failures came from an overly broad failure-injection fixture. The corrected source and cold suites both pass. The supplied independent script's hardcoded old commit identifier is retained as source material, not used as an identity claim for the current files.

The standalone ZIP includes the review packet, replay scripts, current source verification records, proof reports, fixtures, regressions and vendored dependency closure. This external receipt records the final archive identity and cold verification to avoid an archive-self-hash cycle. Earlier Rust/gateway/live-model records remain historical; no new such execution is claimed.
'''
(e/'verification.md').write_text(body,encoding='utf-8',newline='\n')
print(json.dumps({'receipt':str(e/'verification.md'),'archive_sha256':record['archive']['sha256'],'all_checks_passed':True},indent=2))


"""Independent review probes; no modifications to the reviewed source tree.

Usage: python independent_review.py SOURCE_DIRECTORY OUTPUT_JSON
SciPy is a numerical cross-check, not a proof oracle. Certificate checks below
use exact Fraction arithmetic independently of the package's checker functions.
The census subprocess is mocked only to isolate its Python file-write behavior.
"""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from unittest.mock import patch
from types import SimpleNamespace
import hashlib
import json
import random
import shutil
import sys
import tempfile

ROOT = Path(sys.argv[1]).resolve()
sys.path[:0] = [str(ROOT / 'code'), str(ROOT / 'tools')]
import contextuality_lp as lp
import replay_full_axiom_census as census
import rebuild_release as release
from scipy.optimize import linprog

def dot(a, b):
    assert len(a) == len(b)
    return sum((Q(x) * Q(y) for x, y in zip(a, b)), Q(0))

def independently_check(c, A, b, cert, kind):
    n, m = len(c), len(b)
    if kind == 'infeasible':
        assert len(cert.dual) == m
        assert all(sum((Q(A[i][j])*cert.dual[i] for i in range(m)), Q(0)) >= 0 for j in range(n))
        assert dot(b, cert.dual) < 0
    elif kind == 'unbounded':
        assert len(cert.primal) == len(cert.direction) == n
        assert all(x >= 0 for x in cert.primal + cert.direction)
        assert all(dot(row, cert.primal) == v and dot(row, cert.direction) == 0 for row, v in zip(A, b))
        assert dot(c, cert.direction) < 0
    else:
        assert len(cert.primal) == n and len(cert.dual) == m
        assert all(x >= 0 for x in cert.primal)
        assert all(dot(row, cert.primal) == v for row, v in zip(A, b))
        assert all(sum((Q(A[i][j])*cert.dual[i] for i in range(m)), Q(0)) <= c[j] for j in range(n))
        assert dot(c, cert.primal) == dot(b, cert.dual) == cert.value

def fuzz():
    rng = random.Random(20261023)
    counts = Counter()
    mismatches = []
    for trial in range(1000):
        n, m = rng.randrange(1, 7), rng.randrange(0, 6)
        c = [rng.randrange(-5, 6) for _ in range(n)]
        A = [[rng.randrange(-4, 5) for _ in range(n)] for _ in range(m)]
        witness = [rng.randrange(0, 5) for _ in range(n)]
        b = [sum(x*y for x, y in zip(row, witness)) for row in A] if trial % 2 else [rng.randrange(-8, 9) for _ in range(m)]
        try:
            cert = lp.solve_standard(c, A, b, max_pivots=1000)
            kind = 'optimal'
        except lp.CertifiedInfeasible as exc:
            cert, kind = exc.certificate, 'infeasible'
        except lp.CertifiedUnbounded as exc:
            cert, kind = exc.certificate, 'unbounded'
        except lp.Refusal as exc:
            mismatches.append({'trial': trial, 'refusal': exc.kind, 'c': c, 'A': A, 'b': b})
            continue
        independently_check(c, A, b, cert, kind)
        numeric = linprog(c, A_eq=A if m else None, b_eq=b if m else None, bounds=(0, None), method='highs', options={'presolve': False})
        numeric_kind = {0: 'optimal', 2: 'infeasible', 3: 'unbounded'}.get(numeric.status, 'numeric_unresolved')
        counts[kind] += 1
        if numeric_kind != kind or (kind == 'optimal' and abs(float(cert.value) - numeric.fun) > 1e-7 * max(1, abs(numeric.fun))):
            mismatches.append({'trial': trial, 'exact_kind': kind, 'numeric_kind': numeric_kind, 'numeric_message': numeric.message, 'c': c, 'A': A, 'b': b})
    return {'seed': 20261023, 'cases': 1000, 'outcomes': dict(counts), 'mismatches': mismatches}

def optimal_checker_boundary():
    c, A, b = [1], [[1]], [1]
    cert = lp.solve_standard(c, A, b)
    result = {'certificate_value': str(cert.value), 'integer_replay': lp.verify_standard(c, A, b, cert),
              'fraction_replay': lp.verify_standard([Q(1)], [[Q(1)]], [Q(1)], cert)}
    try:
        result['none_certificate'] = lp.verify_standard([Q(1)], [[Q(1)]], [Q(1)], None)
    except Exception as exc:
        result['none_certificate_exception'] = type(exc).__name__ + ': ' + str(exc)
    return result

def census_write_probe():
    # Do not invoke Lean or claim that the mocked transcript verifies any proof.
    with tempfile.TemporaryDirectory(prefix='census-review-') as directory:
        root = Path(directory)
        lean = root / 'lean4'
        lean.mkdir()
        for p in (ROOT / 'lean4').glob('*.lean'):
            shutil.copy2(p, lean / p.name)
        shutil.copy2(ROOT / 'lean4/full_axiom_report.txt', lean / 'full_axiom_report.txt')
        path = lean / 'FullCensus.lean'
        before = path.read_bytes()
        stored = (lean / 'full_axiom_report.txt').read_text()
        output = '\n'.join(line for line in stored.splitlines() if line.startswith("'")) + '\n'
        with patch.object(census.subprocess, 'run', return_value=SimpleNamespace(returncode=0, stdout=output, stderr='')):
            exit_code = census.replay(root, check=True)
        after = path.read_bytes()
        return {'isolated_python_orchestration_only': True, 'lean_subprocess_mocked': True,
                'exit_code': exit_code, 'changed': before != after,
                'before_bytes': len(before), 'after_bytes': len(after),
                'before_sha256': hashlib.sha256(before).hexdigest(),
                'after_sha256': hashlib.sha256(after).hexdigest(),
                'difference_is_only_CRLF_to_LF': before.replace(b'\r\n', b'\n') == after}

def later_date_release_probe():
    with tempfile.TemporaryDirectory(prefix='release-date-review-') as directory:
        root = Path(directory) / 'paper'
        root.mkdir()
        data = b'{"publication_date":"2026-10-21"}\n'
        (root / 'zenodo_metadata.json').write_bytes(data)
        (root / 'MANIFEST.sha256').write_text(hashlib.sha256(data).hexdigest() + '  zenodo_metadata.json\n')
        release.refresh(root)
        return {'fixture_metadata_date': '2026-10-21',
                'produced_archive': [p.name for p in root.glob('*.zip')],
                'errors': release.validate(root)}

if __name__ == '__main__':
    report = {'source_commit': 'e15a9d4ac6298524ce370cae679314aa0fef7585',
              'fresh_lean_build': False, 'fuzz': fuzz(),
              'optimal_checker_boundary': optimal_checker_boundary(),
              'census_write_probe': census_write_probe(),
              'later_date_release_probe': later_date_release_probe()}
    Path(sys.argv[2]).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


from pathlib import Path
import fitz,json
root=Path.cwd()
out=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
doc=fitz.open(root/'contextual_prediction_monograph.pdf')
selected={0}
for i,page in enumerate(doc):
    if 'Version 1.8.3 repairs' in page.get_text() or 'process termination' in page.get_text(): selected.add(i)
for i in sorted(selected):
    doc[i].get_pixmap(matrix=fitz.Matrix(1.2,1.2)).save(out/f'pdf_page_{i+1}.png')
print(json.dumps({'pages':len(doc),'preview_pages':[i+1 for i in sorted(selected)]}))


from pathlib import Path
import hashlib,json,shutil,datetime
r=Path.cwd()
w=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
dest=r/'docs/review_2026_10_23_checks'
for name in ['source_execution_replay.txt','source_execution_replay.json']:
 shutil.copyfile(w/name,dest/name)
labels=['source_tests_verified','source_named_verified','source_full_census','source_execution_replay','repaired_review','pdf_build']
runs={label:json.loads((w/(label+'.json')).read_text()) for label in labels}
assert all(record['exit_code']==0 for record in runs.values())
paths=['code/contextuality_lp.py','code/tests/test_review_boundaries.py','tools/rebuild_release.py','tools/replay_full_axiom_census.py','tools/replay_lean_axiom_census.py','verify_deposit.py','lean4/source_hashes.json','lean4/FullCensus.lean','lean4/axiom_report.txt','lean4/full_axiom_report.txt','docs/lp_certificates.json','docs/simplex_execution_cases.json','docs/render_receipt.json']
record={'schema':'contextual-prediction.source-verification.v1','edition':'1.8.3','date':'2026-10-23','working_tree_base_commit':'bf6b87751e254c7aeac5ebf1b26f51bdcabaaa67','review_target_commit':'e15a9d4ac6298524ce370cae679314aa0fef7585','scope':'Current source package on Windows; extracted archive verification is recorded separately outside the archive. No new Rust or live provider trial.','tests':{'passed':218,'failed':0,'new_regressions':48},'lean':{'named_theorems':161,'named_without_axioms':49,'full_declarations':941,'modules':17,'actual_build_and_replay':True,'unchanged_proof_module_bytes':17,'approved_axioms':['propext','Quot.sound','Classical.choice']},'execution_comparisons':95,'contextuality_fixtures':5,'independent_lp_cases':1000,'lp_outcomes':{'optimal':435,'infeasible':269,'unbounded':296},'lp_mismatches':0,'source_sha256':{p:hashlib.sha256((r/p).read_bytes()).hexdigest() for p in paths},'runs':runs,'pdf':{'pages':17,'visually_inspected':[1,15],'formula_occurrences':50,'missing_glyphs':0,'overfull_hboxes':0},'evidence_ceiling':'Finite regression checks and actual scoped Lean executions; no universal Python refinement or crash-atomic multi-file promotion theorem.'}
(r/'docs/source_verification_v1_8_3.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8',newline='\n')
print('Recorded source verification and logs')


from pathlib import Path
import importlib.util,datetime,json,hashlib
root=Path.cwd()
spec=importlib.util.spec_from_file_location('rebuild',root/'tools/rebuild_release.py');module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
archive=module.archive_path(root)
hashfile=lambda p: hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
paths=[archive,root/'MANIFEST.sha256',root/'SHA256SUMS']
before={p.name:hashfile(p) for p in paths}
class LaterDate(datetime.date):
 @classmethod
 def today(cls):return cls(2031,4,9)
module.datetime.date=LaterDate
module.refresh(root)
errors=module.validate(root)
after={p.name:hashfile(p) for p in paths}
assert not errors,errors
assert before==after,(before,after)
record={'simulated_today':'2031-04-09','publication_date':'2026-10-23','unchanged_envelope':True,'sha256':after,'validation_errors':errors}
w=Path(r'C:\Users\a343o\.codex\visualizations\2026\10\21\01a15f49-0b77-7152-8513-136fd3bd1071\contextual_review_20261023')
(w/'cold_reproduction.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))


from pathlib import Path
import os,sys,json,time,datetime,subprocess
n=Path(__file__).parent
label=sys.argv[1];args=[sys.executable,'-X','utf8',*sys.argv[2:]]
env=dict(os.environ,PYTHONUTF8='1',PYTHONDONTWRITEBYTECODE='1',PYTEST_DISABLE_PLUGIN_AUTOLOAD='1',ELAN_HOME=r'C:\Users\a343o\source\repos\.elan')
env['PATH']=r'C:\Users\a343o\source\repos\.elan\toolchains\leanprover--lean4---v4.35.0\bin;C:\Users\a343o\AppData\Local\Pandoc;C:\Users\a343o\AppData\Local\Programs\MiKTeX\miktex\bin\x64;'+env['PATH']
env.pop('PYTHONPATH',None);env.pop('CARGO_TARGET_DIR',None)
start=time.time();print('Running',label,flush=True)
with (n/(label+'.txt')).open('w',encoding='utf-8',newline='\n') as log:
 p=subprocess.Popen(args,cwd=Path.cwd(),env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',bufsize=1)
 for line in p.stdout:
  log.write(line);log.flush();print(line,end='',flush=True)
 rc=p.wait()
receipt={'label':label,'command':args,'cwd':str(Path.cwd()),'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'seconds':time.time()-start,'exit_code':rc,'log':label+'.txt'}
(n/(label+'.json')).write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(receipt),flush=True);sys.exit(rc)


