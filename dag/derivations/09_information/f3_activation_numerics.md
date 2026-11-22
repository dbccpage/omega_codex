# LGGR I F3 numerical curve and grid search

This supplement ports the published float64 activation-density curve and its 1,001-point grid search to Rust. It is stacked on the conditional F3 derivation (PR #174, current head be7fb44d340ebb52ee7dce2868a71ebb08d53cf3; original proof/test head ebac995de81a772340efd08600f2eb8695b2fae6). Remote main was refreshed to fd8ce2aa37ef211c7d6059a1844ea56b4ba53521; the intervening PR #171 is a host-compatibility audit, not a supplied real host. No pull request is merged by this work.

## Source behavior retained

Source: LGGR 5a132051a6ca5f44eed0d3e72c964d524b04208f, Volume I code/epk_core.py lines 1010–1047 and code/tests/test_epk_core.py lines 557–579 and 871–875. The published files are unchanged.

C = c_base + (1-c_base)*alpha^gamma_c; D = clip(d_base+kappa*alpha^gamma_d,0,1); S = C*(1-D). Defaults remain (0.5,0.5,0,0.8,1.5). Only D is clipped. The Rust slice interface preserves input order and length; it represents one-dimensional float64 arrays, not NumPy dtype coercion, subclasses, broadcasting, or ndarray shape metadata. Scalar parameters remain unrestricted binary64 values. Invalid fractional powers and NaNs propagate numerically; Python warning emission is recorded in the reference but is not a Rust warning API.

The optimizer evaluates all 1001 points, including both endpoints. It multiplies each integer index by the rounded 1/1000 step and explicitly sets the final endpoint to one, matching NumPy linspace. Strict score improvement retains the first tie; the first NaN wins. Empty slices are accepted by the curve and yield no result in the standalone argmax helper; the optimizer always has its fixed nonempty grid. It returns the actual sampled alpha and score, not a continuous optimum.

NumPy 2.4.2 dispatches ndarray raised to the Python float 0.5 through sqrt. The initial generic-pow port failed the negative-infinity probe; the repaired port uses sqrt for this case. This is consequential for nonfinite inputs, not just precision. Integer-valued Rust parameters are represented as Python float values in the comparison, as the source annotations/defaults specify. General powers use platform powf. [NumPy dispatch source](https://github.com/numpy/numpy/blob/v2.4.2/numpy/_core/src/multiarray/number.c), [linspace source](https://github.com/numpy/numpy/blob/v2.4.2/numpy/_core/function_base.py), [argmax first-tie contract](https://numpy.org/doc/stable/reference/generated/numpy.argmax.html), [Rust power precision](https://doc.rust-lang.org/std/primitive.f64.html#method.powf).

## Original implementation comparison

The declared corpus contains 16 parameter models. Each is run at all 1001 grid points, 15 probes (negative values, signed zero, smallest positive subnormal, endpoints, values above one, infinities and NaN), and the original five-point array: 16,336 rows. Parameters include the defaults, low/zero defect, a linear quadratic peak, constant/tied scores, clipping on both sides, general fractional exponents 0.7 and 2.3, unrestricted capability, negative kappa/exponents, zero exponents, NaN and infinity.

A read-only run of the unchanged published source, using existing Python 3.12.10 and NumPy 2.4.2 on Windows, captured every alpha/C/D/S bit pattern and each optimizer's index, alpha and score. Bytecode writes were disabled; no dependency was installed. The capture metadata binds the source, corpus, capture procedure and binary table. Normal tests use only Rust and Lean and never execute Python or rewrite reference evidence.

On the checked platform, every finite output matches the original bits, all 16 selected indices/alpha bits match, and four differing output patterns are NaN representations. The finite comparison policy permits 32*epsilon*max(1,abs(actual),abs(reference)), with exact infinity signs and matching NaN classification. This is an explicit test budget, not a theorem that powf satisfies it on every platform or input. All original output bits are retained even where the comparison treats NaN payloads or signed zeros as equivalent.

## Lean reuse and independent executable check

The existing SingleCrossing module, all 20 theorem declarations, source proofs and their receipt are reused without edits. The three archived integer sign theorems are axiom-free; the conditional analytic theorem retains its existing propext/Quot.sound dependencies. No new theorem or axiom is introduced by this numerical port. The grid does not establish the theorem's hypotheses.

A separate executable oracle imports that module and uses Lean core Float.Model software binary64 arithmetic, with no native Float operations. It computes 3003 grid rows for the default, linear-peak, and zero-exponent models. Default half powers are independently evaluated using software square root and x*sqrt(x). This alternate evaluation has its stated rounding comparison; it is not represented as the exact libm power operation. Grid bits are checked exactly. Arbitrary powers such as 0.7/2.3 are covered by the original NumPy capture, not this oracle.

Six unconditional Rust tests cover the published fixtures, input semantics, all original-reference rows/optimizer results, eight corrupted binary tables, actual Lean execution with thirteen corrupted text tables, and input custody. Corruptions cover every column, identities/order, missing/extra bytes or newline, duplicate/swapped rows and noncanonical indices. Successful comparison precedes negative controls. These are malformed-evidence and behavioral controls, not claims of a comprehensive mutation campaign.

## Derivation boundary

The Rust implementation/checks and this evidence are attached to DER-9132. Its status stays DERIVED_CONDITIONALLY. OWE-204 still requires a compatible real host and mean-value existence for the intended source curves; the current graph does not derive those assumptions from this grid. There is no all-input NumPy equivalence theorem, no native-warning/dtype compatibility claim, no general continuous optimum, and no primitive derivation of the single-crossing signs. Full F3 import and LGGR deletion eligibility remain false.

## Reproduction

Use the pinned Lean 4.33.0 toolchain and existing offline Cargo cache. From Omega root:

~~~text
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_activation_density -- --test-threads=1 --nocapture
~~~

[Corpus](der_9127/numerical_port/corpus.json), [NumPy metadata](der_9127/numerical_port/numpy_reference.json), [binary source outputs](der_9127/numerical_port/numpy_reference.bin), [Lean oracle](../../../lean4/DerivationSources/09_information/der_9127/numerical_port/NumericOracle.lean), [comparison](der_9127/numerical_port/lean_comparison.tsv), [source custody](der_9127/numerical_port/source_custody.json), [validation](der_9127/numerical_port/validation.json). The binary layout is specified in the metadata and checked by Rust.

For auditing the one-time capture, the exact source-bound procedure follows. This is preserved documentation, not an active project Python checker. Save it outside the source archive and invoke an existing compatible interpreter with -B, passing Omega root, this evidence directory, and the unchanged LGGR epk_core.py path. It refuses to overwrite the reference binary. Running it again requires a fresh output directory containing the same corpus; historical files are not refreshed.

~~~python
import sys, json, pathlib, hashlib, struct, importlib.util, platform, warnings
import numpy as np
root=pathlib.Path(sys.argv[1]); output=root/sys.argv[2]; source=pathlib.Path(sys.argv[3])
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='b770fe94f33942e83a4b4a826af621da322be20b71cd55da0dddbf73974bc2c3'
spec=json.loads((output/'corpus.json').read_text())
module_spec=importlib.util.spec_from_file_location('published_epk',source)
module=importlib.util.module_from_spec(module_spec); sys.modules[module_spec.name]=module; module_spec.loader.exec_module(module)
def value(b): return struct.unpack('<d',struct.pack('<Q',int(b)))[0]
def bits(v): return str(struct.unpack('<Q',struct.pack('<d',float(v)))[0])
blocks=[]; maxima=[]; warning_rows=[]
with warnings.catch_warnings(record=True) as seen:
 warnings.simplefilter('always')
 for model in spec['models']:
  p=[value(x) for x in model['bits']]
  groups=[np.linspace(0.,1.,1001),np.array([value(x) for x in spec['probes']],dtype=np.float64),np.array([value(x) for x in spec['source_test_points']],dtype=np.float64)]
  for alpha in groups:
   c,d,s=module.ReliabilityModels.activation_density_curve(alpha,*p)
   blocks.append(np.column_stack((alpha,c,d,s)).astype('<f8').tobytes())
  a,s=module.ReliabilityModels.find_optimal_activation_density(*p)
  maxima.append({'name':model['name'],'alpha_bits':bits(a),'score_bits':bits(s),'index':int(np.where(groups[0]==a)[0][0])})
 warning_rows=[{'category':x.category.__name__,'message':str(x.message),'line':x.lineno} for x in seen]
blob=b''.join(blocks)
assert not (output/'numpy_reference.bin').exists()
(output/'numpy_reference.bin').write_bytes(blob)
meta={'schema':'omega_codex.f3_numpy_reference/1','python':sys.version,'numpy':np.__version__,'platform':platform.platform(),'source_sha256':hashlib.sha256(raw).hexdigest(),'source_commit':'5a132051a6ca5f44eed0d3e72c964d524b04208f','source_path':'atlas/archive/papers/010_lggr_i_evaluated_path_kernels/code/epk_core.py','corpus_sha256':hashlib.sha256((output/'corpus.json').read_bytes()).hexdigest(),'driver_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'reference_sha256':hashlib.sha256(blob).hexdigest(),'layout':'model order; each model has grid 1001, probes 15, source points 5; each row is 4 little-endian binary64 values: alpha, C, D, S','models':len(spec['models']),'rows':len(blob)//32,'bytes':len(blob),'maxima':maxima,'warnings':warning_rows,'source_unchanged':hashlib.sha256(source.read_bytes()).hexdigest()==hashlib.sha256(raw).hexdigest()}
(output/'numpy_reference.json').write_text(json.dumps(meta,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'numpy':np.__version__,'rows':meta['rows'],'bytes':len(blob),'source_unchanged':meta['source_unchanged'],'maxima':maxima},indent=2))
~~~
