//! Replays tests/test_ir_subsumption.py for `normal_forms::ir::subsumption`.
//!
//! Expected lines were printed by the Python source with the same inputs; the
//! seeded trials rebuild the Python fixtures through `PyRandom`.

#[path = "ir_support.rs"]
mod support;

use normal_forms::domain::relational::{attr_set, FunctionalDependency};
use normal_forms::ir::*;
use serde_json::json;
use support::{py_bool, row, rows};

const PY_SPEC: &str = r#"
same|True|nf.classical.bcnf(['k']->['v', 'w']) subsumes nf.classical.bcnf(['k']->['v', 'w']).
key|False|Key field mismatch: id != pk
mode|False|Law mode mismatch: functional_dependency != representation_transport
floor|False|Weaker spec requires support floor |X| >= 2, but stronger spec does not.
irr|False|Weaker spec requires irreflexivity declaration, but stronger spec does not.
prot|False|Weaker spec requires protected law declaration that is absent.
contract|False|Contract 'nf.classical.bcnf' does not subsume 'nf.classical.6nf'.
det|False|Determinant ('k', 'x') is not a subset of ('k',).
dep|False|Dependent ('v', 'z') is not a subset of ('v', 'w').
known|False|Weaker determinant ('k', 'q') references attributes outside stronger checked set ['k', 'v', 'w'].
ok|True|nf.classical.bcnf(['k']->['v', 'w']) subsumes nf.classical.1nf(['k', 'v']->['w']).
tr_ok|True|nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
tr_bad|False|Representation transport specs differ on source, target, or protected fields.
other|False|Unsupported law_mode for subsumption: weird
cyc|False
v|Explicit self-loop edge not permitted: nf.x <= nf.x
v|Antisymmetry violation (cycle detected): 'nf.classical.1nf' <= 'nf.classical.2nf' and 'nf.classical.2nf' <= 'nf.classical.1nf'
v|Antisymmetry violation (cycle detected): 'nf.classical.1nf' <= 'nf.classical.3nf' and 'nf.classical.3nf' <= 'nf.classical.1nf'
v|Antisymmetry violation (cycle detected): 'nf.classical.1nf' <= 'nf.classical.bcnf' and 'nf.classical.bcnf' <= 'nf.classical.1nf'
v|Antisymmetry violation (cycle detected): 'nf.classical.2nf' <= 'nf.classical.3nf' and 'nf.classical.3nf' <= 'nf.classical.2nf'
v|Antisymmetry violation (cycle detected): 'nf.classical.2nf' <= 'nf.classical.bcnf' and 'nf.classical.bcnf' <= 'nf.classical.2nf'
v|Antisymmetry violation (cycle detected): 'nf.classical.3nf' <= 'nf.classical.bcnf' and 'nf.classical.bcnf' <= 'nf.classical.3nf'
"#;

const PY_FD: &str = r#"
0d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
0u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
1d|False|Reject|4/1/0|PromoteToObstruction|
1u|False|Reject|4/1/0|PromoteToObstruction|
2d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
2u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
3d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
3u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
4d|False|Reject|4/1/0|PromoteToObstruction|
4u|False|Reject|4/1/0|PromoteToObstruction|
5d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
5u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
6d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
6u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
7d|False|Reject|4/1/0|PromoteToObstruction|
7u|False|Reject|4/1/0|PromoteToObstruction|
8d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
8u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
9d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
9u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
10d|False|Reject|4/1/0|PromoteToObstruction|
10u|False|Reject|4/1/0|PromoteToObstruction|
11d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
11u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
12d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
12u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
13d|False|Reject|4/1/0|PromoteToObstruction|
13u|False|Reject|4/1/0|PromoteToObstruction|
14d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
14u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
15d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
15u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
16d|False|Reject|4/1/0|PromoteToObstruction|
16u|False|Reject|4/1/0|PromoteToObstruction|
17d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
17u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
18d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
18u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
19d|False|Reject|4/1/0|PromoteToObstruction|
19u|False|Reject|4/1/0|PromoteToObstruction|
20d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
20u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
21d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
21u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
22d|False|Reject|4/1/0|PromoteToObstruction|
22u|False|Reject|4/1/0|PromoteToObstruction|
23d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
23u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
24d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
24u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
25d|False|Reject|4/1/0|PromoteToObstruction|
25u|False|Reject|4/1/0|PromoteToObstruction|
26d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
26u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
27d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
27u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
28d|False|Reject|4/1/0|PromoteToObstruction|
28u|False|Reject|4/1/0|PromoteToObstruction|
29d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
29u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
30d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
30u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
31d|False|Reject|4/1/0|PromoteToObstruction|
31u|False|Reject|4/1/0|PromoteToObstruction|
32d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
32u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
33d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
33u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
34d|False|Reject|4/1/0|PromoteToObstruction|
34u|False|Reject|4/1/0|PromoteToObstruction|
35d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
35u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
36d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
36u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
37d|False|Reject|4/1/0|PromoteToObstruction|
37u|False|Reject|4/1/0|PromoteToObstruction|
38d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
38u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
39d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
39u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
40d|False|Reject|4/1/0|PromoteToObstruction|
40u|False|Reject|4/1/0|PromoteToObstruction|
41d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
41u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
42d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
42u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
43d|False|Reject|4/1/0|PromoteToObstruction|
43u|False|Reject|4/1/0|PromoteToObstruction|
44d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
44u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
45d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
45u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
46d|False|Reject|4/1/0|PromoteToObstruction|
46u|False|Reject|4/1/0|PromoteToObstruction|
47d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
47u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
48d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
48u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
49d|False|Reject|4/1/0|PromoteToObstruction|
49u|False|Reject|4/1/0|PromoteToObstruction|
50d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
50u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
51d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
51u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
52d|False|Reject|4/1/0|PromoteToObstruction|
52u|False|Reject|4/1/0|PromoteToObstruction|
53d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
53u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
54d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
54u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
55d|False|Reject|4/1/0|PromoteToObstruction|
55u|False|Reject|4/1/0|PromoteToObstruction|
56d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
56u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
57d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
57u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
58d|False|Reject|4/1/0|PromoteToObstruction|
58u|False|Reject|4/1/0|PromoteToObstruction|
59d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
59u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
60d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
60u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
61d|False|Reject|4/1/0|PromoteToObstruction|
61u|False|Reject|4/1/0|PromoteToObstruction|
62d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
62u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
63d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
63u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
64d|False|Reject|4/1/0|PromoteToObstruction|
64u|False|Reject|4/1/0|PromoteToObstruction|
65d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
65u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
66d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
66u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
67d|False|Reject|4/1/0|PromoteToObstruction|
67u|False|Reject|4/1/0|PromoteToObstruction|
68d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
68u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
69d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
69u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
70d|False|Reject|4/1/0|PromoteToObstruction|
70u|False|Reject|4/1/0|PromoteToObstruction|
71d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
71u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
72d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
72u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
73d|False|Reject|4/1/0|PromoteToObstruction|
73u|False|Reject|4/1/0|PromoteToObstruction|
74d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
74u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
75d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
75u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
76d|False|Reject|4/1/0|PromoteToObstruction|
76u|False|Reject|4/1/0|PromoteToObstruction|
77d|False|Reject|4/2/1|AcceptAdmissibleCollision,PromoteToObstruction|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).
77u|False|Reject|4/3/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,PromoteToObstruction|
78d|True|Preserve|4/2/2|AcceptAdmissibleCollision,AcceptAdmissibleCollision|1<0:nf.classical.3nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.3nf(['k1', 'k2']->['v1']).;3<0:nf.classical.1nf<nf.classical.bcnf:nf.classical.bcnf(['k1']->['k2', 'v1', 'v2']) subsumes nf.classical.1nf(['k1']->['v1', 'v2']).
78u|True|Preserve|4/4/0|AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision,AcceptAdmissibleCollision|
79d|False|Reject|4/1/0|PromoteToObstruction|
79u|False|Reject|4/1/0|PromoteToObstruction|
"#;

const PY_CODA: &str = r#"
0d|False|Reject|2/1/0|TransportViolation|
0u|False|Reject|2/1/0|TransportViolation|
1d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
1u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
2d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
2u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
3d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
3u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
4d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
4u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
5d|False|Reject|2/1/0|TransportViolation|
5u|False|Reject|2/1/0|TransportViolation|
6d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
6u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
7d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
7u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
8d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
8u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
9d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
9u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
10d|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
10u|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
11d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
11u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
12d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
12u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
13d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
13u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
14d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
14u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
15d|False|Reject|2/1/0|TransportViolation|
15u|False|Reject|2/1/0|TransportViolation|
16d|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
16u|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
17d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
17u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
18d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
18u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
19d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
19u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
20d|False|Reject|2/1/0|TransportViolation|
20u|False|Reject|2/1/0|TransportViolation|
21d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
21u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
22d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
22u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
23d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
23u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
24d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
24u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
25d|False|Reject|2/1/0|TransportViolation|
25u|False|Reject|2/1/0|TransportViolation|
26d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
26u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
27d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
27u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
28d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
28u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
29d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
29u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
30d|False|Reject|2/1/0|TransportViolation|
30u|False|Reject|2/1/0|TransportViolation|
31d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
31u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
32d|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
32u|False|Refuse|2/1/0|SubsingletonCollapseRefusal|
33d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
33u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
34d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
34u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
35d|False|Reject|2/1/0|TransportViolation|
35u|False|Reject|2/1/0|TransportViolation|
36d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
36u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
37d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
37u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
38d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
38u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
39d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
39u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
40d|False|Reject|2/1/0|TransportViolation|
40u|False|Reject|2/1/0|TransportViolation|
41d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
41u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
42d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
42u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
43d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
43u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
44d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
44u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
45d|False|Reject|2/1/0|TransportViolation|
45u|False|Reject|2/1/0|TransportViolation|
46d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
46u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
47d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
47u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
48d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
48u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
49d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
49u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
50d|False|Reject|2/1/0|TransportViolation|
50u|False|Reject|2/1/0|TransportViolation|
51d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
51u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
52d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
52u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
53d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
53u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
54d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
54u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
55d|False|Reject|2/1/0|TransportViolation|
55u|False|Reject|2/1/0|TransportViolation|
56d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
56u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
57d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
57u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
58d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
58u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
59d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
59u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
60d|False|Reject|2/1/0|TransportViolation|
60u|False|Reject|2/1/0|TransportViolation|
61d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
61u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
62d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
62u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
63d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
63u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
64d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
64u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
65d|False|Reject|2/1/0|TransportViolation|
65u|False|Reject|2/1/0|TransportViolation|
66d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
66u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
67d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
67u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
68d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
68u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
69d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
69u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
70d|False|Reject|2/1/0|TransportViolation|
70u|False|Reject|2/1/0|TransportViolation|
71d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
71u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
72d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
72u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
73d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
73u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
74d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
74u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
75d|False|Reject|2/1/0|TransportViolation|
75u|False|Reject|2/1/0|TransportViolation|
76d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
76u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
77d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
77u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
78d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
78u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
79d|True|Quarantine|2/1/1|DegradedTransportWithLoss|1<0:nf.coda.mur_transport<nf.derivation.sernf:nf.derivation.sernf subsumes identical transport spec nf.coda.mur_transport.
79u|True|Quarantine|2/2/0|DegradedTransportWithLoss,DegradedTransportWithLoss|
"#;

fn lines(text: &str) -> Vec<&str> {
    text.lines().filter(|l| !l.is_empty()).collect()
}

fn pipeline_line(tag: &str, r: &SubsumptionOptimizationReceipt) -> String {
    let el: Vec<String> = r
        .elided_records
        .iter()
        .map(|e| {
            format!(
                "{}<{}:{}<{}:{}",
                e.elided_index, e.subsumed_by_index, e.elided_contract_id, e.subsumed_by_contract_id, e.reason
            )
        })
        .collect();
    let ex: Vec<&str> = r.executed_receipts.iter().map(|x| x.local_terminal.as_str()).collect();
    format!(
        "{tag}|{}|{}|{}/{}/{}|{}|{}",
        py_bool(r.admitted),
        r.final_terminal,
        r.input_pass_count,
        r.executed_pass_count,
        r.elided_pass_count,
        ex.join(","),
        el.join(";")
    )
}

fn fd(det: &[&str], dep: &[&str]) -> FunctionalDependency {
    FunctionalDependency::new(attr_set(det.iter().copied()), attr_set(dep.iter().copied())).unwrap()
}

fn spec(cid: &str, key: &str, dist: &[&str], col: &[&str], prot: &[&str]) -> NFKernelSpec {
    NFKernelSpec::new(cid, key, dist, col, prot)
}

fn transport(mut s: NFKernelSpec) -> NFKernelSpec {
    s.law_mode = LawMode::RepresentationTransport;
    s
}

#[test]
fn subsumption_poset_reflexivity_antisymmetry_and_transitivity() {
    let (ok, violations) = verify_subsumption_poset_laws(None);
    assert!(ok, "{violations:?}");
    assert_eq!(canonical_subsumption_arrows().len(), 13);
    assert!(subsumes_contract("nf.classical.6nf", "nf.classical.1nf", None));
    assert!(subsumes_contract("nf.classical.bcnf", "nf.classical.3nf", None));
    assert!(subsumes_contract("nf.classical.bcnf", "nf.classical.1nf", None));
    assert!(!subsumes_contract("nf.classical.1nf", "nf.classical.bcnf", None));
    assert!(!subsumes_contract("nf.classical.3nf", "nf.classical.bcnf", None));
    assert!(subsumes_contract("nf.derivation.apnf", "nf.wdp.wdnf", None));
    assert!(subsumes_contract("nf.derivation.apnf", "nf.derivation.pdnf", None));
    assert!(subsumes_contract("nf.wdp.wdnf", "nf.derivation.obnf", None));
    assert!(!subsumes_contract("nf.derivation.pdnf", "nf.derivation.apnf", None));
    assert!(subsumes_contract("nf.derivation.sernf", "nf.coda.mur_transport:DegradedTransportWithLoss", None));
    assert!(!subsumes_contract(
        "nf.coda.mur_transport:DegradedTransportWithLoss",
        "nf.coda.mur_transport:TransportOk",
        None
    ));
    assert!(!subsumes_contract("nf.classical.bcnf", "nf.coda.mur_transport", None));
    // Reflexive even for names outside the poset.
    assert!(subsumes_contract("nf.unknown", "nf.unknown", None));

    let mut cyclic = canonical_subsumption_arrows();
    cyclic.push(SubsumptionArrow::new("nf.classical.1nf", "nf.classical.bcnf", "classical", "synthetic cycle"));
    let (ok_cyc, cyc_violations) = verify_subsumption_poset_laws(Some(&cyclic));
    assert!(!ok_cyc);
    assert!(cyc_violations.iter().any(|v| v.contains("Antisymmetry violation")));
    assert!(subsumes_contract("nf.classical.1nf", "nf.classical.2nf", Some(&cyclic)));
}

#[test]
fn spec_subsumption_reasons_and_violation_list_match_python() {
    let base = spec("nf.classical.bcnf", "id", &["id", "k", "v", "w"], &["k"], &["v", "w"]);
    let mut no_floor = spec("nf.classical.bcnf", "id", &["id"], &["k"], &["v"]);
    no_floor.require_support_floor = false;
    let mut no_irr = spec("nf.classical.bcnf", "id", &["id"], &["k"], &["v"]);
    no_irr.require_irreflexivity_declaration = false;
    let mut weird = spec("x.mode", "id", &["id"], &["k"], &["v"]);
    weird.law_mode = LawMode::Other("weird".into());
    let cases: Vec<(&str, NFKernelSpec, NFKernelSpec)> = vec![
        ("same", base.clone(), base.clone()),
        ("key", base.clone(), spec("nf.classical.bcnf", "pk", &["id"], &["k"], &["v"])),
        ("mode", base.clone(), transport(spec("nf.classical.bcnf", "id", &["id"], &["k"], &["v"]))),
        ("floor", no_floor, base.clone()),
        ("irr", no_irr, base.clone()),
        ("prot", base.clone(), spec("nf.classical.3nf", "id", &["id"], &["k"], &[])),
        ("contract", base.clone(), spec("nf.classical.6nf", "id", &["id"], &["k"], &["v"])),
        (
            "det",
            spec("nf.classical.bcnf", "id", &["id"], &["k", "x"], &["v"]),
            spec("nf.classical.3nf", "id", &["id"], &["k"], &["v"]),
        ),
        ("dep", base.clone(), spec("nf.classical.3nf", "id", &["id"], &["k"], &["v", "z"])),
        ("known", base.clone(), spec("nf.classical.3nf", "id", &["id"], &["k", "q"], &["v"])),
        ("ok", base.clone(), spec("nf.classical.1nf", "id", &["id"], &["k", "v"], &["w"])),
        (
            "tr_ok",
            transport(spec("nf.derivation.sernf", "id", &["id", "a"], &["id"], &["id"])),
            transport(spec("nf.coda.mur_transport", "id", &["id", "a"], &["id"], &["id"])),
        ),
        (
            "tr_bad",
            transport(spec("nf.derivation.sernf", "id", &["id", "a"], &["id"], &["id"])),
            transport(spec("nf.coda.mur_transport", "id", &["id"], &["id"], &["id"])),
        ),
        ("other", weird.clone(), weird),
    ];
    let want = lines(PY_SPEC);
    for (i, (tag, a, b)) in cases.iter().enumerate() {
        let (ok, why) = subsumes_kernel_spec(a, b, None);
        assert_eq!(format!("{tag}|{}|{why}", py_bool(ok)), want[i]);
    }
    let mut cyc = canonical_subsumption_arrows();
    cyc.push(SubsumptionArrow::new("nf.classical.1nf", "nf.classical.bcnf", "classical", "synthetic cycle"));
    cyc.push(SubsumptionArrow::new("nf.x", "nf.x", "f", "loop"));
    let (ok, v) = verify_subsumption_poset_laws(Some(&cyc));
    let mut got = vec![format!("cyc|{}", py_bool(ok))];
    got.extend(v.iter().map(|x| format!("v|{x}")));
    assert_eq!(got, want[cases.len()..]);
}

#[test]
fn fd_kernel_subsumption_dead_check_elimination_equivalence_80_trials() {
    let mut rng = PyRandom::new(20261103);
    let heading = ["row_id", "k1", "k2", "v1", "v2", "v3"];
    let l = |d: &[&str], p: &[&str], c: &str| lower_fd_to_kernel_spec(&fd(d, p), "row_id", &heading, c, false);
    let want = lines(PY_FD);
    let (mut elision_trials, mut rejected_trials) = (0, 0);
    for trial in 0..80usize {
        let strong = l(&["k1"], &["k2", "v1", "v2"], "nf.classical.bcnf");
        let weak_1 = l(&["k1", "k2"], &["v1"], "nf.classical.3nf");
        let weak_2 = l(&["k1"], &["v1", "v2"], "nf.classical.1nf");
        let indep = l(&["v2"], &["v3"], "nf.classical.bcnf");
        assert!(subsumes_kernel_spec(&strong, &weak_1, None).0);
        assert!(subsumes_kernel_spec(&strong, &weak_2, None).0);
        assert!(!subsumes_kernel_spec(&strong, &indep, None).0);
        let specs = [strong, weak_1, indep, weak_2];
        let num_rows = rng.randint(4, 12);
        let mode = trial % 3;
        let mut data: Vec<Row> = (0..num_rows)
            .map(|idx| {
                let k = format!("k1_{}", idx / 2);
                row(json!({
                    "row_id": format!("r_{trial}_{idx}"), "k1": k, "k2": format!("k2_for_{k}"),
                    "v1": format!("v1_for_{k}"), "v2": format!("v2_for_{k}"), "v3": format!("v3_for_v2_{k}"),
                }))
            })
            .collect();
        if mode == 1 {
            let v = data[0]["k1"].clone();
            data[1].insert("k1".into(), v);
            data[1].insert("v1".into(), json!("broken_v1"));
        } else if mode == 2 {
            for (k, v) in [("k1", "group_a"), ("k2", "k2_a"), ("v1", "v1_a"), ("v2", "shared_v2"), ("v3", "v3_alpha")] {
                data[0].insert(k.into(), json!(v));
            }
            for (k, v) in [("k1", "group_b"), ("k2", "k2_b"), ("v1", "v1_b"), ("v2", "shared_v2"), ("v3", "v3_beta_conflict")] {
                data[1].insert(k.into(), json!(v));
            }
        }
        let dce = run_kernel_pipeline_with_dce(&specs, &data, true, None);
        let unopt = run_kernel_pipeline_with_dce(&specs, &data, false, None);
        assert_eq!(pipeline_line(&format!("{trial}d"), &dce), want[2 * trial]);
        assert_eq!(pipeline_line(&format!("{trial}u"), &unopt), want[2 * trial + 1]);
        assert_eq!(dce.admitted, unopt.admitted);
        assert_eq!(dce.certified, unopt.certified);
        assert_eq!(dce.final_terminal, unopt.final_terminal);
        if mode == 0 {
            elision_trials += 1;
            assert!(dce.admitted);
            assert_eq!((dce.elided_pass_count, dce.executed_pass_count, unopt.executed_pass_count), (2, 2, 4));
        } else {
            rejected_trials += 1;
            assert!(!dce.admitted);
            assert_eq!(dce.final_terminal, "Reject");
        }
    }
    assert!(elision_trials >= 25);
    assert!(rejected_trials >= 50);
}

#[test]
fn coda_mur_and_wdnf_subsumption_dce_80_trials() {
    let mut rng = PyRandom::new(20261104);
    let src = ["id", "doc_id", "amount", "debug_meta"];
    let want = lines(PY_CODA);
    for trial in 0..80usize {
        let n = rng.randint(1, 6);
        let data: Vec<Row> = (0..n)
            .map(|i| row(json!({"id": format!("id_{trial}_{i}"), "doc_id": format!("doc_{i}"), "amount": i * 10, "debug_meta": format!("m_{i}")})))
            .collect();
        let floor = trial % 2 == 0;
        let tgt: &[&str] = if trial % 5 == 0 { &["id", "amount"] } else { &["id", "doc_id", "amount"] };
        let a = lower_coda_mur_to_kernel_spec(&src, tgt, "id", &["id", "doc_id"], "nf.derivation.sernf", floor);
        let b = lower_coda_mur_to_kernel_spec(&src, tgt, "id", &["id", "doc_id"], "nf.coda.mur_transport", floor);
        let specs = [a, b];
        let dce = run_kernel_pipeline_with_dce(&specs, &data, true, None);
        let unopt = run_kernel_pipeline_with_dce(&specs, &data, false, None);
        assert_eq!(pipeline_line(&format!("{trial}d"), &dce), want[2 * trial]);
        assert_eq!(pipeline_line(&format!("{trial}u"), &unopt), want[2 * trial + 1]);
        assert_eq!(dce.admitted, unopt.admitted);
        assert_eq!(dce.final_terminal, unopt.final_terminal);
        if dce.admitted {
            assert_eq!((dce.elided_pass_count, dce.executed_pass_count), (1, 1));
        } else {
            assert!(["Refuse", "Reject"].contains(&dce.final_terminal.as_str()));
        }
    }
}

#[test]
fn subsumption_authority_firewall_invariants() {
    let data = rows(json!([{"id": "1", "k": "a", "v": 10}, {"id": "2", "k": "b", "v": 20}]));
    let s1 = spec("nf.classical.bcnf", "id", &["id", "k", "v"], &["k"], &["v"]);
    let s2 = spec("nf.classical.3nf", "id", &["id", "k", "v"], &["k"], &["v"]);
    let r = run_kernel_pipeline_with_dce(&[s1, s2], &data, true, None);
    assert!(r.certified);
    assert!(!r.authorized);
    assert_eq!(r.authority_effect, "None");
    assert!(!r.certified_implies_authorized);
    assert_eq!(r.elided_pass_count, 1);
    // Empty pipelines admit with Preserve.
    let empty = run_kernel_pipeline_with_dce(&[], &data, true, None);
    assert!(empty.admitted && empty.final_terminal == "Preserve" && empty.input_pass_count == 0);
}

/// Property: on chains drawn from the classical and derivation families, the
/// closure is a partial order and `subsumes_contract` agrees with it.
#[test]
fn contract_order_is_transitive_and_antisymmetric() {
    let names: Vec<String> = canonical_subsumption_arrows()
        .iter()
        .flat_map(|a| [a.stronger_id.clone(), a.weaker_id.clone()])
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();
    let le = |a: &str, b: &str| subsumes_contract(a, b, None);
    for a in &names {
        assert!(le(a, a));
        for b in &names {
            if a != b && le(a, b) {
                assert!(!le(b, a), "{a} {b}");
            }
            for c in &names {
                if le(a, b) && le(b, c) {
                    assert!(le(a, c), "{a} {b} {c}");
                }
            }
        }
    }
    // Exactly the arrows' transitive pairs: the classical chain gives 28 strict pairs.
    let classical = names.iter().filter(|n| n.starts_with("nf.classical.")).collect::<Vec<_>>();
    let strict = classical.iter().flat_map(|a| classical.iter().map(move |b| (*a, *b))).filter(|(a, b)| a != b && le(a, b)).count();
    assert_eq!(strict, 28);
}
