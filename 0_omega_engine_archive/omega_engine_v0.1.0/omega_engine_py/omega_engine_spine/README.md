# omega_engine_spine (Python prototype)

**AuthorityEffect: None** by default.

Doctrine: `omega_engine/research/published/001_coda/007_coda_gtla/docs/gtla_representation_level_enforcement.md`

## Why this package

Operator thinking shape:

1. **Math interfaces:** `IPrimitiveDifference`, `IChain`, `ICochain`, `IDZero`, `IDOne`, `IResidual`, `IObstruction`, `IRepresentation`
2. **Prime Algo 000–002** sit on packets of those interfaces + `TransitionRecord`
3. **Host roles:** `IPipeline`, `IEngine`, `IEvaluator`, `ITrace`, `IReplayer`, `INarrative`, `IProposal`, `IRuntime`

Python = OOP ABCs (how we think today).  
Rust later = **traits** with the same jobs (no inheritance tree required).

## Layout

| File | Job |
|---|---|
| `data/representation_level_registry.yaml` | Level × kind × forbidden coercions (A1) |
| `kinds.py` | AuthorityKind, Grade, TransitionEffect |
| `levels.py` | Load registry |
| `transition.py` | `TransitionRecord.none(...)`, `compose_none` |
| `interfaces.py` | I* ABCs |
| `pipeline.py` | Minimal `OmegaEnginePipeline` |

Canonical YAML also at:  
`007_coda_gtla/docs/representation_level_registry.yaml`

## Tests

```powershell
cd omega_engine_py
python -m pytest omega_engine_spine/tests -q -p no:debugging
```

## P1 — Prompt path (live)

```text
raw text → Ingest → Diagnose → Repair → PromptRepresentation + TransitionRecords
```

```python
from omega_engine_spine.prompt_pipeline import run_prompt_p1
out, recs = run_prompt_p1("1. My claim.\n2. Another.")
assert all(r.effect.value == "None" for r in recs)
```

Diagnosis tags are **residual diagnostics**, not AuthStanding / Promoted.

## Architecture discipline (operator note)

If Omega Engine had arrived years earlier, a natural muscle memory would be Clean Architecture + DDD + evented CODA layers + MVC APIs. That may still be *a* future architecture under test.

**We are not redesigning the estate that way now.** Work stays in `omega_engine_spine` until we can sit quietly and compare architectures (including the existing pipeline/engine/evaluator shape). Rust migration maps **jobs → traits**, not class trees.

## Rust migration sketch (later)

| Python | Rust |
|---|---|
| `class ICochain(ABC)` | `trait Cochain { ... }` |
| `TransitionRecord` dataclass | `struct TransitionRecord` |
| `OmegaEnginePipeline` | `struct Pipeline` + `impl Pipeline` |
| virtual subclass register | trait objects `Box<dyn Operator>` |

Do **not** force OOP inheritance in Rust. Map **jobs**, not class hierarchies.

## Honest QM challenge (later hour — do not cheat)

When the Python path is stable, pick **one** sealed finite target and run Omega tools **without** importing the answer or toggling illegal completeness switches. Candidate menu (pick with fences explicit):

| Candidate | Why hard / honest | Estate anchor | Cheat mode (forbid) |
|---|---|---|---|
| **A. Tsirelson CHSH bound** | Classic sharp quantum vs classical | W7.2 packet / solvers | Paste 2√2 as constant without derivation |
| **B. Product defect short-time** | PO-000 \(D_e \ge \nu t - 24g^2 t^2\) | PO-000 / ProjectionTransfer | Skip double-commutator and claim theorem |
| **C. FIN-QM shadow T1/T2** | Pathway checklist honesty | #1755 / fin_qm_shadow | Flip stage booleans by hand |
| **D. MUB(6) obstruction face** | Live hard problem culture | MUB crates | Import external full MUB table as “proof” |
| **E. Import-necessity counterexample (T3)** | Meta-honesty: ledger-blind evaluator | #1755 T3 | Claim B8 is already load-bearing |

**Recommended first run:** **A** or **B** — externally checkable numbers; clear non-cheat rules.  
**Best “OE character” run:** **C+E** — proves the engine can refuse overclaim, not only compute a constant.

The rub is real: the question must be **finite, checkable, and residual-honest**, or the engine will only learn to smuggle.
