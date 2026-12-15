# Profunctor (IAnomalon) Critique & Roadmap

**Source:** External code-review of the IAnomalon/Morph design (professor-style critique).  
**Audience:** Implementers of the Meta-10 scaffold and Diamond Press crystallizer.  
**Related:** `meta_lambda_design_document_002.md`, `meta_lambda_design_document_003.md`, Sprint 136 plan.

---

## TL;DR

The reviewer agrees the **IAnomalon** design already hits the high-level goals (categorical composition, effect-tag routing, symbolic-first evaluation, rewrite-based compression/verification, staging, dual-mode execution, self-registration). The critique is a **code-review + roadmap** that:

1. Polishes the type-level API (ParamSpec, Protocol, effect lattice, `compose`/`contramap` signatures).
2. Hardens the symbolic core (α-renaming, capture-avoiding substitution, richer term language, optional matchpy).
3. Extends the rewrite/e-graph engine (termination, cost-based extraction, egglog/py-egg).
4. Makes the staging layer more ergonomic (AST pretty-printing, multi-backend codegen, caching).
5. Adds a more expressive dual/gradient layer (forward vs reverse, explanation traces).
6. Formalises the meta-object protocol (registry, rule discovery, curriculum memory).
7–10. Practical tips (effect ordering, testing, performance, future-proofing).

Sections are modular; adopt incrementally.

---

## 1. Tightening the IAnomalon Protocol

### 1.1 Effect as Enum (ordering + extensibility)

**Current (design 003):** `EffectTag = Literal["pure", "verify", "synthesize", ...]` — no ordering.

**Recommendation:** Use an `Enum` with `__lt__` so `max(e1, e2)` is the join of two effects. Enables routing and governance without string hacks.

```python
class EffectTag(Enum):
    PURE = auto()
    LEARN = auto()
    REWRITE = auto()
    VERIFY = auto()
    SYNTHESIZE = auto()
    INTEGRATE = auto()
    EXPLAIN = auto()
    PEDAGOGY = auto()

    def __lt__(self, other: "EffectTag") -> bool:
        order = [EffectTag.PURE, EffectTag.LEARN, ...]
        return order.index(self) < order.index(other)
```

**Where:** `backend/engines/anom_kernel_scaffold.py` (or equivalent) when implementing effect tags.

### 1.2 ParamSpec-driven contramap / dimap

**Current (design 002):** `contramap(g: Callable[..., tuple])` loses the relationship between the original morphism’s input `P` and the pre-processor’s params.

**Recommendation:** Use `typing_extensions` (or 3.12 typing) with `ParamSpec` and `Concatenate` so `contramap(pre)` adds parameters `Q` before `P` and returns `IAnomalon[Q, R]`. Same for `dimap(pre, post)` and `compose(g)` returning `IAnomalon[P, S]` when `g: IAnomalon[[R], S]`.

**Where:** Protocol and `Morph` in the scaffold; align with design 003’s `stage()` / `harden()`.

### 1.3 Immutable Morph

Keep `Morph` `frozen=True` so instances are shareable and cacheable in the rule registry.

---

## 2. Strengthening the Deep-Embedding (λ-terms)

**Current:** Design 002/003 define `Var`, `Lam`, `App`, `Let`, `Prim` and an `eval_term`-style evaluator.

**Gaps:**

- **Capture-avoiding substitution:** Substitute with α-renaming when the argument’s free variables clash with binders; use a fresh-name generator (e.g. `__gen_`-prefixed) so user symbols never clash.
- **Richer term language:** Explicit nodes for `Const`, `Add`, `Mul`, `If`, `Tuple`, `List`, and effectful primitives (`Log`, `Sample`) make rewrites and pattern-matching cleaner than encoding everything as `App(Prim("+"), ...)`.
- **Optional matchpy:** For associative/commutative matching, consider converting `Term` ↔ matchpy and using `replace_all`.

**Where:** Symbolic core in the scaffold (same file or `backend/engines/anom_kernel/terms.py`). Design 003’s “Term system” section is the place to add substitution and `free_vars`.

---

## 3. Rewrite / Equality-Saturation Engine

**Current:** Design 002 mentions “normalize until fixpoint” and suggests a tiny e-graph (union-find, rewrite set).

**Recommendations:**

- **Cost model:** Define `term_cost(t)` (e.g. size, depth) and drive normalization by “best cost so far,” not only fixpoint.
- **Termination:** Guard rules so they don’t increase size (e.g. η after β); use a size-decrease predicate or fuel per rule.
- **E-graph:** Use `egglog` / `py-egg` for equality saturation; add glue: `Term` → egglog expressions → run rewrites → extract cheapest term.
- **Confluence:** Either fix rule order (e.g. beta before eta) or rely on cost-based extraction for a canonical representative.

**Where:** Rewrite engine used by Crystallizer and Diamond Press compression; design 002 §4 “Introduce a tiny e-graph.”

---

## 4. Staging / Code-Generation

**Current:** Design 003 has `stage(backend="python")` returning a callable.

**Recommendations:**

- **Pretty-print AST:** Use `astunparse` (or equivalent) in debug to print generated source and catch missing cases (e.g. `Add` not handled in `to_ast`).
- **Multi-backend:** Same term language, different codegen: NumPy, PyTorch, SymPy, LLVM, WebAssembly via thin `to_backend_ast(t, backend)` dispatcher.
- **Caching:** `@lru_cache` on `compile_term` / `to_ast` keyed by term (and backend) to avoid recompilation.

**Where:** `stage()` implementation and any `to_ast` used by Diamond Press commit protocol.

---

## 5. Dual / Gradient / Explanation Layer

**Current:** Design 002 mentions “dual semantics” (value + explanation/gradient).

**Recommendations:**

- **Forward-mode (dual numbers):** Lift `IAnomalon[[float], float]` to `IAnomalon[[Dual], Dual]`; provide dual-aware primitives (`dual_math`) so generated code uses them.
- **Reverse-mode:** Tape-based backprop; expose `grad(morph)` returning a morph that produces `(value, grad)`.
- **Explanation effect:** Instrument execution to collect provenance steps; combine with dual via `dimap` (e.g. post merges value + explanation).

**Where:** Optional layer on top of Morph; Pedagogy / EXPLAIN effect in design 003.

---

## 6. Meta-Object Protocol (Registry + Curriculum)

**Recommendations:**

- **Central registry:** `Registry.morphs`, `Registry.rewrites`, `Registry.lessons` with `register(name, morph)`, `add_rule(rule)`, `add_lesson(lesson)`.
- **Metaclass:** `AnomalonMeta` so class attributes that are `IAnomalon` instances auto-register (e.g. `StdLib.add`, `StdLib.mul`).
- **Curriculum / learning loop:** Lesson = (task_term, verifier). Loop: synthesize candidates → normalize → stage → run verifier; on success, derive new rewrite (e.g. by diff) and add to registry; persist lessons (e.g. SQLite).

**Where:** Align with design 003’s in-memory registry and Diamond Press “crystallize then register”; curriculum ties to Pedagogy effect and Crystallizer.

---

## 7. Practical Tips & Gotchas

| Area | Pitfall | Fix |
|------|---------|-----|
| Effect ordering | Lexical `max(e1, e2)` is brittle | Use `EffectTag` Enum with `__lt__` and `join = max(e1, e2)` |
| Rule termination | η after β can expand size → infinite loop | Size-decrease guard or fuel per rule |
| α-renaming | Fresh names might clash with user symbols | Global counter with `__gen_` prefix |
| Compilation speed | Recompiling same term repeatedly | `lru_cache` on compile and on AST conversion |
| Dual numbers | `math.sin` etc. don’t understand Dual | Provide `dual_math` and use it in generated code |
| E-graph memory | Naive e-graph can explode | Union-find path compression; limit enodes per e-class; prune by cost |
| Testing | Rewrites can change semantics silently | Property tests: `eval_term(normalize(t)) == eval_term(t)` (e.g. Hypothesis) |
| Versioning | `anomalon_version` string can drift | Use `Version(major, minor, patch)` with `__lt__` for compatibility |

---

## 8. Minimal Hello-World Walk-through (from critique)

The reviewer’s “hello-world” flow:

1. Define primitives (e.g. `StdLib` with `AnomalonMeta`): `add`, `mul` as `Morph` with `EffectTag.PURE`.
2. Build a term (e.g. `App(App(Registry.morphs["StdLib.add"], x), y)`).
3. Normalise with beta-eta + algebraic rules (e.g. add_comm).
4. Stage to Python: `py_f = compile_term(norm)`.
5. Optional: `dual_f = lift_dual(StdLib.add)`.
6. Verify: `eval_term(term) == eval_term(norm)` and `py_f(3, 4) == 7`.

Use this as an acceptance test once the scaffold is in place.

---

## 9. Where to Go Next (concrete steps)

| Goal | Next step |
|------|-----------|
| Full e-graph | `pip install egglog`; implement `term → egglog.Expr`; use rewrite + extract APIs |
| Learning rewrites | Implement `diff(term1, term2) → Rewrite` and register |
| Curriculum | Persist `Registry.lessons` in SQLite; load at startup |
| Multi-backend | `to_numpy_ast` (etc.) and compile with backend param |
| Reverse-mode | Add `Tape`; instrument primitives; `grad(morph)` → morph with (value, grad) |
| Proof-assistant | Export terms to Lean/Coq (e.g. SMT-LIB or AST) |
| User DSL | Parser (e.g. Lark) for strings like `"λx. x + 1"` → `Term` |

---

## 10. TL;DR Checklist (from critique)

- [ ] Replace `Literal` effect tags with `Enum` + ordering.
- [ ] Refine `contramap` / `dimap` with ParamSpec/Concatenate.
- [ ] Implement capture-avoiding substitution and α-renaming.
- [ ] Add explicit primitive nodes (Add, Mul, …) for clean rewrites.
- [ ] Introduce a cost function and make normalize cost-driven.
- [ ] Plug e-graph (e.g. egglog) for equality saturation.
- [ ] Extend compile_term for multi-backend and caching.
- [ ] Provide dual-aware primitive library (dual_math).
- [ ] Build central Registry + AnomalonMeta for auto-registration.
- [ ] Simple learning loop that extracts new rewrite rules from successful lessons.

---

## Mapping to This Repo

| Critique section | Our location |
|------------------|-------------|
| IAnomalon Protocol | `.anomalon/sprints/136/0_planning/meta_lambda_design_document_002.md`, `003.md`; Sprint 136 plan (STORY-136-001) |
| Morph / effect tags | Design 002 §3.4; design 003 scaffold; backlog “Paste the IAnomalon protocol” |
| Term system | Design 002 §3.1, design 003 “Term system” |
| stage() / harden() | Design 003; Diamond Press commit protocol |
| Crystallizer / e-graph | Design 002 §4; `backend/functions/migration/crystallizer_latcher.py`; hallucination registry |
| Diamond Press | `backend/engines/diamond_press.py`; Meta-9 wiring in design 004/005 |

**Implementation status:** As of this doc, there is no `backend/engines/anom_kernel_scaffold.py`; the protocol and Morph exist only in design docs and sprint 136 plan. When implementing the scaffold, use this roadmap and the checklist above to adopt the critique incrementally.

---

*Document created to capture external profunctor critique and align it with the Anomalon Meta-10 / Diamond Press design.*
