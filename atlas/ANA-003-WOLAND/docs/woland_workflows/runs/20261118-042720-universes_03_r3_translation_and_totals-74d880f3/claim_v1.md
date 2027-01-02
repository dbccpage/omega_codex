FAMILY: universes
# Stage 2 Problem 3 (DER-14202 / OWE-34, OWE-35): Rung R3 commuting-translation event-list non-uniqueness and leftover-record to aggregate-totals homomorphism

Freeze this text as `claim_v1` for Stage 2 Problem 3 (`DER-14202`, retiring `OWE-34` and `OWE-35` on rung `R3`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

This problem resolves two standing rung `R3` succession obligations:

### Part A: `OWE-34` (`translation_event_list_selection_terms`) on commuting step translations (`DER-127`)
For deterministic total step systems `g : S -> E -> S` and `f : sigma -> eps -> sigma`, `Sim g f` consists of `enc : S -> sigma`, `tr : S -> E -> List eps`, and `comm : forall s e, run f (tr s e) (enc s) = enc (g s e)` where `run f l s = l.foldl f s`. A `MonotoneHost f kappa` supplies `mu : sigma -> Nat`, `core : sigma -> kappa`, `mono : forall s e, mu s <= mu (f s e)`, and `keep : forall s e, mu (f s e) = mu s -> core (f s e) = core s`.

Evaluate `OWE-34` across three explicit comparison levels:
1. **Endpoint state observations for fixed `enc`:** If `m1, m2 : Sim g f` satisfy `m1.enc = m2.enc`, then for every source history `l : List E` and every state readout `nobs : sigma -> P`, `nobs (run f (m1.trHist s l) (m1.enc s)) = nobs (run f (m2.trHist s l) (m2.enc s))` holds automatically by `run_trHist`.
2. **Non-uniqueness of `tr` for fixed `enc` on trace length, intermediate core readouts, and off-image states with matching core:** Construct explicit finite/monotone-host countermodels showing:
   - two commuting translations `m1, m2 : Sim g f` into a `MonotoneHost` with `m1.enc = m2.enc` whose target event lists `m1.tr s e != m2.tr s e` have different step counts (`(m1.tr s e).length != (m2.tr s e).length`) AND visit intermediate target states with distinct `H.core` values during a single source step;
   - two commuting translations `m1, m2 : Sim g f` with `m1.enc = m2.enc` that diverge in `H.core (run f (m.tr s e) x)` when replayed from a target state `x` sharing `H.core x = H.core (m1.enc s)`;
   - two commuting translations `m1, m2 : Sim succStep occStep` (unfixed `enc`) from the same source `(Nat, succStep)` into the faithful counter host `occHost` whose encodings have distinct cores (`occHost.core (m1.enc 1) != occHost.core (m2.enc 1)`).
3. **Unique selection subclass:** Show that if the target step system `f` is run-injective from the encoded image (`forall s l1 l2, run f l1 (enc s) = run f l2 (enc s) -> l1 = l2`, satisfied by `occStep` where `l ++ l1 = l ++ l2 -> l1 = l2`), then `enc` uniquely determines `tr` (`m1.enc = m2.enc -> m1.tr = m2.tr`).

### Part B: `OWE-35` (`record_totals_map_terms`) on leftover-record states vs aggregate totals (`DER-144` -> `DER-70`)
Recall `DER-144`'s pair-level leftover-record system:
- `Rel` (`r | s`), `Atom` (`q : Rel`, `x y : Nat`), `Atom.mapT f a := ⟨a.q, f a.x, f a.y⟩`, first-hit deletion `del`, term-gluing `glue n u v w : Nat`, `pairGlue n u v p := (glue n u v p.1, glue n u v p.2)`.
- `St` (`n : Nat`, `A : List Atom`, `size := n + A.length`), `RSt` (`st : St`, `L : List (Nat x Nat)`, `potential s := s.st.size + 2 * s.L.length`, `mass s := s.st.A.length + s.L.length`, `empty16 := ⟨⟨0, []⟩, []⟩`).
- `Step16 : RSt -> RSt -> Prop` with all five constructors:
  1. `addTerm (s)` -> `⟨⟨s.st.n + 1, s.st.A⟩, s.L⟩`
  2. `addAssertion (s) (a) (hx : a.x < s.st.n) (hy : a.y < s.st.n)` -> `⟨⟨s.st.n, a :: s.st.A⟩, s.L⟩`
  3. `remove (s) (a) (h : a in s.st.A)` -> `⟨⟨s.st.n, del a s.st.A⟩, (a.x, a.y) :: s.L⟩`
  4. `admitLeftover (s) (q) (x) (y) (h : (x, y) in s.L)` -> `⟨⟨s.st.n, ⟨q, x, y⟩ :: s.st.A⟩, del (x, y) s.L⟩`
  5. `identify (s) (u) (v) (hu : u < s.st.n) (hv : v < s.st.n) (huv : u != v)` -> `⟨⟨s.st.n - 1, s.st.A.map (Atom.mapT (glue s.st.n u v))⟩, s.L.map (pairGlue s.st.n u v)⟩`
- Recall `DER-70`'s aggregate system `Totals` (`n r s l : Nat`, `potential t := t.n + t.r + t.s + 2 * t.l`, `mass t := t.r + t.s + t.l`, `empty := ⟨0, 0, 0, 0⟩`) and eight-constructor `Step : Totals -> Totals -> Prop` (`term`, `addR`, `addS`, `removeR`, `removeS`, `admitR`, `admitS`, `identify : Step ⟨n + 1, r, s, l⟩ ⟨n, r, s, l⟩`) plus `Run`.

Determine in Lean 4.33.0 core whether `totals (x : RSt) : Totals` (counting `x.st.n`, `r`-atoms in `x.st.A`, `s`-atoms in `x.st.A`, and `x.L.length`) maps EVERY `Step16 x y` (including `identify`) to `Step (totals x) (totals y)` with `potential (totals x) = x.potential` and `mass (totals x) = x.mass` (hence lifting every `Reach16 x y k` to `Run (totals x) (totals y) k`), OR fails on some `Step16` constructor (and also note whether aggregate `Step` is strictly coarser than `Step16` on non-well-formed/unreachable preimages or pair-multiplicity fibres).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats):
1. Replay the `OWE-34` monotone-host branching fixture and `occStep` run-injective uniqueness check on bounded histories of length `<= 4`.
2. Enumerate bounded `RSt` states (`n in 0..=3`, atom lists of length `<= 3` over `{r, s} x {0..2}^2`, leftover lists of length `<= 2`), execute all enabled `Step16` transitions (all 5 constructors including `identify`), and verify `totals` step homomorphism, `potential` equality, and `mass` equality across 100% of generated transitions alongside negative controls (mutated aggregate steps rejected).

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit retirement verdicts for `OWE-34` and `OWE-35`; a `statement500` summary; and one required JSON record block.
