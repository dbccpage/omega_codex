/-!
# Aleph.Discovery.ProjectionObstruction.AbsorbResidue

AuthorityEffect: None.

Task C residue formalization for the PO absorb campaign
(`atlas/papers/003_projection_obstruction`, pin `abc966fa`).
No GitHub fetching (429 fence), no push.  Core-only Lean
(no imports), exact `Int` arithmetic, no `sorry`/`admit`/
`axiom`/`native_decide`/`Float`.

Owner recovery before writing (local evidence:
`~/workspace/po_absorb/owners_local.md`, 352 public + 7 private
theorems in the 8 Discovery modules, name- and statement-checked):
none of the statements below is owned there.  In particular
`MCompatibleGauge.prop71_two_edge` / `thm32_two_edge` are two-edge
forms (the list forms here are general), `CoveringDescent` owns
triple curvature but no four-term comparison identity,
`GaugeCountermodels.stochastic_l1_contraction_scaled` owns
contraction but not kernel composition, `SixPredicates` owns the
composition-defect models but not the all-inner converse
(110 C09), and `CertifiedHolonomy.c6_edge_bound_halved` is not
re-proved here.  The five fidelity-unmapped rows are disposed of
in `CROSSWALK_003_ABSORB.md`: B110-03 is already owned by
`SixPredicates.model_composition_defect`; Thm 5.10.A gets the
finite-sum shadow in §5; B100-01/B100-01b (external runner) and
B070-08 (statement not recoverable locally) are fenced, not
formalized from titles.

Every claim below is a finite fragment.  Analytic structure
(real seminorms, Banach presheaves, partial traces, tensor
products, CPTP maps, square roots as reals) is a priced Term,
not imported and not established here.
-/

namespace Aleph.Discovery.ProjectionObstruction.AbsorbResidue

/-! ## 1. Weighted diagnostic totals (020 C14, C15, C10, C16)

Finite carrier: `n` edges indexed by `Nat`, integer weights and
integer per-edge diagnostics.  Holds on: exact `Int` sums.
Does not establish: the real-seminorm classification (020 C1/C8,
owned in fragment by `GaugeCountermodels.thm1_k2`), graph-orbit
structure, or that any physical diagnostic has this form. -/

/-- Weighted total over the first `n` edges. -/
def wsumTo (w d : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wsumTo w d n + w n * d n

/-- Unweighted diagnostic total over the first `n` edges. -/
def diagSum (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => diagSum d n + d n

/-- Empty boundary: no edges, total zero for every profile. -/
theorem wsumTo_zero (w d : Nat → Int) : wsumTo w d 0 = 0 := rfl

/-- Singleton boundary. -/
theorem wsumTo_one (w d : Nat → Int) : wsumTo w d 1 = w 0 * d 0 := by
  show 0 + w 0 * d 0 = w 0 * d 0; omega

/-- 020 C14, finite form: at a fixed weight profile, per-edge
diagnostic equality on the carrier forces weighted-total
equality.  (Factorization through diagnostic equality.) -/
theorem wsumTo_congr_diag (w a b : Nat → Int) :
    ∀ n, (∀ i, i < n → a i = b i) → wsumTo w a n = wsumTo w b n
  | 0, _ => rfl
  | n + 1, h => by
      unfold wsumTo
      rw [wsumTo_congr_diag w a b n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

/-- 020 C10 / Prop 7.1 uniformity collapse, general finite form:
a constant weight profile collapses the weighted total to the
constant times the unweighted total, for every carrier size.
(Generalizes the owned two-edge `prop71_two_edge`.) -/
theorem wsumTo_uniform_collapse (w d : Nat → Int) (c : Int) :
    ∀ n, (∀ i, i < n → w i = c) → wsumTo w d n = c * diagSum d n
  | 0, _ => by show (0 : Int) = c * 0; omega
  | n + 1, h => by
      show wsumTo w d n + w n * d n = c * (diagSum d n + d n)
      rw [wsumTo_uniform_collapse w d c n
        (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n), Int.mul_add]

/-- Converse of C14 is false (counterexample search, degenerate
uniform profile): equal weighted totals do not determine the
diagnostics.  Weights `(1,1)`, diagnostics `(1,0)` vs `(0,1)`. -/
theorem wsumTo_total_not_determine_diag :
    ∃ w a b : Nat → Int,
      wsumTo w a 2 = wsumTo w b 2 ∧ a 0 ≠ b 0 :=
  ⟨fun _ => 1, fun i => if i = 0 then 1 else 0,
    fun i => if i = 0 then 0 else 1, by decide, by decide⟩

/-- 020 C16 fragment: a zero weight profile makes the total
blind to every diagnostic distinction; the total alone does not
determine the diagnostic geometry. -/
theorem wsumTo_zero_profile_blind (a b : Nat → Int) (n : Nat) :
    wsumTo (fun _ => 0) a n = wsumTo (fun _ => 0) b n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold wsumTo; omega

/-- 020 C15 values realized (reconstruction fixture, not a
transcription: the ledger records only the values 13 and 17):
weights `(1,3)`, diagnostics `(4,3)` vs `(2,5)` have equal
unweighted totals `7` and weighted totals `13` vs `17`.
Positive detection: the weighted total separates what the
unweighted total does not. -/
theorem weighted_fixture_13_17 :
    diagSum (fun i => if i = 0 then 4 else 3) 2
        = diagSum (fun i => if i = 0 then 2 else 5) 2
      ∧ wsumTo (fun i => if i = 0 then 1 else 3)
          (fun i => if i = 0 then 4 else 3) 2 = 13
      ∧ wsumTo (fun i => if i = 0 then 1 else 3)
          (fun i => if i = 0 then 2 else 5) 2 = 17 := by
  decide

/-! ## 2. Four-term curvature comparison (060 Thm 4.2 / PO001-C17)

Scalar `Int` form with the owned curvature convention
`K_{c,b,a} = r_{b,a} * r_{c,b} - r_{c,a}`
(`CoveringDescent.curvature`, restated inline to stay core-only
and import-free; no new curvature owner is created).
Does not establish: operator-valued restrictions, compositor
2-cells, or the locally-thin 2-category of §4.2a. -/

/-- Scalar curvature on a triple, owned convention. -/
def curv (rba rcb rca : Int) : Int := rba * rcb - rca

/-- 060 Thm 4.2, scalar form:
`r_{b,a} K_{d,c,b} + K_{d,b,a} = K_{d,c,a} + K_{c,b,a} r_{d,c}`
for all integer restriction scalars (associativity only). -/
theorem four_term_curvature_identity
    (rba rcb rdc rca rdb rda : Int) :
    rba * curv rcb rdc rdb + curv rba rdb rda
      = curv rca rdc rda + curv rba rcb rca * rdc := by
  unfold curv; grind

/-- Sign-mutant control (positive detection): the identity with
the last term subtracted is false in general, so the sign in
Thm 4.2 is load-bearing.  Witness `r_{b,a}=2`, all other
restrictions `1` except `r_{d,a} = 0`: LHS `2`, mutant RHS `0`. -/
theorem four_term_sign_mutant_fails :
    ∃ rba rcb rdc rca rdb rda : Int,
      rba * curv rcb rdc rdb + curv rba rdb rda
        ≠ curv rca rdc rda - curv rba rcb rca * rdc :=
  ⟨2, 1, 1, 1, 1, 0, by decide⟩

/-- Flat boundary: if every triple is flat, both sides vanish;
flatness is sufficient, not necessary (identity is unconditional). -/
theorem four_term_flat_boundary
    (rba rcb rdc rca rdb rda : Int)
    (h1 : curv rcb rdc rdb = 0) (h2 : curv rba rdb rda = 0)
    (h3 : curv rca rdc rda = 0) (h4 : curv rba rcb rca = 0) :
    rba * curv rcb rdc rdb + curv rba rdb rda = 0
      ∧ curv rca rdc rda + curv rba rcb rca * rdc = 0 := by
  rw [h1, h2, h3, h4]; constructor <;> omega

/-! ## 3. Rational enclosure certificate (060 Ex 4.10 / PO001-C25)

Scaled-integer certificate for `828/1000 < 2(√2 - 1) < 829/1000`,
i.e. `1414/1000 < √2 < 14145/10000`.  Only the exact integer
squaring facts are kernel-checked; the real square root and the
order equivalence over `ℝ` are priced Terms. -/

/-- Lower squaring fact: `(1414/1000)^2 < 2`. -/
theorem sqrt2_enclosure_lower_scaled :
    1414 * 1414 < 2 * (1000 * 1000) := by decide

/-- Upper squaring fact: `2 < (14145/10000)^2`. -/
theorem sqrt2_enclosure_upper_scaled :
    2 * (10000 * 10000) < 14145 * 14145 := by decide

/-- Enclosure width at the stated scale is exactly `1/1000`
(numerator arithmetic), and the mutant lower bound `1415/1000`
already squares above `2`, so the lower endpoint cannot be
raised to `1415/1000` (positive detection / sharpness at scale). -/
theorem sqrt2_enclosure_width_and_sharpness :
    829 - 828 = 1 ∧ ¬ (1415 * 1415 < 2 * (1000 * 1000)) := by
  decide

/-! ## 4. Stochastic kernels compose (050 QM-082-C1)

Scaled-integer `2×2` column-stochastic kernels: entries `≥ 0`,
column sums `= m` (resp. `n`).  Composition has column sums
`m * n` and nonnegative entries; the identity kernel is a left
unit.  Does not establish: general finite dimension, the CPTP
population-shadow derivation (QM-082-C2, supplied), or coherence
transport.  Contraction is owned by
`GaugeCountermodels.stochastic_l1_contraction_scaled`. -/

/-- Composition of scaled column-stochastic kernels: column sums
multiply.  Kernel `K` entries `a b / c d`, column sums `m`;
kernel `L` entries `e f / g h`, column sums `n`; composite
`L ∘ K` has both column sums `m * n`. -/
theorem stochastic_comp_column_sums
    (a b c d e f g h m n : Int)
    (hk1 : a + c = m) (hk2 : b + d = m)
    (hl1 : e + g = n) (hl2 : f + h = n) :
    (e * a + f * c) + (g * a + h * c) = m * n
      ∧ (e * b + f * d) + (g * b + h * d) = m * n := by
  constructor <;> grind

/-- Nonnegativity is preserved entrywise under composition. -/
theorem stochastic_comp_nonneg
    (a b c d e f g h : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    0 ≤ e * a + f * c ∧ 0 ≤ e * b + f * d
      ∧ 0 ≤ g * a + h * c ∧ 0 ≤ g * b + h * d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact Int.add_nonneg (Int.mul_nonneg (by assumption) (by assumption))
      (Int.mul_nonneg (by assumption) (by assumption))

/-- Identity kernel (scale `1`) is a left unit for composition,
entrywise. -/
theorem stochastic_identity_comp (a b c d : Int) :
    1 * a + 0 * c = a ∧ 1 * b + 0 * d = b
      ∧ 0 * a + 1 * c = c ∧ 0 * b + 1 * d = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Degenerate boundary: the zero kernel (scale `0`) composed
with anything has column sums `0`; it is stochastic only at
scale `0`, which is why the scale must be carried explicitly. -/
theorem stochastic_zero_scale_boundary
    (a _b c _d m : Int) :
    (0 * a + 0 * c) + (0 * a + 0 * c) = m * 0 := by omega

/-! ## 5. Finite-sum shadow of Thm 5.10.A (010, fidelity-unmapped)

TDVP residual decomposition and the Duhamel expectation bound,
finite-sum shadow only: a total that is a sum of edge terms is
bounded by the sum of absolute edge terms, zero (1-local) terms
drop, and an initial term adds.  Partial traces, tensor
products, integrals and norms are priced Terms; this does not
establish the TDVP decomposition itself. -/

/-- Integer absolute value (local; no new gauge owner). -/
def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem le_absInt (x : Int) : x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem neg_le_absInt (x : Int) : -x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_add_le (x y : Int) :
    absInt (x + y) ≤ absInt x + absInt y := by
  have h1 := le_absInt x
  have h2 := le_absInt y
  have h3 := neg_le_absInt x
  have h4 := neg_le_absInt y
  unfold absInt at *
  split at * <;> omega

/-- Sum of a finite list of integer terms. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of absolute values of a finite list. -/
def absSum : List Int → Int
  | [] => 0
  | x :: xs => absInt x + absSum xs

/-- Finite-sum triangle bound: `|Σ_e n_e| ≤ Σ_e |n_e|`,
every finite carrier (empty carrier included). -/
theorem abs_listSum_le_absSum : ∀ l : List Int,
    absInt (listSum l) ≤ absSum l
  | [] => by unfold listSum absSum absInt; omega
  | x :: xs => by
      unfold listSum absSum
      exact Int.le_trans (absInt_add_le x (listSum xs))
        (by have := abs_listSum_le_absSum xs; omega)

/-- Zero terms drop: prepending a vanishing (1-local) term does
not change the total or its absolute budget. -/
theorem listSum_zero_cons (l : List Int) :
    listSum (0 :: l) = listSum l ∧ absSum (0 :: l) = absSum l := by
  show 0 + listSum l = listSum l ∧ absInt 0 + absSum l = absSum l
  unfold absInt; constructor <;> omega

/-- Duhamel-shaped finite bound: an error equal to an initial
term plus a finite sum of edge contributions is bounded by the
initial absolute term plus the absolute edge budget. -/
theorem duhamel_finite_bound (e0 : Int) (l : List Int) :
    absInt (e0 + listSum l) ≤ absInt e0 + absSum l :=
  Int.le_trans (absInt_add_le e0 (listSum l))
    (by have := abs_listSum_le_absSum l; omega)

/-- Positive detection: the bound is attained, not vacuous —
two unit edge terms give total `2` and budget `2`, while
cancelling terms give total `0` with budget `2` (the budget
does not determine the total). -/
theorem absSum_positive_detection :
    listSum [1, 1] = 2 ∧ absSum [1, 1] = 2
      ∧ listSum [1, -1] = 0 ∧ absSum [1, -1] = 2 := by
  decide

/-! ## 6. Selected composition: all-inner converse (110 C09, C10)

Carrier: report `p : X → M`, section `i : M → X` (no section law
assumed beyond what is stated), transformation `T : X → X`,
selected map `S_T = p ∘ T ∘ i`.  C08 (fiber law ⇒ selected
composition) is owned (`TransformationDescent.projected_comp`,
ledger-claimed; `SixPredicates.not_compositionDefect_of_descent`).
C09, the converse under quantification over *every* inner map,
was not owned; it is proved here.  C10: one inner map (even
`T` itself) does not suffice — concrete countermodel.
Empty/singleton boundary: on a subsingleton `M` the fiber law
is automatic, so the all-inner hypothesis is only load-bearing
when `M` has two marks; the proof below needs no inhabitedness
of `M` (constant inner maps supply the witness). -/

/-- Selected map of `T` at section `i`. -/
def sel {X M : Type} (p : X → M) (i : M → X) (T : X → X) : M → M :=
  fun a => p (T (i a))

/-- 110 C09: if selected composition holds for every inner map
`U` (`S_{T∘U} = S_T ∘ S_U` pointwise), then `T` satisfies the
fiber law `p x = p y → p (T x) = p (T y)`.
Proof: constant inner maps `U = fun _ => x` give
`p (T x) = p (T (i (p x)))` for every `x`. -/
theorem fiber_law_of_selected_comp_all_inner
    {X M : Type} (p : X → M) (i : M → X) (T : X → X)
    (h : ∀ U : X → X, ∀ a : M,
      sel p i (T ∘ U) a = sel p i T (sel p i U a)) :
    ∀ x y : X, p x = p y → p (T x) = p (T y) := by
  have key : ∀ x : X, p (T x) = p (T (i (p x))) := by
    intro x
    have hx := h (fun _ => x) (p x)
    unfold sel at hx
    simpa using hx
  intro x y hxy
  rw [key x, key y, hxy]

/-- The constant-inner-map step isolated: all-inner selected
composition forces `p ∘ T` to factor through `p` at the section,
for every `x`, with no surjectivity or section law assumed. -/
theorem selected_comp_all_inner_factors
    {X M : Type} (p : X → M) (i : M → X) (T : X → X)
    (h : ∀ U : X → X, ∀ a : M,
      sel p i (T ∘ U) a = sel p i T (sel p i U a)) :
    ∀ x : X, p (T x) = sel p i T (p x) := by
  intro x
  have hx := h (fun _ => x) (p x)
  unfold sel at hx ⊢
  simpa using hx

/-- 110 C10, concrete countermodel: one inner map does not
suffice.  `X = Bool × Bool`, `p = Prod.fst`, `i a = (a, false)`,
`T (a, b) = (b, b)`.  `T` fails the fiber law
(`(false,false)` vs `(false,true)`), yet selected composition
for the single inner map `U = T` holds at every mark:
`S_{T∘T} = S_T ∘ S_T = const false`. -/
theorem selected_comp_single_inner_not_enough :
    let p : Bool × Bool → Bool := Prod.fst
    let i : Bool → Bool × Bool := fun a => (a, false)
    let T : Bool × Bool → Bool × Bool := fun x => (x.2, x.2)
    (∃ x y, p x = p y ∧ p (T x) ≠ p (T y))
      ∧ ∀ a, sel p i (T ∘ T) a = sel p i T (sel p i T a) := by
  refine ⟨⟨(false, false), (false, true), rfl, by decide⟩, ?_⟩
  intro a
  cases a <;> rfl

/-- Boundary: if the mark type is a subsingleton, the fiber law
holds for every `T` with no composition hypothesis — the
all-inner quantifier is not load-bearing there. -/
theorem fiber_law_of_subsingleton_marks
    {X M : Type} [Subsingleton M] (p : X → M) (T : X → X) :
    ∀ x y : X, p x = p y → p (T x) = p (T y) := by
  intro x y _
  exact Subsingleton.elim _ _

end Aleph.Discovery.ProjectionObstruction.AbsorbResidue

-- Axiom audit: every theorem above, exactly once.
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_zero
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_one
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_congr_diag
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_uniform_collapse
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_total_not_determine_diag
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.wsumTo_zero_profile_blind
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.weighted_fixture_13_17
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.four_term_curvature_identity
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.four_term_sign_mutant_fails
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.four_term_flat_boundary
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.sqrt2_enclosure_lower_scaled
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.sqrt2_enclosure_upper_scaled
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.sqrt2_enclosure_width_and_sharpness
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.stochastic_comp_column_sums
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.stochastic_comp_nonneg
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.stochastic_identity_comp
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.stochastic_zero_scale_boundary
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.absInt_nonneg
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.le_absInt
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.neg_le_absInt
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.absInt_add_le
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.abs_listSum_le_absSum
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.listSum_zero_cons
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.duhamel_finite_bound
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.absSum_positive_detection
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.fiber_law_of_selected_comp_all_inner
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.selected_comp_all_inner_factors
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.selected_comp_single_inner_not_enough
#print axioms Aleph.Discovery.ProjectionObstruction.AbsorbResidue.fiber_law_of_subsingleton_marks
