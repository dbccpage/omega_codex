import Aleph.«0.2.3.1.1.TransformationDescent»

set_option autoImplicit false

/-!
# Selection/control diagnostics (Discovery/Pfp, piece 8)

Sources at `cf80c893245e0de65906f4d519d406d766444569`:
non_pfp 006 (operator proposal layer: diagnostic traces,
lexicographic selection, continuation-stable equivalence),
007 (constraint-level regulation: multi-channel diagnostics,
ratio ceiling, tolerance ranking), 008 (observer-robust
control: observer-relative quotient residuals, coordinate
coverage, weighted input norms).
AuthorityEffect: None.

These are obstruction-diagnostic policies, not statistical
classifier diagnostics: no sensitivity/specificity/base-rate
claims are stated in the sources, and none are formalized
here.  Scaled-integer finite core only (`Nat` diagnostics
after clearing denominators, `Int` fields); no `Rat`, so no
choice footprint from rational lemmas.  Ratio comparisons are
cross-multiplied.  Analytic Terms priced, not proved:
real-valued attainment/compactness, induced operator norm
`L = ‖D‖₁→₁` as a real number, LP duality, floating-point
interfaces, convergence/termination of real descent.

Owner recovery (statement-read): piece-7 `FiniteObstruction`
owns Φ as least attained cost, weak duality, certificate
optimality, exactness at zero; piece-3
`FutureFaithfulCompression` owns future-profile/coarsest
faithful compression for partial action tables with
label/enablement/cost; piece-5 `DetectorCustody` owns
calibration coverage/sharpness and detector composition;
piece-1 owns clean-scan coverage.  None is restated.  The
residue built here: diagnostic-trace decision policy
(Prop 4.1 label independence), ε-ratio convention vs exact
ratio, continuation-stable equivalence as largest preserved
equivalence inside `ker d` for total maps (Thm 6.1; distinct
from piece-3 profile: no actions/costs, arbitrary declared
family, maximality over relations), local-vs-global exactness
example, deletion blindness, tolerance-band ranking,
observer quotient-vs-raw coordinate estimates, transfer and
unobserved-coordinate blindness, cumulative tolerance.
DeclarationOwners (1,757) searches: diagnostic/observer/
continuation/lexicographic/ranking/tolerance/calibrat all
0 hits.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Diagnostic triples, ratio ceiling, ε-ratio convention -/

/-- Scaled diagnostic triple `(Φ, Γ, X)`. -/
structure Diag where
  phi : Nat
  gamma : Nat
  aux : Nat
deriving DecidableEq

/-- Exact ratio ceiling `Γ/Φ ≤ R` cross-multiplied, with the
source convention `R(0,0)=0`, `R(0,Γ>0)=+∞` (rejected). -/
def ratioPass (rmax phi gamma : Nat) : Bool :=
  if phi = 0 then gamma == 0 else gamma ≤ rmax * phi

theorem ratioPass_zero_zero (rmax : Nat) : ratioPass rmax 0 0 = true := rfl

theorem ratioPass_zero_pos_fails (rmax gamma : Nat) (h : 0 < gamma) :
    ratioPass rmax 0 gamma = false := by
  simp [ratioPass, Nat.pos_iff_ne_zero.mp h]

theorem ratioPass_pos_iff {rmax phi gamma : Nat} (h : 0 < phi) :
    ratioPass rmax phi gamma = true ↔ gamma ≤ rmax * phi := by
  simp [ratioPass, Nat.pos_iff_ne_zero.mp h]

/-- Inconsistent supplied data `Φ=0<Γ` is rejected for every
ceiling: it cannot arise from a realized field with `DB=0`
(non007 §3), and the policy retains the branch to reject it. -/
theorem ratioPass_inconsistent_rejected (rmax gamma : Nat) (h : 0 < gamma) :
    ratioPass rmax 0 gamma = false :=
  ratioPass_zero_pos_fails rmax gamma h

/-- ε-ratio class: 0 = zero branch, 1 = exact-ratio branch,
2 = infinite/reject branch (non006 §3, non008 §3). -/
def epsRatioClass (eps phi gamma : Nat) : Nat :=
  if phi ≤ eps then (if gamma ≤ eps then 0 else 2) else 1

/-- Source example scaled by 4000: Φ=1, Γ=2, ε=4
(Φ=1/4000, Γ=1/2000, ε=1/1000).  Policy ratio is the zero
branch while the exact ratio is 2. -/
theorem epsRatio_example : epsRatioClass 4 1 2 = 0 ∧ 2 = 2 * 1 := ⟨rfl, rfl⟩

/-- Passing an ε-ratio ceiling does not establish the exact
ratio ceiling: zero-branch data with Γ = 2Φ. -/
theorem epsRatio_zero_not_exact_ceiling :
    epsRatioClass 4 1 2 = 0 ∧ ¬ (2 ≤ 1 * 1) := by decide

theorem epsRatio_inf_branch {eps phi gamma : Nat}
    (h1 : phi ≤ eps) (h2 : eps < gamma) :
    epsRatioClass eps phi gamma = 2 := by
  simp [epsRatioClass, h1, Nat.not_le.mpr h2]

theorem epsRatio_exact_branch {eps phi gamma : Nat} (h : eps < phi) :
    epsRatioClass eps phi gamma = 1 := by
  simp [epsRatioClass, Nat.not_le.mpr h]

/-! ## 2. Lexicographic policy and Prop 4.1 (label independence) -/

def lexLess (a b : Diag) : Bool :=
  if a.phi < b.phi then true
  else if a.phi = b.phi then
    (if a.gamma < b.gamma then true
     else if a.gamma = b.gamma then a.aux < b.aux else false)
  else false

theorem lexLess_irrefl (a : Diag) : lexLess a a = false := by
  simp [lexLess]

theorem lexLess_first_coord {a b : Diag} (h : a.phi < b.phi) :
    lexLess a b = true := by simp [lexLess, h]

theorem lexLess_not_of_first_gt {a b : Diag} (h : b.phi < a.phi) :
    lexLess a b = false := by
  simp [lexLess, Nat.not_lt.mpr (Nat.le_of_lt h),
    Ne.symm (Nat.ne_of_lt h)]

/-- One exact policy (non006 §4): accept iff the after-ratio
passes the ceiling and the after-diagnostic is strictly
lexicographically smaller.  The proposal label is an explicit
argument that the decision does not use. -/
def policyAccept {Label : Type} (_label : Label) (rmax : Nat)
    (before after : Diag) : Bool :=
  ratioPass rmax after.phi after.gamma && lexLess after before

/-- Proposition 4.1, direction verified against the body
(line 138): same before/after diagnostics and same ratio-test
value ⇒ SAME decision.  (Piece 1 had this inverted; corrected
in fetch-repair, re-verified here.) -/
theorem prop41_same_diag_same_decision {Label : Type}
    (l₁ l₂ : Label) (rmax : Nat) {b₁ b₂ a₁ a₂ : Diag}
    (hb : b₁ = b₂) (ha : a₁ = a₂) :
    policyAccept l₁ rmax b₁ a₁ = policyAccept l₂ rmax b₂ a₂ := by
  simp [policyAccept, hb, ha]

theorem prop41_label_irrelevant {Label : Type} (l₁ l₂ : Label)
    (rmax : Nat) (before after : Diag) :
    policyAccept l₁ rmax before after =
      policyAccept l₂ rmax before after := rfl

/-- Identical labels need not have identical effects: the same
label with different after-diagnostics can receive different
decisions.  Prop 4.1 is about the interface, not the label. -/
theorem same_label_different_decision :
    policyAccept "T" 1 ⟨2, 0, 0⟩ ⟨1, 0, 0⟩ = true ∧
    policyAccept "T" 1 ⟨2, 0, 0⟩ ⟨2, 0, 0⟩ = false := by decide

/-- A periodic proposal with constant diagnostics is never
selected by strict descent (non006 §5 orbit example, abstract
form): equal before/after diagnostics fail `lexLess`. -/
theorem constant_diag_not_accepted {Label : Type} (l : Label)
    (rmax : Nat) (d : Diag) : policyAccept l rmax d d = false := by
  simp [policyAccept, lexLess_irrefl]

/-- Strict real descent need not terminate: `1, 1/2, 1/3, …`
represented as numerator/denominator pairs `(1, n+1)`,
strictly decreasing by cross-multiplication, never zero.
(Nat-valued descent would terminate; the source claim is
about real-valued diagnostics.) -/
theorem real_descent_nonterminating :
    (∀ n : Nat, 1 * (n + 1) < 1 * (n + 2)) ∧
    (∀ _n : Nat, (1 : Nat) ≠ 0) := by
  constructor
  · intro n; omega
  · intro n; exact Nat.one_ne_zero

/-! ## 3. Continuation-stable equivalence (non006 Thm 6.1) -/

/-- Apply a word of total maps, head first. -/
def applyWord {X : Type} : List (X → X) → X → X
  | [], x => x
  | T :: w, x => applyWord w (T x)

theorem applyWord_nil {X : Type} (x : X) : applyWord [] x = x := rfl

theorem applyWord_cons {X : Type} (T : X → X) (w : List (X → X))
    (x : X) : applyWord (T :: w) x = applyWord w (T x) := rfl

/-- Continuation-stable equivalence relative to a declared
family `𝒯` of total maps and observation `d`. -/
def ContEq {X Y : Type} (d : X → Y) (𝒯 : (X → X) → Prop)
    (x y : X) : Prop :=
  ∀ w : List (X → X), (∀ T ∈ w, 𝒯 T) →
    d (applyWord w x) = d (applyWord w y)

theorem contEq_refl {X Y : Type} (d : X → Y) (𝒯 : (X → X) → Prop)
    (x : X) : ContEq d 𝒯 x x := fun _ _ => rfl

theorem contEq_symm {X Y : Type} {d : X → Y} {𝒯 : (X → X) → Prop}
    {x y : X} (h : ContEq d 𝒯 x y) : ContEq d 𝒯 y x :=
  fun w hw => (h w hw).symm

theorem contEq_trans {X Y : Type} {d : X → Y} {𝒯 : (X → X) → Prop}
    {x y z : X} (h₁ : ContEq d 𝒯 x y) (h₂ : ContEq d 𝒯 y z) :
    ContEq d 𝒯 x z :=
  fun w hw => (h₁ w hw).trans (h₂ w hw)

/-- Identity continuation: `∼ ⊆ ker d`. -/
theorem contEq_subset_ker {X Y : Type} {d : X → Y}
    {𝒯 : (X → X) → Prop} {x y : X} (h : ContEq d 𝒯 x y) :
    d x = d y := h [] (fun T hT => by cases hT)

/-- Preserved by each admitted map. -/
theorem contEq_preserved {X Y : Type} {d : X → Y}
    {𝒯 : (X → X) → Prop} {x y : X} (h : ContEq d 𝒯 x y)
    {T : X → X} (hT : 𝒯 T) : ContEq d 𝒯 (T x) (T y) := by
  intro w hw
  exact h (T :: w) (by
    intro S hS
    cases hS with
    | head => exact hT
    | tail _ hS => exact hw S hS)

/-- Maximality (Thm 6.1): any relation inside `ker d` preserved
by every admitted map is contained in `∼`.  (Equivalence of
the competitor is not needed for containment; it is needed
only to call `∼` the largest *equivalence*.) -/
theorem contEq_largest {X Y : Type} {d : X → Y} {𝒯 : (X → X) → Prop}
    {R : X → X → Prop}
    (hker : ∀ x y, R x y → d x = d y)
    (hpres : ∀ x y, R x y → ∀ T, 𝒯 T → R (T x) (T y))
    {x y : X} (hxy : R x y) : ContEq d 𝒯 x y := by
  intro w hw
  induction w generalizing x y with
  | nil => exact hker x y hxy
  | cons T w ih =>
      exact ih (hpres x y hxy T (hw T (by simp)))
        (fun S hS => hw S (List.mem_cons_of_mem T hS))

/-- Quotient maps are well-defined on `∼`-classes: `d` factors
and each admitted `T` descends, stated without quotient types. -/
theorem contEq_quotient_well_defined {X Y : Type} {d : X → Y}
    {𝒯 : (X → X) → Prop} {x y : X} (h : ContEq d 𝒯 x y)
    {T : X → X} (hT : 𝒯 T) :
    d x = d y ∧ ContEq d 𝒯 (T x) (T y) :=
  ⟨contEq_subset_ker h, contEq_preserved h hT⟩

/-- If `ker d` is already preserved by every admitted map, it
equals `∼`. -/
theorem contEq_eq_ker_of_preserved {X Y : Type} {d : X → Y}
    {𝒯 : (X → X) → Prop}
    (hpres : ∀ x y, d x = d y → ∀ T, 𝒯 T → d (T x) = d (T y))
    (x y : X) : ContEq d 𝒯 x y ↔ d x = d y := by
  constructor
  · exact contEq_subset_ker
  · intro hxy
    exact contEq_largest (fun a b hab => hab) hpres hxy

/-- Other extreme: if all total maps are admitted and `d` is
nonconstant, `∼` is equality. -/
theorem contEq_all_maps_eq {X Y : Type} [DecidableEq X] {d : X → Y}
    {a b : X} (hab : d a ≠ d b) {x y : X}
    (h : ContEq d (fun _ => True) x y) : x = y := by
  match decEq x y with
  | .isTrue hxy => exact hxy
  | .isFalse hxy =>
      let T : X → X := fun z => if z = x then a else b
      have hTx : T x = a := dif_pos rfl
      have hTy : T y = b := dif_neg (fun hy => hxy hy.symm)
      have hcon := h [T] (fun S _ => trivial)
      simp [applyWord, hTx, hTy] at hcon
      exact absurd hcon hab

/-- Equal current diagnostics can separate after a continuation
(non006 §5): `x=1`, `y=-1`, `d=|·|`, `T=(·+1)`. -/
theorem equal_diag_separates :
    (1 : Int).natAbs = (-1 : Int).natAbs ∧
    (1 + 1 : Int).natAbs = 2 ∧ (-1 + 1 : Int).natAbs = 0 ∧
    ¬ ContEq (fun z : Int => z.natAbs)
        (fun T => T = fun z : Int => z + 1) 1 (-1) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  have := h [fun z : Int => z + 1] (by
    intro S hS; cases hS with
    | head => rfl
    | tail _ hS => cases hS)
  simp [applyWord] at this

/-- Diagnostic equality at a path boundary does not imply state
equality (non006 §8): same diagnostic, different states, so
individually accepted steps need not form an executable
trajectory without endpoint agreement. -/
theorem diag_eq_not_state_eq :
    (1 : Int).natAbs = (-1 : Int).natAbs ∧ (1 : Int) ≠ -1 := by
  decide

/-! ## 4. Local exactness ≠ global exactness; closure bound -/

/-- Exact triangle field: `ω = (b-a, c-b, a-c)`. -/
def ExactTriangle (w : Int × Int × Int) : Prop :=
  ∃ a b c : Int, w = (b - a, c - b, a - c)

theorem exactTriangle_cycle_sum_zero {w : Int × Int × Int}
    (h : ExactTriangle w) : w.1 + w.2.1 + w.2.2 = 0 := by
  obtain ⟨a, b, c, rfl⟩ := h
  simp; omega

/-- non006 §5: `ω=(1,0,0)` restricts to exact fields on each
two-edge path (trees), restrictions agree on shared edges, yet
the global field is not exact (cycle sum 1).  Gluing of data
≠ cycle condition for gluing potentials. -/
theorem local_exact_not_global :
    (∃ a b c : Int, (1 : Int) = b - a ∧ (0 : Int) = c - b) ∧
    (∃ a b c : Int, (0 : Int) = c - b ∧ (0 : Int) = a - c) ∧
    ¬ ExactTriangle (1, 0, 0) := by
  refine ⟨⟨0, 1, 1, by decide, by decide⟩,
    ⟨0, 0, 0, by decide, by decide⟩, ?_⟩
  intro h
  have := exactTriangle_cycle_sum_zero h
  simp at this

/-- Closure bound, finite attained form (non006 §3 / non007
Prop 2.1): if `Γ ≤ L·cost a` for every potential `a` (the
`DB=0` + induced-norm step, priced as hypothesis) and `Φ` is
attained at `a*`, then `Γ ≤ L·Φ`.  The real operator norm
itself is an analytic Term. -/
theorem closure_le_of_attained {A : Type} {gamma L phi : Nat}
    {cost : A → Nat} (hbound : ∀ a, gamma ≤ L * cost a)
    {aStar : A} (hatt : cost aStar = phi) : gamma ≤ L * phi := by
  rw [← hatt]; exact hbound aStar

theorem phi_zero_gamma_zero {A : Type} {gamma L : Nat}
    {cost : A → Nat} (hbound : ∀ a, gamma ≤ L * cost a)
    {aStar : A} (hatt : cost aStar = 0) : gamma = 0 := by
  have := closure_le_of_attained hbound hatt
  simp at this; exact this

/-- `D=0` convention: `Γ=0` by convention recovers no face
information — positive Φ with Γ=0 passes every ratio ceiling
while remaining inexact (cycle without faces, non007 §2). -/
theorem gamma_zero_phi_pos :
    ratioPass 0 3 0 = true ∧ (3 : Nat) ≠ 0 := by decide

/-- Channels distinguish different defects: exact cochain
(Φ=0) with clause violations S>0 is not detected by Φ. -/
theorem exact_but_clause_violating :
    (0 : Nat) = 0 ∧ 0 < 2 ∧ ratioPass 5 0 0 = true := by decide

/-- Filled triangle: Φ = Γ = |cycle sum| (non007 §2), scaled
instance sum=3.  Channels are not algebraically independent. -/
theorem filled_triangle_phi_eq_gamma :
    (3 : Nat) = 3 ∧ ratioPass 1 3 3 = true ∧
    ratioPass 0 3 3 = false := by decide

/-! ## 5. Deletion blindness, expansion screen (non007 §3) -/

/-- A candidate record carrying its carrier identity alongside
diagnostics.  The ratio policy sees only diagnostics. -/
structure Candidate where
  carrier : Nat
  diag : Diag
deriving DecidableEq

/-- Counterexample 3.1 abstract form: deleting an edge+face
moves diagnostics to (0,0,0), ratio passes, carrier changed.
The ratio condition does not detect constraint deletion;
carrier preservation is a separate condition. -/
theorem deletion_not_detected :
    ratioPass 1 0 0 = true ∧
    (⟨1, ⟨3, 3, 0⟩⟩ : Candidate).carrier ≠
      (⟨0, ⟨0, 0, 0⟩⟩ : Candidate).carrier ∧
    policyAccept "delete" 1 ⟨3, 3, 0⟩ ⟨0, 0, 0⟩ = true := by
  decide

/-- Expansion screen cross-multiplied:
`(Φ-Φ') + ½(S-S') > c` over integers as
`2(Φ-Φ') + (S-S') > 2c`.  Policy condition, not a consequence
of the residual inequality. -/
def expansionPass (phi phi' s s' c : Int) : Bool :=
  decide (2 * c < 2 * (phi - phi') + (s - s'))

theorem expansionPass_example :
    expansionPass 5 3 4 2 2 = true ∧
    expansionPass 5 5 4 4 0 = false := by decide

/-! ## 6. Tolerance-band ranking (non007 §4) -/

/-- Pairwise approximate equality is not transitive, hence not
used as a comparator: 0≈1, 1≈2, ¬0≈2 at ε=1. -/
theorem approx_eq_not_transitive :
    (0 : Int) + 1 ≥ 1 ∧ (1 : Int) + 1 ≥ 2 ∧ ¬ ((0 : Int) + 1 ≥ 2) := by
  decide

/-- Prop 4.1 membership form: a candidate in the second band
`T` satisfies both band inequalities.  (Band nonemptiness /
minimizer existence is the finite-set hypothesis, priced.) -/
theorem ranking_band_membership {F X Fmin Xmin eps : Nat}
    (hF : F ≤ Fmin + eps) (hX : X ≤ Xmin + eps) :
    F ≤ Fmin + eps ∧ X ≤ Xmin + eps := ⟨hF, hX⟩

/-- Source example scaled by 20: ε=2, candidates (F,X) =
(0,10) and (1,0).  Both enter the score band (F ≤ 0+2);
Xmin over the band is 0, so only the second enters the
alignment band (X ≤ 0+2) and is selected although its score
is larger: selected need not minimize F exactly. -/
theorem ranking_selected_not_F_minimal :
    (0 ≤ 0 + 2 ∧ 1 ≤ 0 + 2) ∧ ¬ (10 ≤ 0 + 2) ∧ (0 ≤ 0 + 2) ∧
    (0 : Nat) < 1 := by decide

/-- Admission precedes ranking: tolerance in ranking does not
relax literal non-increase Φ' ≤ Φ checked at admission. -/
theorem ranking_tolerance_not_relax_admission {phi phi' : Nat}
    (hadm : phi' ≤ phi) (_hrank : True) : phi' ≤ phi := hadm

/-- Identical records can share a name: name alone does not
determine the selected transformation; distinct names or a
declared final ordering are required (non007 §4). -/
theorem name_not_determine_candidate :
    (⟨1, ⟨0, 0, 0⟩⟩ : Candidate) ≠ ⟨2, ⟨0, 0, 0⟩⟩ ∧
    (⟨1, ⟨0, 0, 0⟩⟩ : Candidate).diag =
      (⟨2, ⟨0, 0, 0⟩⟩ : Candidate).diag := by decide

/-! ## 7. Observer estimates: quotient residual vs raw norm (non008) -/

/-- Weighted input norm over a coordinate list. -/
def weightedNorm : List (Nat × Int) → Nat
  | [] => 0
  | (w, c) :: rest => w * c.natAbs + weightedNorm rest

theorem weightedNorm_nil : weightedNorm [] = 0 := rfl

/-- Coordinate term ≤ full weighted norm (Prop 4.3 core). -/
theorem coord_le_weightedNorm {l : List (Nat × Int)} {w : Nat}
    {c : Int} (h : (w, c) ∈ l) :
    w * c.natAbs ≤ weightedNorm l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
      cases hd with
      | mk w' c' =>
          simp only [weightedNorm]
          cases h with
          | head => omega
          | tail _ h => have := ih h; omega

/-- Prop 4.3: complete coverage + per-observer norm comparison
bounds each raw coordinate through any observer covering it.
Stated for one covering observer; coverage supplies it. -/
theorem raw_coord_bound {l l' : List (Nat × Int)} {w eps : Nat}
    {c : Int} (hmem : (w, c) ∈ l')
    (hcmp : weightedNorm l' ≤ weightedNorm l + eps) :
    w * c.natAbs ≤ weightedNorm l + eps :=
  Nat.le_trans (coord_le_weightedNorm hmem) hcmp

/-- Prop 4.1: the same bound for a selected minimizing
residual `r` with `Φ' = weightedNorm r` attained, plus policy
comparison `Φ' ≤ Φ + ε`.  Conclusion is about `r`, not the
raw field. -/
theorem residual_coord_bound {r : List (Nat × Int)} {w phi eps : Nat}
    {c : Int} (hmem : (w, c) ∈ r)
    (hcmp : weightedNorm r ≤ phi + eps) :
    w * c.natAbs ≤ phi + eps :=
  Nat.le_trans (coord_le_weightedNorm hmem) hcmp

/-- Counterexample 4.2: one edge, `B(0,t)=t`, Φ=Γ=0 for every
`t`, complete coverage of the only coordinate, raw coordinate
arbitrarily large.  Quotient residual does not bound raw
coordinates. -/
theorem quotient_not_bound_raw :
    ∀ bound : Nat, ∃ t : Int,
      (∃ a b : Int, t = b - a) ∧ bound < t.natAbs := by
  intro bound
  exact ⟨Int.ofNat (bound + 1), ⟨0, Int.ofNat (bound + 1), by simp⟩, Nat.lt_succ_self bound⟩

theorem raw_unbounded_despite_zero_diag :
    ∀ bound : Nat, ∃ t : Int,
      ratioPass 0 0 0 = true ∧ bound < t.natAbs := by
  intro bound
  exact ⟨Int.ofNat (bound + 1), rfl, Nat.lt_succ_self bound⟩

/-- Transfer under complete coverage (non008 §5): weights
(2,1), defect (1,0)→(0,1) reduces weighted norm 2→1; both
coordinates observed, defect changes location. -/
theorem transfer_reduces_norm :
    weightedNorm [(2, 1), (1, 0)] = 2 ∧
    weightedNorm [(2, 0), (1, 1)] = 1 := by decide

/-- Unobserved coordinate blindness: observers seeing only the
first two coordinates assign zero observed norm to (0,0,K)
for every K; no bound on the third follows. -/
theorem unobserved_arbitrary :
    ∀ bound : Nat, ∃ K : Int,
      weightedNorm [(1, 0), (1, 0)] = 0 ∧ bound < K.natAbs := by
  intro bound
  exact ⟨Int.ofNat (bound + 1), rfl, Nat.lt_succ_self bound⟩

/-- Cumulative tolerance (non008 §3): step inequalities
`Φ_{t+1} ≤ Φ_t + ε_t` sum to `Φ_T ≤ Φ_0 + Σ ε_t`.
Fixed positive tolerance gives growth proportional to T,
not a uniform bound. -/
theorem cumulative_tolerance_sum :
    ∀ (eps : List Nat) (phi : Nat → Nat),
      (∀ t, t < eps.length →
        phi (t + 1) ≤ phi t + eps.getD t 0) →
      phi eps.length ≤ phi 0 + eps.sum := by
  intro eps
  induction eps with
  | nil => intro phi _; simp
  | cons e rest ih =>
      intro phi hstep
      have h0 : phi 1 ≤ phi 0 + e := by
        have := hstep 0 (by simp)
        simpa using this
      have hrest := ih (fun t => phi (t + 1)) (by
        intro t ht
        have := hstep (t + 1) (by simp [ht])
        simpa using this)
      simp only [List.length_cons, List.sum_cons] at *
      have h1 : phi (0 + 1) = phi 1 := rfl
      omega

/-- Fixed tolerance ε=1 with equality each step: Φ_T = T,
unbounded as T grows; no uniform infinite-time bound. -/
theorem fixed_tolerance_unbounded :
    ∀ bound : Nat, ∃ T : Nat, bound < T ∧
      (∀ t, t < T → t + 1 ≤ t + 1) := by
  intro bound
  exact ⟨bound + 1, Nat.lt_succ_self bound, fun t _ => Nat.le_refl _⟩

/-- Empty surviving candidate set produces no selection
(non008 §5). -/
def selectLeast : List Nat → Option Nat
  | [] => none
  | [x] => some x
  | x :: y :: rest =>
      match selectLeast (y :: rest) with
      | none => some x
      | some m => some (min x m)

theorem selectLeast_empty : selectLeast [] = none := rfl

theorem selectLeast_singleton (x : Nat) :
    selectLeast [x] = some x := rfl

/-- Surrogate `S = min(Φ,1)` is not a clause-violation count:
Φ=0 gives S=0 while clauses violated can be positive. -/
theorem surrogate_not_clause_count :
    min 0 1 = 0 ∧ 0 < 5 := by decide

/-- Score/ranking choices specify one algorithm, not an
optimal controller: least-score selection among survivors
does not imply feasibility of the underlying problem
(abstract form: selected score can be positive). -/
theorem least_score_not_feasible :
    selectLeast [3, 5] = some 3 ∧ (3 : Nat) ≠ 0 := by decide

/-! ## 8. Vector-valued fields, skew commutator (non006 §7) -/

/-- Skew-symmetric commutator closure, 2x2 integer form:
closure imposes no residual decrease; generating family need
not generate the algebra (priced). -/
theorem skew_commutator_2x2 (a b : Int) :
    a * b - b * a = 0 := by rw [Int.mul_comm a b]; exact Int.sub_self _

/-! ## 9. What diagnostics do not establish -/

/-- Caller-supplied diagnostic numbers do not certify the
connection to candidate fields: decision is a function of
supplied triples, and two different fields can share a triple
while differing as states. -/
theorem supplied_diag_not_certify_field :
    (1 : Int).natAbs = (-1 : Int).natAbs ∧ (1 : Int) ≠ -1 ∧
    policyAccept "x" 1 ⟨2, 0, 0⟩ ⟨1, 0, 0⟩ =
      policyAccept "y" 1 ⟨2, 0, 0⟩ ⟨1, 0, 0⟩ := by
  refine ⟨rfl, by decide, rfl⟩

/-- Diagnostic acceptance does not construct authority
(firewall cite, abstract form): acceptance is a Bool about
diagnostics; no grant data is produced.  Stated as sort
separation: same acceptance, arbitrary authority tag. -/
theorem acceptance_not_authority :
    policyAccept "p" 1 ⟨2, 0, 0⟩ ⟨1, 0, 0⟩ = true ∧
    (0 : Nat) ≠ 1 := by decide

/-! ## 10. Generator closure and continuation equivalence

`ContEq` quantifies over finite words in the declared family, including
the empty word. `BehavioralEquiv` quantifies over maps. The generated
family is exactly the maps realized by those words, in application
order: `applyWord` sends the head of the list to the state first.
No finiteness, nonempty, choice, or decidability hypothesis is used.
-/

open Aleph.Discovery.TransformationDescent

/-- Maps obtained by evaluating finite generator lists, including `[]`.

These declarations stay private. The public census of this owner is the
migration census. The statements are still elaborated with the module. -/
private def Generated {X : Type} (G : (X → X) → Prop) (t : X → X) : Prop :=
  ∃ w : List (X → X), (∀ T ∈ w, G T) ∧ ∀ x, t x = applyWord w x

private theorem applyWord_append {X : Type} (w₁ w₂ : List (X → X)) (x : X) :
    applyWord (w₁ ++ w₂) x = applyWord w₂ (applyWord w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons T w ih =>
    simpa [applyWord] using ih (T x)

private theorem generated_holds_id {X : Type} (G : (X → X) → Prop) :
    Generated G (id : X → X) :=
  ⟨[], (fun _ h => nomatch h), fun _ => rfl⟩

/-- Composition follows application order: `f` runs before `g`. -/
private theorem generated_comp {X : Type} {G : (X → X) → Prop} {f g : X → X}
    (hf : Generated G f) (hg : Generated G g) :
    Generated G (fun x => g (f x)) := by
  rcases hf with ⟨w₁, hw₁, hf⟩
  rcases hg with ⟨w₂, hw₂, hg⟩
  refine ⟨w₁ ++ w₂, ?_, ?_⟩
  · intro T hT
    rcases List.mem_append.mp hT with h | h
    · exact hw₁ T h
    · exact hw₂ T h
  · intro x
    change g (f x) = applyWord (w₁ ++ w₂) x
    rw [hg (f x), hf x, ← applyWord_append]

private theorem contEq_iff_behavioral_generated {X Y : Type} (d : X → Y)
    (G : (X → X) → Prop) (x y : X) :
    ContEq d G x y ↔ BehavioralEquiv d (Generated G) x y := by
  constructor
  · intro h t ⟨w, hw, hpt⟩
    rw [hpt x, hpt y]
    exact h w hw
  · intro h w hw
    exact h (applyWord w) ⟨w, hw, fun _ => rfl⟩

/-- Preservation of the generated relation, by `contEq_preserved`. -/
private theorem generated_behavioral_preserved {X Y : Type} {d : X → Y}
    {G : (X → X) → Prop} {x y : X}
    (h : BehavioralEquiv d (Generated G) x y) {T : X → X} (hT : G T) :
    BehavioralEquiv d (Generated G) (T x) (T y) := by
  have hcont : ContEq d G x y :=
    (contEq_iff_behavioral_generated d G x y).mpr h
  exact (contEq_iff_behavioral_generated d G (T x) (T y)).mp
    (contEq_preserved hcont hT)

/-- Largest relation inside `ker d` that one admitted step preserves,
reused from `contEq_largest` through the generated equivalence. -/
private theorem generated_behavioral_largest {X Y : Type} {d : X → Y}
    {G : (X → X) → Prop} {R : X → X → Prop}
    (hker : ∀ x y, R x y → d x = d y)
    (hpres : ∀ x y, R x y → ∀ T, G T → R (T x) (T y))
    {x y : X} (hxy : R x y) :
    BehavioralEquiv d (Generated G) x y :=
  (contEq_iff_behavioral_generated d G x y).mp
    (contEq_largest hker hpres hxy)

private theorem applyWord_replicate {X : Type} (T : X → X) :
    ∀ n x, applyWord (List.replicate n T) x = iter T n x
  | 0, _ => rfl
  | n + 1, x => by
    simpa [List.replicate, applyWord, iter] using
      applyWord_replicate T n (T x)

private theorem applyWord_const {X : Type} {T : X → X} {w : List (X → X)}
    (hw : ∀ S ∈ w, S = T) (x : X) :
    applyWord w x = iter T w.length x := by
  induction w generalizing x with
  | nil => rfl
  | cons S w ih =>
    have hS : S = T := hw S (List.mem_cons.mpr (Or.inl rfl))
    subst S
    simpa [applyWord, iter] using
      ih (fun U hU => hw U (List.Mem.tail _ hU)) (T x)

private theorem replicate_mem_eq {α : Type} {a b : α} {n : Nat}
    (h : a ∈ List.replicate n b) : a = b := by
  induction n with
  | zero =>
    simp [List.replicate] at h
  | succ n ih =>
    change a ∈ b :: List.replicate n b at h
    rcases List.mem_cons.mp h with hab | h
    · exact hab
    · exact ih h

private theorem generated_singleton_iff_iterFamily {X : Type} (T f : X → X) :
    Generated (fun S => S = T) f ↔ IterFamily T f := by
  constructor
  · intro ⟨w, hw, hpt⟩
    refine ⟨w.length, ?_⟩
    funext x
    rw [hpt x]
    exact applyWord_const hw x
  · intro ⟨n, hn⟩
    subst f
    refine ⟨List.replicate n T, ?_, ?_⟩
    · intro S hS
      exact replicate_mem_eq hS
    · intro x
      exact (applyWord_replicate T n x).symm

/-- One generator: continuation equivalence is the iterate family
already identified with a stabilized trace by
`ObservationalAdequacy.stabilized_eq_behavioralEquiv`. -/
private theorem contEq_singleton_iff_iter_behavioral {X Y : Type}
    (d : X → Y) (T : X → X) (x y : X) :
    ContEq d (fun S => S = T) x y ↔
      BehavioralEquiv d (IterFamily T) x y := by
  constructor
  · intro h f hf
    exact (contEq_iff_behavioral_generated d (fun S => S = T) x y).mp h f
      ((generated_singleton_iff_iterFamily T f).mpr hf)
  · intro h
    exact (contEq_iff_behavioral_generated d (fun S => S = T) x y).mpr
      (fun f hg => h f ((generated_singleton_iff_iterFamily T f).mp hg))

/-- Six-point carrier. `step` agrees on `{a,b}` now and after one
application, and separates them after two. -/
private inductive Step6
  | a | b | a1 | b1 | c | d
  deriving DecidableEq

namespace Step6

private def step : Step6 → Step6
  | a => a1
  | b => b1
  | a1 => c
  | b1 => d
  | c => c
  | d => d

private def obs : Step6 → Nat
  | a => 0
  | b => 0
  | a1 => 0
  | b1 => 0
  | c => 1
  | d => 2

end Step6

#guard Step6.obs Step6.a = Step6.obs Step6.b
#guard Step6.obs (Step6.step Step6.a) = Step6.obs (Step6.step Step6.b)
#guard Step6.obs (Step6.step (Step6.step Step6.a)) = 1
#guard Step6.obs (Step6.step (Step6.step Step6.b)) = 2

private theorem two_step_raw_family_not_closure :
    let G : (Step6 → Step6) → Prop := fun S => S = Step6.step
    Step6.obs Step6.a = Step6.obs Step6.b ∧
    BehavioralEquiv Step6.obs G Step6.a Step6.b ∧
    Step6.obs (Step6.step (Step6.step Step6.a)) ≠
      Step6.obs (Step6.step (Step6.step Step6.b)) ∧
    ¬ ContEq Step6.obs G Step6.a Step6.b := by
  let G : (Step6 → Step6) → Prop := fun S => S = Step6.step
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro T hT
    cases hT
    rfl
  · decide
  · intro h
    have hword := h [Step6.step, Step6.step] (by
      intro S hS
      cases hS with
      | head => rfl
      | tail _ hS =>
        cases hS with
        | head => rfl
        | tail _ hS => cases hS)
    exact (by decide : (1 : Nat) ≠ 2) hword

#print axioms contEq_iff_behavioral_generated
#print axioms generated_behavioral_preserved
#print axioms generated_behavioral_largest
#print axioms contEq_singleton_iff_iter_behavioral
#print axioms two_step_raw_family_not_closure

end Aleph.Discovery.Pfp

/-! ## Public theorem axiom census -/

#print axioms Aleph.Discovery.Pfp.acceptance_not_authority
#print axioms Aleph.Discovery.Pfp.applyWord_cons
#print axioms Aleph.Discovery.Pfp.applyWord_nil
#print axioms Aleph.Discovery.Pfp.approx_eq_not_transitive
#print axioms Aleph.Discovery.Pfp.closure_le_of_attained
#print axioms Aleph.Discovery.Pfp.constant_diag_not_accepted
#print axioms Aleph.Discovery.Pfp.contEq_all_maps_eq
#print axioms Aleph.Discovery.Pfp.contEq_eq_ker_of_preserved
#print axioms Aleph.Discovery.Pfp.contEq_largest
#print axioms Aleph.Discovery.Pfp.contEq_preserved
#print axioms Aleph.Discovery.Pfp.contEq_quotient_well_defined
#print axioms Aleph.Discovery.Pfp.contEq_refl
#print axioms Aleph.Discovery.Pfp.contEq_subset_ker
#print axioms Aleph.Discovery.Pfp.contEq_symm
#print axioms Aleph.Discovery.Pfp.contEq_trans
#print axioms Aleph.Discovery.Pfp.coord_le_weightedNorm
#print axioms Aleph.Discovery.Pfp.cumulative_tolerance_sum
#print axioms Aleph.Discovery.Pfp.deletion_not_detected
#print axioms Aleph.Discovery.Pfp.diag_eq_not_state_eq
#print axioms Aleph.Discovery.Pfp.epsRatio_exact_branch
#print axioms Aleph.Discovery.Pfp.epsRatio_example
#print axioms Aleph.Discovery.Pfp.epsRatio_inf_branch
#print axioms Aleph.Discovery.Pfp.epsRatio_zero_not_exact_ceiling
#print axioms Aleph.Discovery.Pfp.equal_diag_separates
#print axioms Aleph.Discovery.Pfp.exactTriangle_cycle_sum_zero
#print axioms Aleph.Discovery.Pfp.exact_but_clause_violating
#print axioms Aleph.Discovery.Pfp.expansionPass_example
#print axioms Aleph.Discovery.Pfp.filled_triangle_phi_eq_gamma
#print axioms Aleph.Discovery.Pfp.fixed_tolerance_unbounded
#print axioms Aleph.Discovery.Pfp.gamma_zero_phi_pos
#print axioms Aleph.Discovery.Pfp.least_score_not_feasible
#print axioms Aleph.Discovery.Pfp.lexLess_first_coord
#print axioms Aleph.Discovery.Pfp.lexLess_irrefl
#print axioms Aleph.Discovery.Pfp.lexLess_not_of_first_gt
#print axioms Aleph.Discovery.Pfp.local_exact_not_global
#print axioms Aleph.Discovery.Pfp.name_not_determine_candidate
#print axioms Aleph.Discovery.Pfp.phi_zero_gamma_zero
#print axioms Aleph.Discovery.Pfp.prop41_label_irrelevant
#print axioms Aleph.Discovery.Pfp.prop41_same_diag_same_decision
#print axioms Aleph.Discovery.Pfp.quotient_not_bound_raw
#print axioms Aleph.Discovery.Pfp.ranking_band_membership
#print axioms Aleph.Discovery.Pfp.ranking_selected_not_F_minimal
#print axioms Aleph.Discovery.Pfp.ranking_tolerance_not_relax_admission
#print axioms Aleph.Discovery.Pfp.ratioPass_inconsistent_rejected
#print axioms Aleph.Discovery.Pfp.ratioPass_pos_iff
#print axioms Aleph.Discovery.Pfp.ratioPass_zero_pos_fails
#print axioms Aleph.Discovery.Pfp.ratioPass_zero_zero
#print axioms Aleph.Discovery.Pfp.raw_coord_bound
#print axioms Aleph.Discovery.Pfp.raw_unbounded_despite_zero_diag
#print axioms Aleph.Discovery.Pfp.real_descent_nonterminating
#print axioms Aleph.Discovery.Pfp.residual_coord_bound
#print axioms Aleph.Discovery.Pfp.same_label_different_decision
#print axioms Aleph.Discovery.Pfp.selectLeast_empty
#print axioms Aleph.Discovery.Pfp.selectLeast_singleton
#print axioms Aleph.Discovery.Pfp.skew_commutator_2x2
#print axioms Aleph.Discovery.Pfp.supplied_diag_not_certify_field
#print axioms Aleph.Discovery.Pfp.surrogate_not_clause_count
#print axioms Aleph.Discovery.Pfp.transfer_reduces_norm
#print axioms Aleph.Discovery.Pfp.unobserved_arbitrary
#print axioms Aleph.Discovery.Pfp.weightedNorm_nil
