/-!
# Muse003Criterion — criterion preorder, relational infimum, nonattainment

MUSE-003 (PR #1264 reconciliation). AuthorityEffect: None.

Init-only standalone file; no imports. Verified with Lean 4.35.0 standalone.
Repository pin 4.33.0 unavailable locally — integration under the pinned
toolchain is NOT established by this file (fence recorded in receipt).

Vocabulary provenance (fetched verbatim, base 409c0936):
- `Aleph.Teaching.Sameness (R : Type v) := R → Prop`
  (fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean, line 23), with
  `Comparison X R := X → X → R` (line 20). An indexed family
  `S : A → Sameness R` is therefore already expressible in the Lean host;
  no new primitive is introduced here. Whether Genesis should name the
  criterion argument explicitly is a vocabulary question, distinct from
  expressive power in Lean.
- `Aleph.Obstruction.Factors pi need := ∃ d, ∀ a, d (pi a) = need a`
  (fm/lean/Aleph/0.0.0.0.3.Obstruction.lean, lines 81-82), restated below
  with `Report X R := X → R`, `Demand X Q := X → Q` (the shapes used
  there via `Aleph.Report`). This is a source-equivalent local restatement,
  not an imported correspondence theorem.
- DER-14703 statements `thirdThread_prefix_indistinguishable` and
  `not_isIntegerThread_thirdThread`
  (fm/lean/Aleph/1.2.0.0.17.DyadicThreadTopologyPrices.lean, lines 216-223)
  are taken as HYPOTHESES in §3: that module imports
  `FiniteToContinuum.DyadicDualThreads`, so it does not compile standalone
  here. The order-theoretic closure is kernel-checked; the instantiation
  obligation is exactly those two named theorems plus `Thread.ext`
  (line 61), also taken as a hypothesis.

The MUSE-002 example `Same N t _ := t = N`, `exact := False`
(Muse002Correspondence.lean) is retained only as a weak logical-consistency
example: its criteria are not nested and its exact predicate is not an
infimum. §3 replaces it as the representative nonattainment statement.
-/

namespace Muse003Criterion

universe u v

/-! ## 1. Criterion implication preorder and relational infimum -/

/-- `P ≤ Q`: every pair meeting criterion `P` meets criterion `Q`.
Stronger (more demanding) criteria lie below weaker ones. -/
def CriterionLE {X : Type u} (P Q : X → X → Prop) : Prop :=
  ∀ a b, P a b → Q a b

theorem criterionLE_refl {X : Type u} (P : X → X → Prop) : CriterionLE P P :=
  fun _ _ h => h

theorem criterionLE_trans {X : Type u} {P Q R : X → X → Prop}
    (h₁ : CriterionLE P Q) (h₂ : CriterionLE Q R) : CriterionLE P R :=
  fun a b h => h₂ a b (h₁ a b h)

/-- The relational infimum of a supplied family: meet every criterion.
No metric, topology, or numerical tolerance is involved; this is not a
real-valued infimal distance. -/
def InfCriterion {X : Type u} (P : Nat → X → X → Prop) : X → X → Prop :=
  fun a b => ∀ n, P n a b

/-- GLB, lower-bound half: the infimum is below every member. -/
theorem infCriterion_le {X : Type u} (P : Nat → X → X → Prop) (n : Nat) :
    CriterionLE (InfCriterion P) (P n) :=
  fun _ _ h => h n

/-- GLB, greatest half: every common lower bound is below the infimum. -/
theorem le_infCriterion {X : Type u} (P : Nat → X → X → Prop)
    (Q : X → X → Prop) (h : ∀ n, CriterionLE Q (P n)) :
    CriterionLE Q (InfCriterion P) :=
  fun a b hQ n => h n a b hQ

/-- Nested (progressively stronger) families: if each successor is below
its predecessor, later criteria are below earlier ones. -/
theorem nested_le {X : Type u} {P : Nat → X → X → Prop}
    (hstep : ∀ n, CriterionLE (P (n + 1)) (P n)) :
    ∀ {m n : Nat}, m ≤ n → CriterionLE (P n) (P m) := by
  intro m n hmn
  induction hmn with
  | refl => exact criterionLE_refl _
  | step _ ih => exact criterionLE_trans (hstep _) ih

/-! ## 2. Indexed sameness needs no new primitive in the Lean host -/

/-- Verbatim shape of `Aleph.Teaching.Sameness`. -/
abbrev Sameness (R : Type v) := R → Prop

/-- An indexed criterion family is a function into existing `Sameness`.
The criterion becomes a term that can participate in further
constructions; no axiom is added. -/
abbrev IndexedSameness (A : Type u) (R : Type v) := A → Sameness R

/-- Each index gives a relation on the carrier via a supplied comparison,
matching `Aleph.Relation.ofComparison` / `Aleph.Teaching.related`. -/
def criterionRelation {X : Type u} {A : Type u} {R : Type v}
    (comparison : X → X → R) (S : IndexedSameness A R) (α : A) :
    X → X → Prop :=
  fun a b => S α (comparison a b)

/-! ## 3. DER-14703 nonattainment, conditional on the two named theorems

`Thread`, `thirdThread`, `IsIntegerThread` are abstracted to a carrier
`T`, a level projection `t`, a distinguished element `U`, and a predicate
`IsInt`. Hypotheses `hprefix`, `hnotint`, `hext` are exactly
`thirdThread_prefix_indistinguishable`, `not_isIntegerThread_thirdThread`,
and `Thread.ext` from DyadicThreadTopologyPrices.lean. -/

section Dyadic

variable {T : Type u} (t : T → Nat → Nat) (U : T) (IsInt : T → Prop)

/-- Finite-prefix sameness criterion `P_n`. -/
def PrefixCriterion (n : Nat) : T → T → Prop :=
  fun a b => ∀ j : Nat, j ≤ n → t a j = t b j

theorem prefixCriterion_succ_le (n : Nat) :
    CriterionLE (PrefixCriterion t (n + 1)) (PrefixCriterion t n) :=
  fun _ _ h j hj => h j (Nat.le_succ_of_le hj)

/-- The infimum of the prefix criteria is levelwise agreement. -/
theorem infPrefix_iff (a b : T) :
    InfCriterion (PrefixCriterion t) a b ↔ ∀ j : Nat, t a j = t b j :=
  ⟨fun h j => h j j (Nat.le_refl j), fun h _ j _ => h j⟩

/-- With `Thread.ext` as hypothesis, the infimum criterion is identity. -/
theorem infPrefix_iff_eq
    (hext : ∀ {a b : T}, (∀ j : Nat, t a j = t b j) → a = b) (a b : T) :
    InfCriterion (PrefixCriterion t) a b ↔ a = b :=
  ⟨fun h => hext ((infPrefix_iff t a b).mp h),
   fun h => (infPrefix_iff t a b).mpr (fun j => by rw [h])⟩

/-- A criterion is attainable (for `U`) if some admissible element meets it. -/
def Attainable (Q : T → T → Prop) : Prop :=
  ∃ a : T, IsInt a ∧ Q a U

/-- The declared family: finite-prefix criteria plus their infimum. -/
def InFamily (Q : T → T → Prop) : Prop :=
  (∃ n, Q = PrefixCriterion t n) ∨ Q = InfCriterion (PrefixCriterion t)

/-- **Nonattainment.** Conditional on the two DER-14703 statements and
`Thread.ext`: every finite-prefix criterion is attainable, the infimum
criterion is not, and the declared family has no least attainable
criterion. Improvement at every finite stage does not yield completion. -/
theorem dyadic_nonattainment
    (hext : ∀ {a b : T}, (∀ j : Nat, t a j = t b j) → a = b)
    (hprefix : ∀ n : Nat, ∃ a : T, IsInt a ∧ ∀ j : Nat, j ≤ n → t a j = t U j)
    (hnotint : ¬ IsInt U) :
    (∀ n, Attainable U IsInt (PrefixCriterion t n)) ∧
    ¬ Attainable U IsInt (InfCriterion (PrefixCriterion t)) ∧
    ¬ ∃ Q, InFamily t Q ∧ Attainable U IsInt Q ∧
        ∀ Q', InFamily t Q' → Attainable U IsInt Q' → CriterionLE Q Q' := by
  have hfin : ∀ n, Attainable U IsInt (PrefixCriterion t n) :=
    fun n => hprefix n
  have hinf : ¬ Attainable U IsInt (InfCriterion (PrefixCriterion t)) := by
    rintro ⟨a, haInt, haInf⟩
    have : a = U := (infPrefix_iff_eq t hext a U).mp haInf
    exact hnotint (this ▸ haInt)
  refine ⟨hfin, hinf, ?_⟩
  rintro ⟨Q, hQfam, ⟨a, haInt, haQ⟩, hleast⟩
  -- The witness `a` for the least attainable criterion meets every
  -- finite-prefix criterion: for `Q = P_n` by leastness against each
  -- attainable `P_m`; for `Q = P_∞` directly.
  have hall : ∀ m, PrefixCriterion t m a U := by
    intro m
    have hle : CriterionLE Q (PrefixCriterion t m) :=
      hleast _ (Or.inl ⟨m, rfl⟩) (hfin m)
    exact hle a U haQ
  exact hinf ⟨a, haInt, fun m => hall m⟩

end Dyadic

/-! ## 4. Evaluator-defect / factorization bridge

`Factors` restated verbatim in shape from `Aleph.Obstruction` (see header).
Defect convention matches `EvaluatorGluingDefect.dl`:
`Δ = EG − E1·E2` over `Int`. -/

abbrev Report (X : Type u) (R : Type v) := X → R
abbrev Demand (X : Type u) (Q : Type v) := X → Q

abbrev Factors {X : Type u} {R : Type v} {Q : Type v}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a

/-- Universal zero defect for the full local report implies factorization
via the product decoder. Pointwise zero defect does not. -/
theorem universal_zero_defect_factors {X : Type u}
    (E1 E2 EG : X → Int)
    (h : ∀ x, EG x - E1 x * E2 x = 0) :
    Factors (fun x => (E1 x, E2 x)) EG := by
  refine ⟨fun p => p.1 * p.2, fun x => ?_⟩
  have hx := h x
  show E1 x * E2 x = EG x
  omega

/-- Converse fails: singleton, local verdicts (1,1), global 0, defect −1,
yet the constant-zero decoder factors. Nonzero defect is failure of the
specified product decoder, not of every decoder. -/
theorem singleton_factors_despite_defect :
    Factors (fun _ : Unit => ((1 : Int), (1 : Int))) (fun _ : Unit => (0 : Int)) ∧
    (0 : Int) - 1 * 1 ≠ 0 :=
  ⟨⟨fun _ => 0, fun _ => rfl⟩, by decide⟩

/-! ## 5. Boolean-defect mass equals nonzero count (EGD correspondence)

For `Δᵢ ∈ {-1, 0, 1}`, `Σ|Δᵢ| = #{i : Δᵢ ≠ 0}`. The right side is the
count criterion of `EvaluatorGluingDefect.egd` (`cnt nz`), whose zero
criterion is `egd_zero_iff_all_zdr`; `egd_eq_ngd_add_pgd` and
`egd_eq_length_sub_zdr` decompose the same count. So on Boolean defects
the mass criterion specializes to the existing EGD count; no new LGGR
owner is needed for this case. -/

def mass : List Int → Nat
  | [] => 0
  | d :: l => d.natAbs + mass l

def countNonzero : List Int → Nat
  | [] => 0
  | d :: l => (if d = 0 then 0 else 1) + countNonzero l

theorem mass_eq_countNonzero_of_boolean (l : List Int)
    (h : ∀ d ∈ l, d = -1 ∨ d = 0 ∨ d = 1) :
    mass l = countNonzero l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := h d (List.mem_cons_self)
    have hl : ∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1 :=
      fun x hx => h x (List.mem_cons_of_mem d hx)
    simp only [mass, countNonzero, ih hl]
    rcases hd with rfl | rfl | rfl <;> rfl

/-- Mass zero iff every Boolean defect is zero — the EGD zero criterion
shape, recovered through the count. -/
theorem mass_eq_zero_iff_of_boolean (l : List Int)
    (h : ∀ d ∈ l, d = -1 ∨ d = 0 ∨ d = 1) :
    mass l = 0 ↔ ∀ d ∈ l, d = 0 := by
  rw [mass_eq_countNonzero_of_boolean l h]
  induction l with
  | nil =>
    exact ⟨fun _ d hd => absurd hd (by simp), fun _ => rfl⟩
  | cons d l ih =>
    have hl : ∀ x ∈ l, x = -1 ∨ x = 0 ∨ x = 1 :=
      fun x hx => h x (List.mem_cons_of_mem d hx)
    constructor
    · intro hsum x hx
      have hd0 : d = 0 := by
        by_cases hne : d = 0
        · exact hne
        · simp only [countNonzero, if_neg hne] at hsum
          omega
      have hrest : countNonzero l = 0 := by
        simp only [countNonzero, if_pos hd0] at hsum
        omega
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hd0
      · exact (ih hl).mp hrest x hx'
    · intro hall
      have hd0 : d = 0 := hall d List.mem_cons_self
      have hrest : countNonzero l = 0 :=
        (ih hl).mpr (fun x hx => hall x (List.mem_cons_of_mem d hx))
      simp only [countNonzero, if_pos hd0, hrest]

end Muse003Criterion

#print axioms Muse003Criterion.criterionLE_refl
#print axioms Muse003Criterion.criterionLE_trans
#print axioms Muse003Criterion.infCriterion_le
#print axioms Muse003Criterion.le_infCriterion
#print axioms Muse003Criterion.nested_le
#print axioms Muse003Criterion.prefixCriterion_succ_le
#print axioms Muse003Criterion.infPrefix_iff_eq
#print axioms Muse003Criterion.dyadic_nonattainment
#print axioms Muse003Criterion.universal_zero_defect_factors
#print axioms Muse003Criterion.singleton_factors_despite_defect
#print axioms Muse003Criterion.mass_eq_countNonzero_of_boolean
#print axioms Muse003Criterion.mass_eq_zero_iff_of_boolean
