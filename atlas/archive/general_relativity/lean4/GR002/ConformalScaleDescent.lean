import GR002.ExactRat

/-!
# Conformal-to-Metric `Terms` Descent Across Scale Singularities (Milestone 3: F7, F8, F9)

Self-contained Core Lean 4.33.0 formalization (importing only `GR002.ExactRat`,
zero `Mathlib`, zero `Std`, zero `sorry`, zero `native_decide`) of:
1. **F7 — Intrinsic Conformal-Ratio Quotient & `ExternalScaleTerms`:**
   Quotienting symmetric zero-diagonal `(-, +, +, +)` edge-square tables
   `SqTable d` (`s_e < 0` timelike, `s_e = 0` null, `0 < s_e` spacelike) by
   positive global rescalings `s_e ~ λ s_e` (`0 < λ`), characterizing
   `ConformalEquiv` via causal signs and projective cross-products, defining
   `Terms` (`holdsOn`, `suppliesTerms`) and `ExternalScaleTerms`, and checking
   the `[L, T]` rank-2 vs `[L, M, T]` rank-3 dimensional span obstruction.
2. **F8 — Observer Quotient Descent, `ActiveObstruction`, & Gravitational Descent Dichotomy:**
   `DiffObs`, `ZeroRel`, `ObsQuotient`, `ClassConstant`, `descend_exists_iff`,
   `Stage`, `ActiveObstruction := Retained ∧ ZeroRel ∧ Guarded`, `Refines`,
   the descent dichotomy separating scale-free observables (`causalSignObs`,
   `edgeRatioObs`, `dihedralCosSq4`, `weylAnisotropyRatio4`, `nullFocusingSign`)
   from scale-dependent observables (`properIntervalSq`, `faceAreaSq16`,
   `volume4GramDet`, `clockTickSq`, `discreteKretschmann`), and obstruction
   discharge via non-null `ExternalScaleTerms` calibration (`calibratedObs`).
3. **F9 — Discrete Kasner `s_e → 0⁺` Pinch Continuation:**
   Constructive `(-, +, +, +)` anisotropic 4-simplex `kasnerAnisoBase` with
   `det4 (gramMat4 kasnerAnisoBase) = -16`, pinch family `kasnerPinch n`
   (`u = 1/(n+1)`), constant quotient class `pi (kasnerPinch n) = pi kasnerAnisoBase`,
   metric degeneration (`s_e → 0`, `det4 G → 0`), Kretschmann blowup
   (`(64/27) * (n+1)^4 → +∞`), and `ActiveObstruction` discharge under a single
   non-null external scale term.

Does **not** depend on ambient `ℝ^{1,3}` coordinates or continuous manifolds.
All statements are scoped to finite `SqTable d` complexes over `GR002.ExactRat.Q`.
AuthorityEffect: None.
-/

set_option autoImplicit false

namespace GR002.ConformalScaleDescent

open GR002.ExactRat

/-! ## Decidability Infrastructure for Finite `Q` Vectors and Matrices -/

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

/-! ## Part 1: Constructive `Q` Scaling & Archimedean Helpers -/

def natQ (n : Nat) : Q := Q.ofInt (n : Int)

theorem natQ_succ_pos (n : Nat) : (0 : Q) < natQ (n + 1) := by
  change (0 : Int) * 1 < ((n + 1 : Nat) : Int) * 1
  omega

theorem one_le_natQ_succ (n : Nat) : (1 : Q) ≤ natQ (n + 1) := by
  change (1 : Int) * 1 ≤ ((n + 1 : Nat) : Int) * 1
  omega

theorem q_two_ne_zero : (2 : Q) ≠ 0 := by decide

theorem q_mul_left_cancel {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [Q.mul_sub, h, Q.sub_self]
  rcases Q.mul_eq_zero.mp hsub with ha0 | hbc
  · exact absurd ha0 ha
  · exact Q.eq_of_sub_eq_zero hbc

theorem q_inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro hinv
  have h1 : a * a⁻¹ = 1 := Q.mul_inv_cancel a ha
  rw [hinv, Q.mul_zero] at h1
  exact (by decide : (0 : Q) ≠ 1) h1

theorem q_inv_inv_eq {a : Q} (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  have h1 : a * a⁻¹ = 1 := Q.mul_inv_cancel a ha
  have hinv_ne : a⁻¹ ≠ 0 := q_inv_ne_zero ha
  rw [← Q.one_mul (a⁻¹⁻¹), ← h1, Q.mul_assoc, Q.mul_inv_cancel (a⁻¹) hinv_ne, Q.mul_one]

theorem q_mul_div_mul_cancel {c a b : Q} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [Q.div_eq_iff (Q.mul_ne_zero hc hb)]
  calc c * a
    _ = c * ((a / b) * b) := by rw [Q.div_mul_cancel hb]
    _ = (a / b) * (c * b) := by rat_ring

theorem q_mul_pos_iff_of_pos {c x : Q} (hc : 0 < c) : 0 < c * x ↔ 0 < x := by
  constructor
  · intro hcx
    by_cases hx : 0 < x
    · exact hx
    · have hle : x ≤ 0 := Q.le_of_not_lt hx
      have hmul : c * x ≤ 0 := by
        have h1 := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt hc)
        rwa [Q.mul_zero] at h1
      exact absurd hcx (Q.not_lt_of_le hmul)
  · intro hx
    exact Q.mul_pos hc hx

theorem q_mul_neg_iff_of_pos {c x : Q} (hc : 0 < c) : c * x < 0 ↔ x < 0 := by
  constructor
  · intro hcx
    by_cases hx : x < 0
    · exact hx
    · have hge : 0 ≤ x := Q.le_of_not_lt hx
      have hmul : 0 ≤ c * x := Q.mul_nonneg (Q.le_of_lt hc) hge
      exact absurd hcx (Q.not_lt_of_le hmul)
  · intro hx
    have hnx : 0 < -x := by
      have h1 := (Q.lt_iff_sub_pos x 0).mp hx
      have h2 : (0 : Q) - x = -x := by rat_ring
      rwa [h2] at h1
    have hprod : 0 < c * (-x) := Q.mul_pos hc hnx
    have h3 : (0 : Q) - c * x = c * (-x) := by rat_ring
    exact (Q.lt_iff_sub_pos (c * x) 0).mpr (by rw [h3]; exact hprod)

theorem q_mul_eq_zero_iff_of_pos {c x : Q} (hc : 0 < c) : c * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Q.mul_eq_zero.mp h with hc0 | hx0
    · exact absurd hc0 (Q.ne_of_gt hc)
    · exact hx0
  · intro hx
    rw [hx, Q.mul_zero]

theorem q_mul_lt_mul_left_iff_of_pos {c x y : Q} (hc : 0 < c) : c * x < c * y ↔ x < y := by
  rw [Q.lt_iff_sub_pos (c * x) (c * y), Q.lt_iff_sub_pos x y, ← Q.mul_sub]
  exact q_mul_pos_iff_of_pos hc

theorem q_div_pos_of_same_sign {a b : Q} (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    0 < a / b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Q.div_pos ha hb
  · have hna : 0 < -a := by
      have hp := (Q.lt_iff_sub_pos a 0).mp ha
      have hsub : (0 : Q) - a = -a := by rat_ring
      rwa [hsub] at hp
    have hnb : 0 < -b := by
      have hp := (Q.lt_iff_sub_pos b 0).mp hb
      have hsub : (0 : Q) - b = -b := by rat_ring
      rwa [hsub] at hp
    have heq : a / b = (-a) / (-b) := by
      have hb0 : b ≠ 0 := fun h0 => by rw [h0] at hb; exact Q.lt_irrefl 0 hb
      have hnb0 : -b ≠ 0 := Q.ne_of_gt hnb
      symm
      rw [Q.div_eq_iff hnb0]
      have hmul : (a / b) * (-b) = -((a / b) * b) := by rat_ring
      rw [hmul, Q.div_mul_cancel hb0]
    rw [heq]
    exact Q.div_pos hna hnb

theorem q_archimedean_nat (M : Q) : ∃ n : Nat, M < natQ (n + 1) := by
  induction M using Quotient.ind with
  | _ a =>
    refine ⟨a.num.natAbs, ?_⟩
    change a.num * 1 < ((a.num.natAbs + 1 : Nat) : Int) * a.den
    have hd : 1 ≤ a.den := a.den_pos
    have hna : a.num ≤ ((a.num.natAbs + 1 : Nat) : Int) - 1 := by omega
    have hnn : (0 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hd hnn
    rw [Int.mul_one] at hmul
    omega

theorem q_inv_nat_lt {eps : Q} (heps : 0 < eps) : ∃ n : Nat, (1 : Q) / natQ (n + 1) < eps := by
  induction eps using Quotient.ind with
  | _ a =>
    change 0 * a.den < a.num * 1 at heps
    have hnum : 1 ≤ a.num := by omega
    refine ⟨a.den.natAbs, ?_⟩
    have hnat_pos : (0 : Q) < natQ (a.den.natAbs + 1) := natQ_succ_pos a.den.natAbs
    have hinv_eq : (1 : Q) / natQ (a.den.natAbs + 1) < Q.mk a ↔
        (1 : Q) < Q.mk a * natQ (a.den.natAbs + 1) := by
      have hmul_pos := q_mul_lt_mul_left_iff_of_pos hnat_pos
        (x := (1 : Q) / natQ (a.den.natAbs + 1)) (y := Q.mk a)
      have hlhs : natQ (a.den.natAbs + 1) * ((1 : Q) / natQ (a.den.natAbs + 1)) = 1 :=
        Q.mul_div_cancel (Q.ne_of_gt hnat_pos)
      have hrhs : natQ (a.den.natAbs + 1) * Q.mk a = Q.mk a * natQ (a.den.natAbs + 1) :=
        Q.mul_comm _ _
      rw [hlhs, hrhs] at hmul_pos
      exact hmul_pos.symm
    rw [hinv_eq]
    change (1 : Int) * (a.den * 1) < (a.num * ((a.den.natAbs + 1 : Nat) : Int)) * 1
    have hbound : a.den + 1 ≤ a.num * ((a.den.natAbs + 1 : Nat) : Int) := by
      have hnonneg : (0 : Int) ≤ ((a.den.natAbs + 1 : Nat) : Int) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hnum hnonneg
      rw [Int.one_mul] at hm
      omega
    omega

/-! ## Part 2: General Observer Quotient Descent & `ActiveObstruction` (F8 Foundation) -/

/-- Observer difference interface `delta : X → X → R` with a reflexive,
symmetric, transitive zero-difference predicate `Zero`. -/
structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ x y, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ x y z, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

def ZeroRel {X R : Type} (O : DiffObs X R) (x y : X) : Prop :=
  O.Zero (O.delta x y)

theorem zeroRel_equivalence {X R : Type} (O : DiffObs X R) : Equivalence (ZeroRel O) where
  refl := O.zero_refl
  symm := @O.zero_symm
  trans := @O.zero_trans

def obsSetoid {X R : Type} (O : DiffObs X R) : Setoid X where
  r := ZeroRel O
  iseqv := zeroRel_equivalence O

def ObsQuotient {X R : Type} (O : DiffObs X R) : Type :=
  Quotient (obsSetoid O)

def ObsQuotient.mk {X R : Type} (O : DiffObs X R) (x : X) : ObsQuotient O :=
  Quotient.mk (obsSetoid O) x

theorem obsQuotient_eq_of_zero {X R : Type} (O : DiffObs X R) {x y : X}
    (h : ZeroRel O x y) : ObsQuotient.mk O x = ObsQuotient.mk O y :=
  Quotient.sound h

theorem obsQuotient_exact {X R : Type} (O : DiffObs X R) {x y : X}
    (h : ObsQuotient.mk O x = ObsQuotient.mk O y) : ZeroRel O x y :=
  Quotient.exact h

theorem obsQuotient_mk_eq_iff {X R : Type} (O : DiffObs X R) (x y : X) :
    ObsQuotient.mk O x = ObsQuotient.mk O y ↔ ZeroRel O x y :=
  ⟨obsQuotient_exact O, obsQuotient_eq_of_zero O⟩

theorem obsQuotient_mk_surjective {X R : Type} (O : DiffObs X R) (q : ObsQuotient O) :
    ∃ x, ObsQuotient.mk O x = q :=
  Quotient.inductionOn q fun x => ⟨x, rfl⟩

def ClassConstant {X R Y : Type} (O : DiffObs X R) (q : X → Y) : Prop :=
  ∀ x y, ZeroRel O x y → q x = q y

def descend {X R Y : Type} (O : DiffObs X R) (q : X → Y)
    (hq : ClassConstant O q) : ObsQuotient O → Y :=
  Quotient.lift q hq

theorem descend_mk {X R Y : Type} (O : DiffObs X R) (q : X → Y)
    (hq : ClassConstant O q) (x : X) :
    descend O q hq (ObsQuotient.mk O x) = q x := rfl

theorem descend_exists_iff {X R Y : Type} (O : DiffObs X R) (q : X → Y) :
    (∃ qbar : ObsQuotient O → Y, ∀ x, qbar (ObsQuotient.mk O x) = q x) ↔
      ClassConstant O q := by
  constructor
  · rintro ⟨qbar, hqbar⟩ x y hxy
    calc q x
      _ = qbar (ObsQuotient.mk O x) := (hqbar x).symm
      _ = qbar (ObsQuotient.mk O y) := by rw [obsQuotient_eq_of_zero O hxy]
      _ = q y := hqbar y
  · intro hq
    exact ⟨descend O q hq, fun _ => rfl⟩

theorem descend_unique {X R Y : Type} (O : DiffObs X R) (q : X → Y)
    (F G : ObsQuotient O → Y)
    (hF : ∀ x, F (ObsQuotient.mk O x) = q x)
    (hG : ∀ x, G (ObsQuotient.mk O x) = q x) : F = G :=
  funext fun c => Quotient.inductionOn c fun x => (hF x).trans (hG x).symm

theorem descend_blocked_of_witness {X R Y : Type} (O : DiffObs X R) (q : X → Y)
    {x y : X} (hxy : ZeroRel O x y) (hne : q x ≠ q y) :
    ¬ ∃ qbar : ObsQuotient O → Y, ∀ z, qbar (ObsQuotient.mk O z) = q z :=
  fun h => hne ((descend_exists_iff O q).mp h x y hxy)

def Refines {X R₁ R₂ : Type} (O₂ : DiffObs X R₂) (O₁ : DiffObs X R₁) : Prop :=
  ∀ x y, ZeroRel O₂ x y → ZeroRel O₁ x y

/-- Three-predicate obstruction stage: `retained` (transported to quotient),
`ZeroRel` (quotient-indistinguishable), and `guarded` (distinguished by target). -/
structure Stage (X R : Type) where
  retained : X → X → Prop
  guarded : X → X → Prop
  obs : DiffObs X R

def Retained {X R : Type} (S : Stage X R) (x y : X) : Prop := S.retained x y
def Guarded {X R : Type} (S : Stage X R) (x y : X) : Prop := S.guarded x y

def ActiveObstruction {X R : Type} (S : Stage X R) (x y : X) : Prop :=
  Retained S x y ∧ ZeroRel S.obs x y ∧ Guarded S x y

theorem no_guard_no_obstruction {X R : Type} (S : Stage X R) (x y : X)
    (h : ¬ Guarded S x y) : ¬ ActiveObstruction S x y :=
  fun ha => h ha.2.2

theorem unretained_not_active {X R : Type} (S : Stage X R) (x y : X)
    (h : ¬ Retained S x y) : ¬ ActiveObstruction S x y :=
  fun ha => h ha.1

theorem distinguished_not_active {X R : Type} (S : Stage X R) (x y : X)
    (h : ¬ ZeroRel S.obs x y) : ¬ ActiveObstruction S x y :=
  fun ha => h ha.2.1

def obsStage {X R Y : Type} (O : DiffObs X R) (q : X → Y) : Stage X R where
  retained := fun _ _ => True
  guarded := fun x y => q x ≠ q y
  obs := O

theorem classConstant_iff_no_activeObstruction {X R Y : Type} (O : DiffObs X R) (q : X → Y) :
    ClassConstant O q ↔ ∀ x y, ¬ ActiveObstruction (obsStage O q) x y := by
  constructor
  · intro hc x y ⟨_, hzero, hne⟩
    exact hne (hc x y hzero)
  · intro hno x y hzero
    by_cases heq : q x = q y
    · exact heq
    · exact absurd ⟨trivial, hzero, heq⟩ (hno x y)

theorem descend_blocked_of_activeObstruction {X R Y : Type} (O : DiffObs X R) (q : X → Y)
    {x y : X} (h : ActiveObstruction (obsStage O q) x y) :
    ¬ ∃ qbar : ObsQuotient O → Y, ∀ z, qbar (ObsQuotient.mk O z) = q z :=
  descend_blocked_of_witness O q h.2.1 h.2.2

/-! ## Part 3: `Terms`, `ExternalScaleTerms`, and Dimensional Span Rank (F7) -/

inductive TermId where
  | conformalRatio
  | causalConeOrder
  | externalRuler
  | externalClock
  | externalMass
  deriving DecidableEq, Repr

structure Terms where
  holdsOn : List TermId
  deriving DecidableEq, Repr

def suppliesTerms (provider required : Terms) : Prop :=
  ∀ t ∈ required.holdsOn, t ∈ provider.holdsOn

def suppliesTermsB (provider required : Terms) : Bool :=
  required.holdsOn.all (fun t => provider.holdsOn.contains t)

theorem suppliesTermsB_eq_true_iff (provider required : Terms) :
    suppliesTermsB provider required = true ↔ suppliesTerms provider required := by
  dsimp [suppliesTermsB, suppliesTerms]
  induction required.holdsOn with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.mem_cons, List.contains_iff_mem]
    constructor
    · rintro ⟨hx, hxs⟩ t (rfl | ht)
      · exact hx
      · exact ih.mp hxs t ht
    · intro h
      exact ⟨h x (Or.inl rfl), ih.mpr (fun t ht => h t (Or.inr ht))⟩

def conformalTerms : Terms := ⟨[.conformalRatio, .causalConeOrder]⟩
def metricTerms : Terms := ⟨[.conformalRatio, .causalConeOrder, .externalRuler]⟩
def clockMetricTerms : Terms :=
  ⟨[.conformalRatio, .causalConeOrder, .externalRuler, .externalClock]⟩
def clockMassTerms : Terms :=
  ⟨[.conformalRatio, .causalConeOrder, .externalRuler, .externalClock, .externalMass]⟩

structure ExternalScaleTerms (d : Nat) where
  refI : Fin (d + 1)
  refJ : Fin (d + 1)
  refValue : Q
  refValue_ne_zero : refValue ≠ 0
  clockScale : Q
  clockScale_pos : 0 < clockScale
  massScale : Option Q
  massScale_pos : ∀ m, massScale = some m → 0 < m

def ExternalScaleTerms.providedTerms {d : Nat} (ext : ExternalScaleTerms d) : Terms :=
  if ext.massScale.isSome then clockMassTerms else clockMetricTerms

theorem conformalTerms_not_supplies_metricTerms :
    ¬ suppliesTerms conformalTerms metricTerms := by
  intro h
  have hb := (suppliesTermsB_eq_true_iff conformalTerms metricTerms).mpr h
  have hfalse : suppliesTermsB conformalTerms metricTerms = false := by decide
  rw [hb] at hfalse
  cases hfalse

theorem externalScale_supplies_metricTerms {d : Nat} (ext : ExternalScaleTerms d) :
    suppliesTerms ext.providedTerms metricTerms := by
  dsimp [ExternalScaleTerms.providedTerms]
  cases ext.massScale with
  | none =>
    exact (suppliesTermsB_eq_true_iff clockMetricTerms metricTerms).mp (by decide)
  | some _ =>
    exact (suppliesTermsB_eq_true_iff clockMassTerms metricTerms).mp (by decide)

theorem externalScale_with_mass_supplies_clockMassTerms {d : Nat}
    (ext : ExternalScaleTerms d) (hm : ext.massScale.isSome = true) :
    suppliesTerms ext.providedTerms clockMassTerms := by
  dsimp [ExternalScaleTerms.providedTerms]
  rw [hm]
  exact (suppliesTermsB_eq_true_iff clockMassTerms clockMassTerms).mp (by decide)

/-- Dimensional exponent triple `(L, M, T)` in `ℤ³`. -/
abbrev DimExp := Int × Int × Int

def dimLength : DimExp := (1, 0, 0)
def dimMass : DimExp := (0, 1, 0)
def dimTime : DimExp := (0, 0, 1)
def dimVelocity : DimExp := (1, 0, -1)
def dimAction : DimExp := (2, 1, -1)
def dimGravity : DimExp := (3, -1, -2)

theorem dim_LT_cannot_span_action_or_gravity :
    (¬ ∃ a b : Int, (a, 0, b) = dimAction) ∧
    (¬ ∃ a b : Int, (a, 0, b) = dimGravity) := by
  constructor
  · rintro ⟨a, b, h⟩
    have hm := congrArg (fun x : DimExp => x.2.1) h
    dsimp [dimAction] at hm
    omega
  · rintro ⟨a, b, h⟩
    have hm := congrArg (fun x : DimExp => x.2.1) h
    dsimp [dimGravity] at hm
    omega

theorem dim_LMT_spans_all (v : DimExp) :
    ∃ a b c : Int, (a, b, c) = v :=
  ⟨v.1, v.2.1, v.2.2, rfl⟩

/-! ## Part 4: Intrinsic Edge-Square Table & `ConformalQuotient` (F7) -/

/-- Symmetric zero-diagonal rational squared-interval table on `d + 1` vertices
using `(-, +, +, +)` signature (`s_e < 0` timelike, `s_e = 0` null, `0 < s_e` spacelike). -/
structure SqTable (d : Nat) where
  s : Fin (d + 1) → Fin (d + 1) → Q
  symm : ∀ i j, s i j = s j i
  diag : ∀ i, s i i = 0

theorem SqTable.ext {d : Nat} {T₁ T₂ : SqTable d}
    (h : ∀ i j, T₁.s i j = T₂.s i j) : T₁ = T₂ := by
  cases T₁; cases T₂
  congr
  funext i j
  exact h i j

/-- Causal sign in `(-, +, +, +)` signature. -/
inductive CausalSign where
  | timelike
  | null
  | spacelike
  deriving DecidableEq, Repr

def causalSign (x : Q) : CausalSign :=
  if x < 0 then .timelike
  else if x = 0 then .null
  else .spacelike

def rescaleTable {d : Nat} (lam : Q) (T : SqTable d) : SqTable d where
  s i j := lam * T.s i j
  symm i j := by rw [T.symm i j]
  diag i := by rw [T.diag i, Q.mul_zero]

def ConformalEquiv {d : Nat} (T₁ T₂ : SqTable d) : Prop :=
  ∃ lam : Q, 0 < lam ∧ ∀ i j, T₂.s i j = lam * T₁.s i j

theorem conformalEquiv_refl {d : Nat} (T : SqTable d) : ConformalEquiv T T :=
  ⟨1, by decide, fun i j => (Q.one_mul (T.s i j)).symm⟩

theorem conformalEquiv_symm {d : Nat} {T₁ T₂ : SqTable d}
    (h : ConformalEquiv T₁ T₂) : ConformalEquiv T₂ T₁ := by
  rcases h with ⟨lam, hlam, hs⟩
  refine ⟨lam⁻¹, Q.inv_pos.mpr hlam, fun i j => ?_⟩
  rw [hs i j, ← Q.mul_assoc, Q.inv_mul_cancel lam (Q.ne_of_gt hlam), Q.one_mul]

theorem conformalEquiv_trans {d : Nat} {T₁ T₂ T₃ : SqTable d}
    (h12 : ConformalEquiv T₁ T₂) (h23 : ConformalEquiv T₂ T₃) : ConformalEquiv T₁ T₃ := by
  rcases h12 with ⟨l1, hl1, hs12⟩
  rcases h23 with ⟨l2, hl2, hs23⟩
  refine ⟨l2 * l1, Q.mul_pos hl2 hl1, fun i j => ?_⟩
  rw [hs23 i j, hs12 i j, Q.mul_assoc]

theorem conformalEquiv_equivalence (d : Nat) : Equivalence (@ConformalEquiv d) where
  refl := conformalEquiv_refl
  symm := conformalEquiv_symm
  trans := conformalEquiv_trans

def conformalObs (d : Nat) : DiffObs (SqTable d) (SqTable d × SqTable d) where
  delta T₁ T₂ := (T₁, T₂)
  Zero p := ConformalEquiv p.1 p.2
  zero_refl := conformalEquiv_refl
  zero_symm _ _ h := conformalEquiv_symm h
  zero_trans _ _ _ h12 h23 := conformalEquiv_trans h12 h23

abbrev ConformalQuotient (d : Nat) : Type := ObsQuotient (conformalObs d)

def pi {d : Nat} (T : SqTable d) : ConformalQuotient d :=
  ObsQuotient.mk (conformalObs d) T

theorem pi_eq_iff {d : Nat} (T₁ T₂ : SqTable d) :
    pi T₁ = pi T₂ ↔ ConformalEquiv T₁ T₂ :=
  obsQuotient_mk_eq_iff (conformalObs d) T₁ T₂

theorem causalSign_rescale {lam : Q} (hlam : 0 < lam) (x : Q) :
    causalSign (lam * x) = causalSign x := by
  dsimp [causalSign]
  by_cases hneg : x < 0
  · have h1 : lam * x < 0 := (q_mul_neg_iff_of_pos hlam).mpr hneg
    rw [if_pos h1, if_pos hneg]
  · have h1 : ¬ lam * x < 0 := fun hl => hneg ((q_mul_neg_iff_of_pos hlam).mp hl)
    rw [if_neg h1, if_neg hneg]
    by_cases hz : x = 0
    · have h2 : lam * x = 0 := (q_mul_eq_zero_iff_of_pos hlam).mpr hz
      rw [if_pos h2, if_pos hz]
    · have h2 : lam * x ≠ 0 := fun hl => hz ((q_mul_eq_zero_iff_of_pos hlam).mp hl)
      rw [if_neg h2, if_neg hz]

private theorem causalSign_timelike_iff {x : Q} : causalSign x = .timelike ↔ x < 0 := by
  dsimp [causalSign]
  by_cases hneg : x < 0
  · rw [if_pos hneg]; exact ⟨fun _ => hneg, fun _ => rfl⟩
  · rw [if_neg hneg]
    by_cases hz : x = 0
    · rw [if_pos hz]; exact ⟨fun hc => CausalSign.noConfusion hc, fun hlt => absurd hlt hneg⟩
    · rw [if_neg hz]; exact ⟨fun hc => CausalSign.noConfusion hc, fun hlt => absurd hlt hneg⟩

private theorem causalSign_null_iff {x : Q} : causalSign x = .null ↔ x = 0 := by
  dsimp [causalSign]
  by_cases hneg : x < 0
  · rw [if_pos hneg]
    exact ⟨fun hc => CausalSign.noConfusion hc,
      fun heq => by rw [heq] at hneg; exact absurd hneg (Q.lt_irrefl 0)⟩
  · rw [if_neg hneg]
    by_cases hz : x = 0
    · rw [if_pos hz]; exact ⟨fun _ => hz, fun _ => rfl⟩
    · rw [if_neg hz]; exact ⟨fun hc => CausalSign.noConfusion hc, fun heq => absurd heq hz⟩

private theorem causalSign_spacelike_iff {x : Q} : causalSign x = .spacelike ↔ 0 < x := by
  dsimp [causalSign]
  by_cases hneg : x < 0
  · rw [if_pos hneg]
    exact ⟨fun hc => CausalSign.noConfusion hc,
      fun hpos => absurd (Q.lt_trans hpos hneg) (Q.lt_irrefl 0)⟩
  · rw [if_neg hneg]
    by_cases hz : x = 0
    · rw [if_pos hz]
      exact ⟨fun hc => CausalSign.noConfusion hc,
        fun hpos => by rw [hz] at hpos; exact absurd hpos (Q.lt_irrefl 0)⟩
    · rw [if_neg hz]
      have hpos : 0 < x := Q.pos_of_nonneg_of_ne_zero (Q.le_of_not_lt hneg) hz
      exact ⟨fun _ => hpos, fun _ => rfl⟩

private theorem findNonzeroEdge {d : Nat} (T : SqTable d) :
    (∃ p : Fin (d + 1) × Fin (d + 1), T.s p.1 p.2 ≠ 0) ∨
      (∀ i j, T.s i j = 0) := by
  by_cases hall : ∀ i : Fin (d + 1), ∀ j : Fin (d + 1), T.s i j = 0
  · exact Or.inr hall
  · left
    have hnot : ∃ i : Fin (d + 1), ¬ ∀ j : Fin (d + 1), T.s i j = 0 := by
      by_cases hex : ∃ i : Fin (d + 1), ¬ ∀ j : Fin (d + 1), T.s i j = 0
      · exact hex
      · exfalso
        apply hall
        intro i j
        by_cases hij : T.s i j = 0
        · exact hij
        · exfalso
          apply hex
          exact ⟨i, fun h => hij (h j)⟩
    rcases hnot with ⟨i, hi⟩
    have hexj : ∃ j : Fin (d + 1), T.s i j ≠ 0 := by
      by_cases h : ∃ j : Fin (d + 1), T.s i j ≠ 0
      · exact h
      · exfalso
        apply hi
        intro j
        by_cases hij : T.s i j = 0
        · exact hij
        · exfalso; exact h ⟨j, hij⟩
    rcases hexj with ⟨j, hij⟩
    exact ⟨(i, j), hij⟩

theorem conformalEquiv_iff_sign_and_crossRatio {d : Nat} (T₁ T₂ : SqTable d) :
    ConformalEquiv T₁ T₂ ↔
      (∀ i j, causalSign (T₁.s i j) = causalSign (T₂.s i j)) ∧
      (∀ i j k l, T₁.s i j * T₂.s k l = T₂.s i j * T₁.s k l) := by
  constructor
  · rintro ⟨lam, hlam, hs⟩
    refine ⟨fun i j => ?_, fun i j k l => ?_⟩
    · rw [hs i j, causalSign_rescale hlam]
    · rw [hs i j, hs k l]
      rat_ring
  · rintro ⟨hsign, hcross⟩
    rcases findNonzeroEdge T₁ with ⟨⟨i₀, j₀⟩, hnz⟩ | hall0
    · let lam : Q := T₂.s i₀ j₀ / T₁.s i₀ j₀
      have hpos_lam : 0 < lam := by
        apply q_div_pos_of_same_sign
        have hs := hsign i₀ j₀
        by_cases hneg : T₁.s i₀ j₀ < 0
        · right
          have hs1 : causalSign (T₁.s i₀ j₀) = .timelike := causalSign_timelike_iff.mpr hneg
          have hs2 : causalSign (T₂.s i₀ j₀) = .timelike := hs.symm.trans hs1
          exact ⟨causalSign_timelike_iff.mp hs2, hneg⟩
        · left
          have hpos1 : 0 < T₁.s i₀ j₀ := Q.pos_of_nonneg_of_ne_zero (Q.le_of_not_lt hneg) hnz
          have hs1 : causalSign (T₁.s i₀ j₀) = .spacelike := causalSign_spacelike_iff.mpr hpos1
          have hs2 : causalSign (T₂.s i₀ j₀) = .spacelike := hs.symm.trans hs1
          exact ⟨causalSign_spacelike_iff.mp hs2, hpos1⟩
      refine ⟨lam, hpos_lam, fun i j => ?_⟩
      have hc := hcross i₀ j₀ i j
      apply q_mul_left_cancel hnz
      dsimp [lam]
      calc T₁.s i₀ j₀ * T₂.s i j
        _ = T₂.s i₀ j₀ * T₁.s i j := hc
        _ = (T₁.s i₀ j₀ * (T₂.s i₀ j₀ / T₁.s i₀ j₀)) * T₁.s i j := by
              rw [Q.mul_div_cancel hnz]
        _ = T₁.s i₀ j₀ * ((T₂.s i₀ j₀ / T₁.s i₀ j₀) * T₁.s i j) := by
              rw [Q.mul_assoc]
    · refine ⟨1, by decide, fun i j => ?_⟩
      have h1z : T₁.s i j = 0 := hall0 i j
      have hcs : causalSign (T₂.s i j) = .null := by
        rw [← hsign i j, causalSign_null_iff.mpr h1z]
      have h2z : T₂.s i j = 0 := causalSign_null_iff.mp hcs
      rw [h1z, h2z, Q.mul_zero]

/-! ## Part 5: Discrete 4D Geometry, Gravitational Descent Dichotomy & Calibration (F8) -/

def gramMat4 (T : SqTable 4) : Mat 4 4 :=
  fun i j => (T.s 0 i.succ + T.s 0 j.succ - T.s i.succ j.succ) / 2

def det3 (a b c d e f g h i : Q) : Q :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def succAbove4 (p : Fin 4) (k : Fin 3) : Fin 4 :=
  if k.1 < p.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩

def submat3 (M : Mat 4 4) (r c : Fin 4) : Mat 3 3 :=
  fun i j => M (succAbove4 r i) (succAbove4 c j)

def negOnePow (k : Nat) : Q :=
  if k % 2 = 0 then 1 else -1

def cofactor4 (M : Mat 4 4) (r c : Fin 4) : Q :=
  let S := submat3 M r c
  negOnePow (r.1 + c.1) *
    det3 (S 0 0) (S 0 1) (S 0 2) (S 1 0) (S 1 1) (S 1 2) (S 2 0) (S 2 1) (S 2 2)

def adj4 (M : Mat 4 4) : Mat 4 4 :=
  fun i j => cofactor4 M j i

def baryGram4 (A : Mat 4 4) : Mat 5 5 :=
  fun i j =>
    Fin.cases
      (Fin.cases (sumFin (fun a => sumFin (fun b => A a b)))
        (fun j' => -sumFin (fun a => A a j')) j)
      (fun i' => Fin.cases (-sumFin (fun b => A i' b))
        (fun j' => A i' j') j)
      i

def heron16 (a b c : Q) : Q :=
  2 * a * b + 2 * b * c + 2 * c * a - a * a - b * b - c * c

def faceAreaSq16 {d : Nat} (T : SqTable d) (a b c : Fin (d + 1)) : Q :=
  heron16 (T.s a b) (T.s a c) (T.s b c)

theorem gramMat4_rescale (lam : Q) (T : SqTable 4) :
    gramMat4 (rescaleTable lam T) = matSmul lam (gramMat4 T) := by
  funext i j
  dsimp [gramMat4, rescaleTable, matSmul]
  rw [Q.div_def, Q.div_def]
  rat_ring

theorem det3_smul (c a b c' d e f g h i : Q) :
    det3 (c * a) (c * b) (c * c') (c * d) (c * e) (c * f) (c * g) (c * h) (c * i) =
      (c * c * c) * det3 a b c' d e f g h i := by
  have h2 : ∀ x y : Q, (c * x) * (c * y) = (c * c) * (x * y) := fun x y => by rat_ring
  have h3 : ∀ x y : Q, (c * x) * ((c * c) * y) = (c * c * c) * (x * y) := fun x y => by rat_ring
  dsimp [det3]
  rw [h2 e i, h2 f h, h2 d i, h2 f g, h2 d h, h2 e g]
  rw [← Q.mul_sub (c * c), ← Q.mul_sub (c * c), ← Q.mul_sub (c * c)]
  rw [h3 a, h3 b, h3 c']
  rw [← Q.mul_sub (c * c * c), ← Q.mul_add (c * c * c)]

theorem det4_eq_det3 (M : Mat 4 4) :
    det4 M =
      M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
      M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
      M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
      M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2) :=
  rfl

theorem det4_matSmul (c : Q) (M : Mat 4 4) :
    det4 (matSmul c M) = (c * c * c * c) * det4 M := by
  have h4 : ∀ x y : Q, (c * x) * ((c * c * c) * y) = (c * c * c * c) * (x * y) :=
    fun x y => by rat_ring
  rw [det4_eq_det3, det4_eq_det3]
  dsimp [matSmul]
  rw [det3_smul, det3_smul, det3_smul, det3_smul]
  rw [h4, h4, h4, h4]
  rw [← Q.mul_sub (c * c * c * c), ← Q.mul_add (c * c * c * c), ← Q.mul_sub (c * c * c * c)]

theorem adj4_matSmul (c : Q) (M : Mat 4 4) :
    adj4 (matSmul c M) = matSmul (c * c * c) (adj4 M) := by
  funext i j
  dsimp [adj4, cofactor4, submat3, matSmul]
  rw [det3_smul]
  exact Q.mul_left_comm (negOnePow (j.1 + i.1)) (c * c * c) _

theorem baryGram4_matSmul (c : Q) (A : Mat 4 4) :
    baryGram4 (matSmul c A) = matSmul c (baryGram4 A) := by
  refine funext fun i => funext fun j => ?_
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · dsimp [baryGram4, matSmul]
    calc sumFin (fun a => sumFin (fun b => c * A a b))
      _ = sumFin (fun a => c * sumFin (fun b => A a b)) := by
            congr 1; funext a; rw [sumFin_const_mul]
      _ = c * sumFin (fun a => sumFin (fun b => A a b)) := by
            rw [sumFin_const_mul]
  · intro j'
    dsimp [baryGram4, matSmul]
    rw [sumFin_const_mul, Q.mul_neg]
  · intro i'
    dsimp [baryGram4, matSmul]
    rw [sumFin_const_mul, Q.mul_neg]
  · intro i' j'
    rfl

theorem faceAreaSq16_rescale {d : Nat} (lam : Q) (T : SqTable d) (a b c : Fin (d + 1)) :
    faceAreaSq16 (rescaleTable lam T) a b c = (lam * lam) * faceAreaSq16 T a b c := by
  dsimp [faceAreaSq16, heron16, rescaleTable]
  rat_ring

/-! ### Class 1: Scale-Free Observables -/

def causalSignObs {d : Nat} (i j : Fin (d + 1)) (T : SqTable d) : CausalSign :=
  causalSign (T.s i j)

def causalConeObs {d : Nat} (i j : Fin (d + 1)) (T : SqTable d) : Bool :=
  decide (T.s i j ≤ 0)

def edgeRatioObs {d : Nat} (i j k l : Fin (d + 1)) (T : SqTable d) : Option Q :=
  if T.s k l = 0 then none else some (T.s i j / T.s k l)

def dihedralCosSq4 (a b : Fin 5) (T : SqTable 4) : Option Q :=
  let B := baryGram4 (adj4 (gramMat4 T))
  if B a a * B b b = 0 then none else some ((B a b * B a b) / (B a a * B b b))

def weylAnisotropyRatio4 (T : SqTable 4) : Option Q :=
  let a1 := T.s 0 2
  let a2 := T.s 0 3
  let a3 := T.s 0 4
  let den := a1 * a1 + a2 * a2 + a3 * a3
  if den = 0 then none
  else
    let num := (a1 - a2) * (a1 - a2) + (a2 - a3) * (a2 - a3) + (a3 - a1) * (a3 - a1)
    some (num / den)

inductive FocusSign where
  | focusing
  | stationary
  | defocusing
  deriving DecidableEq, Repr

def nullFocusingSign {d : Nat} (a₁ b₁ c₁ a₂ b₂ c₂ : Fin (d + 1)) (T : SqTable d) : FocusSign :=
  let f1 := faceAreaSq16 T a₁ b₁ c₁
  let f2 := faceAreaSq16 T a₂ b₂ c₂
  if f2 < f1 then .focusing
  else if f2 = f1 then .stationary
  else .defocusing

/-! ### Class 2: Scale-Dependent Observables -/

def properIntervalSq {d : Nat} (i j : Fin (d + 1)) (T : SqTable d) : Q :=
  T.s i j

def volume4GramDet (T : SqTable 4) : Q :=
  det4 (gramMat4 T)

def clockTickSq {d : Nat} (i j : Fin (d + 1)) (T : SqTable d) : Q :=
  qabs (T.s i j)

def discreteKretschmann (K_num : Q) (T : SqTable 4) : Option Q :=
  if T.s 0 1 = 0 then none else some (K_num / (T.s 0 1 * T.s 0 1))

/-! ### ClassConstant Proofs for Scale-Free Observables -/

private theorem eq_rescaleTable_of_conformal {d : Nat} {T₁ T₂ : SqTable d} {lam : Q}
    (hs : ∀ i j, T₂.s i j = lam * T₁.s i j) :
    T₂ = rescaleTable lam T₁ :=
  SqTable.ext hs

theorem causalSignObs_classConstant (d : Nat) (i j : Fin (d + 1)) :
    ClassConstant (conformalObs d) (causalSignObs i j) := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  dsimp [causalSignObs]
  rw [hs i j, causalSign_rescale hlam]

theorem causalConeObs_classConstant (d : Nat) (i j : Fin (d + 1)) :
    ClassConstant (conformalObs d) (causalConeObs i j) := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  dsimp [causalConeObs]
  rw [hs i j]
  have hiff : lam * T₁.s i j ≤ 0 ↔ T₁.s i j ≤ 0 := by
    constructor
    · intro hle
      by_cases hgt : 0 < T₁.s i j
      · exact absurd (Q.mul_pos hlam hgt) (Q.not_lt_of_le hle)
      · exact Q.le_of_not_lt hgt
    · intro hle
      have hm := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt hlam)
      rwa [Q.mul_zero] at hm
  simp [hiff]

theorem edgeRatioObs_classConstant (d : Nat) (i j k l : Fin (d + 1)) :
    ClassConstant (conformalObs d) (edgeRatioObs i j k l) := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  dsimp [edgeRatioObs]
  rw [hs i j, hs k l]
  have hlam0 : lam ≠ 0 := Q.ne_of_gt hlam
  by_cases hz : T₁.s k l = 0
  · have hz2 : lam * T₁.s k l = 0 := (q_mul_eq_zero_iff_of_pos hlam).mpr hz
    rw [if_pos hz, if_pos hz2]
  · have hz2 : lam * T₁.s k l ≠ 0 := fun h => hz ((q_mul_eq_zero_iff_of_pos hlam).mp h)
    rw [if_neg hz, if_neg hz2, q_mul_div_mul_cancel hlam0 hz]

theorem dihedralCosSq4_classConstant (a b : Fin 5) :
    ClassConstant (conformalObs 4) (dihedralCosSq4 a b) := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  have hT2 : T₂ = rescaleTable lam T₁ := eq_rescaleTable_of_conformal hs
  subst hT2
  dsimp [dihedralCosSq4]
  simp only [gramMat4_rescale, adj4_matSmul, baryGram4_matSmul, matSmul]
  have hc_pos : 0 < lam * lam * lam := Q.mul_pos (Q.mul_pos hlam hlam) hlam
  have hcc_pos : 0 < (lam * lam * lam) * (lam * lam * lam) := Q.mul_pos hc_pos hc_pos
  have hcc_ne : (lam * lam * lam) * (lam * lam * lam) ≠ 0 := Q.ne_of_gt hcc_pos
  have hprod_den :
      (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) a a) *
          (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) b b) =
        ((lam * lam * lam) * (lam * lam * lam)) *
          (baryGram4 (adj4 (gramMat4 T₁)) a a * baryGram4 (adj4 (gramMat4 T₁)) b b) := by
    rat_ring
  have hprod_num :
      (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) a b) *
          (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) a b) =
        ((lam * lam * lam) * (lam * lam * lam)) *
          (baryGram4 (adj4 (gramMat4 T₁)) a b * baryGram4 (adj4 (gramMat4 T₁)) a b) := by
    rat_ring
  by_cases hz : baryGram4 (adj4 (gramMat4 T₁)) a a * baryGram4 (adj4 (gramMat4 T₁)) b b = 0
  · have hz2 : (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) a a) *
        (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) b b) = 0 := by
      rw [hprod_den]
      exact (q_mul_eq_zero_iff_of_pos hcc_pos).mpr hz
    rw [if_pos hz, if_pos hz2]
  · have hz2 : (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) a a) *
        (lam * lam * lam * baryGram4 (adj4 (gramMat4 T₁)) b b) ≠ 0 := by
      rw [hprod_den]
      exact fun h => hz ((q_mul_eq_zero_iff_of_pos hcc_pos).mp h)
    rw [if_neg hz, if_neg hz2, hprod_den, hprod_num, q_mul_div_mul_cancel hcc_ne hz]

theorem weylAnisotropyRatio4_classConstant :
    ClassConstant (conformalObs 4) weylAnisotropyRatio4 := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  dsimp [weylAnisotropyRatio4]
  rw [hs 0 2, hs 0 3, hs 0 4]
  have hc_pos : 0 < lam * lam := Q.mul_pos hlam hlam
  have hc_ne : lam * lam ≠ 0 := Q.ne_of_gt hc_pos
  have hsq_mul : ∀ x : Q, (lam * x) * (lam * x) = (lam * lam) * (x * x) :=
    fun x => by rat_ring
  have hsq_sub : ∀ x y : Q,
      (lam * x - lam * y) * (lam * x - lam * y) = (lam * lam) * ((x - y) * (x - y)) :=
    fun x y => by rat_ring
  have hden :
      (lam * T₁.s 0 2) * (lam * T₁.s 0 2) +
        (lam * T₁.s 0 3) * (lam * T₁.s 0 3) +
        (lam * T₁.s 0 4) * (lam * T₁.s 0 4) =
      (lam * lam) * (T₁.s 0 2 * T₁.s 0 2 + T₁.s 0 3 * T₁.s 0 3 + T₁.s 0 4 * T₁.s 0 4) := by
    rw [hsq_mul, hsq_mul, hsq_mul, ← Q.mul_add, ← Q.mul_add]
  have hnum :
      (lam * T₁.s 0 2 - lam * T₁.s 0 3) * (lam * T₁.s 0 2 - lam * T₁.s 0 3) +
        (lam * T₁.s 0 3 - lam * T₁.s 0 4) * (lam * T₁.s 0 3 - lam * T₁.s 0 4) +
        (lam * T₁.s 0 4 - lam * T₁.s 0 2) * (lam * T₁.s 0 4 - lam * T₁.s 0 2) =
      (lam * lam) * ((T₁.s 0 2 - T₁.s 0 3) * (T₁.s 0 2 - T₁.s 0 3) +
        (T₁.s 0 3 - T₁.s 0 4) * (T₁.s 0 3 - T₁.s 0 4) +
        (T₁.s 0 4 - T₁.s 0 2) * (T₁.s 0 4 - T₁.s 0 2)) := by
    rw [hsq_sub, hsq_sub, hsq_sub, ← Q.mul_add, ← Q.mul_add]
  by_cases hz : T₁.s 0 2 * T₁.s 0 2 + T₁.s 0 3 * T₁.s 0 3 + T₁.s 0 4 * T₁.s 0 4 = 0
  · have hz2 : (lam * T₁.s 0 2) * (lam * T₁.s 0 2) + (lam * T₁.s 0 3) * (lam * T₁.s 0 3) +
        (lam * T₁.s 0 4) * (lam * T₁.s 0 4) = 0 := by
      rw [hden]
      exact (q_mul_eq_zero_iff_of_pos hc_pos).mpr hz
    rw [if_pos hz, if_pos hz2]
  · have hz2 : (lam * T₁.s 0 2) * (lam * T₁.s 0 2) + (lam * T₁.s 0 3) * (lam * T₁.s 0 3) +
        (lam * T₁.s 0 4) * (lam * T₁.s 0 4) ≠ 0 := by
      rw [hden]
      exact fun h => hz ((q_mul_eq_zero_iff_of_pos hc_pos).mp h)
    rw [if_neg hz, if_neg hz2, hden, hnum, q_mul_div_mul_cancel hc_ne hz]

theorem nullFocusingSign_classConstant (d : Nat) (a₁ b₁ c₁ a₂ b₂ c₂ : Fin (d + 1)) :
    ClassConstant (conformalObs d) (nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂) := by
  intro T₁ T₂ h
  dsimp [ZeroRel, conformalObs] at h
  rcases h with ⟨lam, hlam, hs⟩
  have hT2 : T₂ = rescaleTable lam T₁ := eq_rescaleTable_of_conformal hs
  subst hT2
  dsimp [nullFocusingSign]
  rw [faceAreaSq16_rescale, faceAreaSq16_rescale]
  have hlam2 : 0 < lam * lam := Q.mul_pos hlam hlam
  by_cases hlt : faceAreaSq16 T₁ a₂ b₂ c₂ < faceAreaSq16 T₁ a₁ b₁ c₁
  · have hlt2 : (lam * lam) * faceAreaSq16 T₁ a₂ b₂ c₂ <
        (lam * lam) * faceAreaSq16 T₁ a₁ b₁ c₁ :=
      (q_mul_lt_mul_left_iff_of_pos hlam2).mpr hlt
    rw [if_pos hlt, if_pos hlt2]
  · have hlt2 : ¬ (lam * lam) * faceAreaSq16 T₁ a₂ b₂ c₂ <
        (lam * lam) * faceAreaSq16 T₁ a₁ b₁ c₁ :=
      fun h => hlt ((q_mul_lt_mul_left_iff_of_pos hlam2).mp h)
    rw [if_neg hlt, if_neg hlt2]
    by_cases heq : faceAreaSq16 T₁ a₂ b₂ c₂ = faceAreaSq16 T₁ a₁ b₁ c₁
    · have heq2 : (lam * lam) * faceAreaSq16 T₁ a₂ b₂ c₂ =
          (lam * lam) * faceAreaSq16 T₁ a₁ b₁ c₁ :=
        congrArg ((lam * lam) * ·) heq
      rw [if_pos heq, if_pos heq2]
    · have heq2 : (lam * lam) * faceAreaSq16 T₁ a₂ b₂ c₂ ≠
          (lam * lam) * faceAreaSq16 T₁ a₁ b₁ c₁ :=
        fun h => heq (q_mul_left_cancel (Q.ne_of_gt hlam2) h)
      rw [if_neg heq, if_neg heq2]

theorem scaleFree_observables_descend :
    (∀ i j : Fin 5,
      (∃ qbar : ConformalQuotient 4 → CausalSign, ∀ T, qbar (pi T) = causalSignObs i j T) ∧
      (∀ T₁ T₂, ¬ ActiveObstruction (obsStage (conformalObs 4) (causalSignObs i j)) T₁ T₂)) ∧
    (∀ i j k l : Fin 5,
      (∃ qbar : ConformalQuotient 4 → Option Q, ∀ T, qbar (pi T) = edgeRatioObs i j k l T) ∧
      (∀ T₁ T₂, ¬ ActiveObstruction (obsStage (conformalObs 4) (edgeRatioObs i j k l)) T₁ T₂)) ∧
    (∀ a b : Fin 5,
      (∃ qbar : ConformalQuotient 4 → Option Q, ∀ T, qbar (pi T) = dihedralCosSq4 a b T) ∧
      (∀ T₁ T₂, ¬ ActiveObstruction (obsStage (conformalObs 4) (dihedralCosSq4 a b)) T₁ T₂)) ∧
    ((∃ qbar : ConformalQuotient 4 → Option Q, ∀ T, qbar (pi T) = weylAnisotropyRatio4 T) ∧
      (∀ T₁ T₂, ¬ ActiveObstruction (obsStage (conformalObs 4) weylAnisotropyRatio4) T₁ T₂)) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 5,
      (∃ qbar : ConformalQuotient 4 → FocusSign,
        ∀ T, qbar (pi T) = nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂ T) ∧
      (∀ T₁ T₂, ¬ ActiveObstruction
        (obsStage (conformalObs 4) (nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂)) T₁ T₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hc := causalSignObs_classConstant 4 i j
    exact ⟨(descend_exists_iff (conformalObs 4) (causalSignObs i j)).mpr hc,
      (classConstant_iff_no_activeObstruction (conformalObs 4) (causalSignObs i j)).mp hc⟩
  · intro i j k l
    have hc := edgeRatioObs_classConstant 4 i j k l
    exact ⟨(descend_exists_iff (conformalObs 4) (edgeRatioObs i j k l)).mpr hc,
      (classConstant_iff_no_activeObstruction (conformalObs 4) (edgeRatioObs i j k l)).mp hc⟩
  · intro a b
    have hc := dihedralCosSq4_classConstant a b
    exact ⟨(descend_exists_iff (conformalObs 4) (dihedralCosSq4 a b)).mpr hc,
      (classConstant_iff_no_activeObstruction (conformalObs 4) (dihedralCosSq4 a b)).mp hc⟩
  · have hc := weylAnisotropyRatio4_classConstant
    exact ⟨(descend_exists_iff (conformalObs 4) weylAnisotropyRatio4).mpr hc,
      (classConstant_iff_no_activeObstruction (conformalObs 4) weylAnisotropyRatio4).mp hc⟩
  · intro a₁ b₁ c₁ a₂ b₂ c₂
    have hc := nullFocusingSign_classConstant 4 a₁ b₁ c₁ a₂ b₂ c₂
    exact ⟨(descend_exists_iff (conformalObs 4) (nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂)).mpr hc,
      (classConstant_iff_no_activeObstruction (conformalObs 4)
        (nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂)).mp hc⟩

/-! ### Calibration Resolution via `ExternalScaleTerms` -/

def calibratedObs (d : Nat) (refI refJ : Fin (d + 1)) :
    DiffObs (SqTable d) (SqTable d × SqTable d) where
  delta T₁ T₂ := (T₁, T₂)
  Zero p := ConformalEquiv p.1 p.2 ∧ p.1.s refI refJ = p.2.s refI refJ
  zero_refl T := ⟨conformalEquiv_refl T, rfl⟩
  zero_symm _ _ h := ⟨conformalEquiv_symm h.1, h.2.symm⟩
  zero_trans _ _ _ h12 h23 := ⟨conformalEquiv_trans h12.1 h23.1, h12.2.trans h23.2⟩

theorem calibratedObs_refines (d : Nat) (refI refJ : Fin (d + 1)) :
    Refines (calibratedObs d refI refJ) (conformalObs d) :=
  fun _ _ h => h.1

theorem calibratedObs_collapses_of_nonnull {d : Nat} (refI refJ : Fin (d + 1))
    {T₁ T₂ : SqTable d} (hnn : T₁.s refI refJ ≠ 0)
    (hz : ZeroRel (calibratedObs d refI refJ) T₁ T₂) : T₁ = T₂ := by
  dsimp [ZeroRel, calibratedObs] at hz
  rcases hz with ⟨⟨lam, _, hs⟩, href⟩
  have hlam_eq : lam * T₁.s refI refJ = 1 * T₁.s refI refJ := by
    rw [← hs refI refJ, ← href, Q.one_mul]
  have hlam1 : lam = 1 := by
    rw [Q.mul_comm lam (T₁.s refI refJ), Q.mul_comm 1 (T₁.s refI refJ)] at hlam_eq
    exact q_mul_left_cancel hnn hlam_eq
  apply SqTable.ext
  intro i j
  rw [hs i j, hlam1, Q.one_mul]

theorem calibratedObs_descends_all {d : Nat} {Y : Type} (ext : ExternalScaleTerms d)
    (q : SqTable d → Y) :
    ∀ T₁ T₂ : { T : SqTable d // T.s ext.refI ext.refJ ≠ 0 },
      ZeroRel (calibratedObs d ext.refI ext.refJ) T₁.1 T₂.1 → q T₁.1 = q T₂.1 := by
  intro T₁ T₂ hz
  have heq : T₁.1 = T₂.1 := calibratedObs_collapses_of_nonnull ext.refI ext.refJ T₁.2 hz
  rw [heq]

theorem calibratedObs_null_fails {d : Nat} (refI refJ : Fin (d + 1))
    (T : SqTable d) (hnull : T.s refI refJ = 0) :
    ZeroRel (calibratedObs d refI refJ) T (rescaleTable 2 T) := by
  dsimp [ZeroRel, calibratedObs]
  refine ⟨⟨2, by decide, fun _ _ => rfl⟩, ?_⟩
  dsimp [rescaleTable]
  rw [hnull, Q.mul_zero]

/-! ## Part 6: Exact Discrete Kasner `s_e → 0⁺` Witness & Dichotomy Instantiation (F9) -/

/-- Orthogonal `(-, +, +, +)` anisotropic 4-simplex modeling `diag(-1, 4, 4, 1)`:
`s_{01} = -1`, `s_{02} = 4`, `s_{03} = 4`, `s_{04} = 1`, `s_{12} = 3`,
`s_{13} = 3`, `s_{14} = 0` (null diagonal), `s_{23} = 8`, `s_{24} = 5`, `s_{34} = 5`. -/
def kasnerAnisoEntries (i j : Fin 5) : Q :=
  match i.1, j.1 with
  | 0, 1 | 1, 0 => -1
  | 0, 2 | 2, 0 => 4
  | 0, 3 | 3, 0 => 4
  | 0, 4 | 4, 0 => 1
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 3
  | 1, 4 | 4, 1 => 0
  | 2, 3 | 3, 2 => 8
  | 2, 4 | 4, 2 => 5
  | 3, 4 | 4, 3 => 5
  | _, _ => 0

def kasnerAnisoBase : SqTable 4 where
  s := kasnerAnisoEntries
  symm := by decide
  diag := by decide

theorem kasnerAnisoBase_properties :
    det4 (gramMat4 kasnerAnisoBase) = -16 ∧
    kasnerAnisoBase.s 0 1 = -1 ∧
    kasnerAnisoBase.s 1 4 = 0 ∧
    faceAreaSq16 kasnerAnisoBase 0 2 3 = 64 ∧
    weylAnisotropyRatio4 kasnerAnisoBase = some (6 / 11) ∧
    dihedralCosSq4 0 1 kasnerAnisoBase = some (-2) ∧
    dihedralCosSq4 1 2 kasnerAnisoBase = some 0 ∧
    discreteKretschmann (64 / 27) kasnerAnisoBase = some (64 / 27) := by
  decide

theorem scaleDependent_observables_obstructed :
    (ActiveObstruction (obsStage (conformalObs 4) (properIntervalSq 0 1))
      kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) ∧
      ¬ ∃ qbar : ConformalQuotient 4 → Q, ∀ X, qbar (pi X) = properIntervalSq 0 1 X) ∧
    (ActiveObstruction (obsStage (conformalObs 4) (fun T => faceAreaSq16 T 0 2 3))
      kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) ∧
      ¬ ∃ qbar : ConformalQuotient 4 → Q, ∀ X, qbar (pi X) = faceAreaSq16 X 0 2 3) ∧
    (ActiveObstruction (obsStage (conformalObs 4) volume4GramDet)
      kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) ∧
      ¬ ∃ qbar : ConformalQuotient 4 → Q, ∀ X, qbar (pi X) = volume4GramDet X) ∧
    (ActiveObstruction (obsStage (conformalObs 4) (clockTickSq 0 1))
      kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) ∧
      ¬ ∃ qbar : ConformalQuotient 4 → Q, ∀ X, qbar (pi X) = clockTickSq 0 1 X) ∧
    (ActiveObstruction (obsStage (conformalObs 4) (discreteKretschmann (64 / 27)))
      kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) ∧
      ¬ ∃ qbar : ConformalQuotient 4 → Option Q,
        ∀ X, qbar (pi X) = discreteKretschmann (64 / 27) X) := by
  have h2 : ZeroRel (conformalObs 4) kasnerAnisoBase (rescaleTable 2 kasnerAnisoBase) :=
    ⟨2, by decide, fun _ _ => rfl⟩
  have h1 : properIntervalSq 0 1 kasnerAnisoBase ≠
      properIntervalSq 0 1 (rescaleTable 2 kasnerAnisoBase) := by decide
  have h2a : faceAreaSq16 kasnerAnisoBase 0 2 3 ≠
      faceAreaSq16 (rescaleTable 2 kasnerAnisoBase) 0 2 3 := by decide
  have h3 : volume4GramDet kasnerAnisoBase ≠
      volume4GramDet (rescaleTable 2 kasnerAnisoBase) := by decide
  have h4 : clockTickSq 0 1 kasnerAnisoBase ≠
      clockTickSq 0 1 (rescaleTable 2 kasnerAnisoBase) := by decide
  have h5 : discreteKretschmann (64 / 27) kasnerAnisoBase ≠
      discreteKretschmann (64 / 27) (rescaleTable 2 kasnerAnisoBase) := by decide
  refine ⟨⟨⟨trivial, h2, h1⟩, ?_⟩, ⟨⟨trivial, h2, h2a⟩, ?_⟩,
    ⟨⟨trivial, h2, h3⟩, ?_⟩, ⟨⟨trivial, h2, h4⟩, ?_⟩, ⟨⟨trivial, h2, h5⟩, ?_⟩⟩
  · exact descend_blocked_of_activeObstruction (conformalObs 4) (properIntervalSq 0 1)
      ⟨trivial, h2, h1⟩
  · exact descend_blocked_of_activeObstruction (conformalObs 4) (fun T => faceAreaSq16 T 0 2 3)
      ⟨trivial, h2, h2a⟩
  · exact descend_blocked_of_activeObstruction (conformalObs 4) volume4GramDet
      ⟨trivial, h2, h3⟩
  · exact descend_blocked_of_activeObstruction (conformalObs 4) (clockTickSq 0 1)
      ⟨trivial, h2, h4⟩
  · exact descend_blocked_of_activeObstruction (conformalObs 4) (discreteKretschmann (64 / 27))
      ⟨trivial, h2, h5⟩

/-- Canonical exact Kasner vacuum exponents `(2/3, 2/3, -1/3)`. -/
def kasnerExponents : Q × Q × Q := (2 / 3, 2 / 3, -1 / 3)

theorem kasner_exponents_vacuum :
    kasnerExponents.1 + kasnerExponents.2.1 + kasnerExponents.2.2 = 1 ∧
    kasnerExponents.1 * kasnerExponents.1 +
      kasnerExponents.2.1 * kasnerExponents.2.1 +
      kasnerExponents.2.2 * kasnerExponents.2.2 = 1 := by
  decide

def pinchParam (n : Nat) : Q := (1 : Q) / natQ (n + 1)

theorem pinchParam_pos (n : Nat) : (0 : Q) < pinchParam n :=
  Q.div_pos (by decide) (natQ_succ_pos n)

theorem pinchParam_le_one (n : Nat) : pinchParam n ≤ 1 := by
  dsimp [pinchParam]
  have hpos := natQ_succ_pos n
  have hle := one_le_natQ_succ n
  have hmul : natQ (n + 1) * ((1 : Q) / natQ (n + 1)) ≤ natQ (n + 1) * 1 := by
    rw [Q.mul_div_cancel (Q.ne_of_gt hpos), Q.mul_one]
    exact hle
  exact Q.le_of_mul_le_mul_left hmul hpos

def kasnerPinch (n : Nat) : SqTable 4 :=
  rescaleTable (pinchParam n * pinchParam n) kasnerAnisoBase

theorem kasnerPinch_pi_eq (n : Nat) : pi (kasnerPinch n) = pi kasnerAnisoBase := by
  symm
  rw [pi_eq_iff]
  exact ⟨pinchParam n * pinchParam n,
    Q.mul_pos (pinchParam_pos n) (pinchParam_pos n),
    fun _ _ => rfl⟩

theorem kasnerPinch_scaleFree_constant (n : Nat) :
    (∀ i j, causalSignObs i j (kasnerPinch n) = causalSignObs i j kasnerAnisoBase) ∧
    (∀ i j k l, edgeRatioObs i j k l (kasnerPinch n) = edgeRatioObs i j k l kasnerAnisoBase) ∧
    (∀ a b, dihedralCosSq4 a b (kasnerPinch n) = dihedralCosSq4 a b kasnerAnisoBase) ∧
    weylAnisotropyRatio4 (kasnerPinch n) = weylAnisotropyRatio4 kasnerAnisoBase ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂,
      nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂ (kasnerPinch n) =
        nullFocusingSign a₁ b₁ c₁ a₂ b₂ c₂ kasnerAnisoBase) := by
  have heq : ZeroRel (conformalObs 4) (kasnerPinch n) kasnerAnisoBase :=
    obsQuotient_exact (conformalObs 4) (kasnerPinch_pi_eq n)
  exact ⟨fun i j => causalSignObs_classConstant 4 i j _ _ heq,
    fun i j k l => edgeRatioObs_classConstant 4 i j k l _ _ heq,
    fun a b => dihedralCosSq4_classConstant a b _ _ heq,
    weylAnisotropyRatio4_classConstant _ _ heq,
    fun a₁ b₁ c₁ a₂ b₂ c₂ => nullFocusingSign_classConstant 4 a₁ b₁ c₁ a₂ b₂ c₂ _ _ heq⟩

private theorem kasnerAnisoBase_s_le_eight :
    ∀ i j : Fin 5, qabs (kasnerAnisoBase.s i j) ≤ 8 := by
  decide

private theorem pow_le_self_of_pos_le_one {x : Q} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * x ≤ x := by
  have h := Q.mul_le_mul_of_nonneg_left hx1 (Q.le_of_lt hx0)
  rwa [Q.mul_one] at h

theorem kasnerPinch_degenerates {eps : Q} (heps : 0 < eps) :
    ∃ n : Nat,
      qabs (volume4GramDet (kasnerPinch n)) < eps ∧
      ∀ i j, qabs ((kasnerPinch n).s i j) < eps := by
  have heps16 : 0 < eps / 16 := Q.div_pos heps (by decide)
  rcases q_inv_nat_lt heps16 with ⟨n, hn⟩
  refine ⟨n, ?_, ?_⟩
  · have hu0 : 0 < pinchParam n := pinchParam_pos n
    have hu1 : pinchParam n ≤ 1 := pinchParam_le_one n
    have hu2_0 : 0 < pinchParam n * pinchParam n := Q.mul_pos hu0 hu0
    have hu2_1 : pinchParam n * pinchParam n ≤ 1 :=
      Q.le_trans (pow_le_self_of_pos_le_one hu0 hu1) hu1
    have hu4_0 : 0 < (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) :=
      Q.mul_pos hu2_0 hu2_0
    have hu4_1 : (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) ≤ 1 :=
      Q.le_trans (pow_le_self_of_pos_le_one hu2_0 hu2_1) hu2_1
    have hu2_le : pinchParam n * pinchParam n ≤ pinchParam n :=
      pow_le_self_of_pos_le_one hu0 hu1
    have hu4_le : (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) ≤ pinchParam n :=
      Q.le_trans (pow_le_self_of_pos_le_one hu2_0 hu2_1) hu2_le
    have hu8_le :
        ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) ≤ pinchParam n :=
      Q.le_trans (pow_le_self_of_pos_le_one hu4_0 hu4_1) hu4_le
    have hdet : volume4GramDet (kasnerPinch n) =
        (((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n))) * (-16) := by
      dsimp [volume4GramDet, kasnerPinch]
      rw [gramMat4_rescale, det4_matSmul, kasnerAnisoBase_properties.1]
      rat_ring
    have hqabs : qabs (volume4GramDet (kasnerPinch n)) =
        (((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n))) * 16 := by
      rw [hdet, qabs_mul]
      have hu8_nn : 0 ≤ ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) :=
        Q.le_of_lt (Q.mul_pos hu4_0 hu4_0)
      rw [qabs_of_nonneg hu8_nn]
      have h16 : qabs (-16 : Q) = 16 := by decide
      rw [h16]
    rw [hqabs]
    have hle16 :
        (((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n))) * 16 ≤
        pinchParam n * 16 :=
      Q.mul_le_mul_of_nonneg_right hu8_le (by decide)
    have hlt16 : pinchParam n * 16 < eps := by
      have hmul := (q_mul_lt_mul_left_iff_of_pos (by decide : (0 : Q) < 16)).mpr hn
      change 16 * pinchParam n < 16 * (eps / 16) at hmul
      rw [Q.mul_comm 16 (pinchParam n), Q.mul_div_cancel (by decide : (16 : Q) ≠ 0)] at hmul
      exact hmul
    exact Q.lt_of_le_of_lt hle16 hlt16
  · intro i j
    have hu0 : 0 < pinchParam n := pinchParam_pos n
    have hu1 : pinchParam n ≤ 1 := pinchParam_le_one n
    have hu2_le : pinchParam n * pinchParam n ≤ pinchParam n :=
      pow_le_self_of_pos_le_one hu0 hu1
    have hu2_nn : 0 ≤ pinchParam n * pinchParam n := Q.le_of_lt (Q.mul_pos hu0 hu0)
    have hs : qabs ((kasnerPinch n).s i j) =
        (pinchParam n * pinchParam n) * qabs (kasnerAnisoBase.s i j) := by
      dsimp [kasnerPinch, rescaleTable]
      rw [qabs_mul, qabs_of_nonneg hu2_nn]
    rw [hs]
    have h1 : (pinchParam n * pinchParam n) * qabs (kasnerAnisoBase.s i j) ≤
        (pinchParam n * pinchParam n) * 8 :=
      Q.mul_le_mul_of_nonneg_left (kasnerAnisoBase_s_le_eight i j) hu2_nn
    have h2 : (pinchParam n * pinchParam n) * 8 ≤ pinchParam n * 16 := by
      have h2a : (pinchParam n * pinchParam n) * 8 ≤ pinchParam n * 8 :=
        Q.mul_le_mul_of_nonneg_right hu2_le (by decide)
      have h2b : pinchParam n * 8 ≤ pinchParam n * 16 :=
        Q.mul_le_mul_of_nonneg_left (by decide) (Q.le_of_lt hu0)
      exact Q.le_trans h2a h2b
    have hlt16 : pinchParam n * 16 < eps := by
      have hmul := (q_mul_lt_mul_left_iff_of_pos (by decide : (0 : Q) < 16)).mpr hn
      change 16 * pinchParam n < 16 * (eps / 16) at hmul
      rw [Q.mul_comm 16 (pinchParam n), Q.mul_div_cancel (by decide : (16 : Q) ≠ 0)] at hmul
      exact hmul
    exact Q.lt_of_le_of_lt (Q.le_trans h1 h2) hlt16

theorem kasnerPinch_kretschmann_blowup (M : Q) :
    ∃ n : Nat, ∃ k : Q,
      discreteKretschmann (64 / 27) (kasnerPinch n) = some k ∧ M < k := by
  rcases q_archimedean_nat M with ⟨n, hn⟩
  have hu0 : 0 < pinchParam n := pinchParam_pos n
  have hne0 : (kasnerPinch n).s 0 1 ≠ 0 := by
    dsimp [kasnerPinch, rescaleTable]
    rw [kasnerAnisoBase_properties.2.1]
    have hprod : (pinchParam n * pinchParam n) * (-1) = -(pinchParam n * pinchParam n) := by
      rat_ring
    rw [hprod]
    intro h0
    have hpos : 0 < pinchParam n * pinchParam n := Q.mul_pos hu0 hu0
    have hneg0 : pinchParam n * pinchParam n = 0 := by
      have h1 := congrArg Neg.neg h0
      rwa [Q.neg_neg, Q.neg_zero] at h1
    exact (Q.ne_of_gt hpos) hneg0
  refine ⟨n, (64 / 27) / ((kasnerPinch n).s 0 1 * (kasnerPinch n).s 0 1), ?_, ?_⟩
  · dsimp [discreteKretschmann]
    rw [if_neg hne0]
  · have hinv : (pinchParam n)⁻¹ = natQ (n + 1) := by
      dsimp [pinchParam]
      have hnat_ne : natQ (n + 1) ≠ 0 := Q.ne_of_gt (natQ_succ_pos n)
      rw [Q.div_def, Q.one_mul]
      exact q_inv_inv_eq hnat_ne
    have hs01_sq : (kasnerPinch n).s 0 1 * (kasnerPinch n).s 0 1 =
        (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) := by
      dsimp [kasnerPinch, rescaleTable]
      rw [kasnerAnisoBase_properties.2.1]
      rat_ring
    have hk_eq : (64 / 27) / ((kasnerPinch n).s 0 1 * (kasnerPinch n).s 0 1) =
        (64 / 27) * ((natQ (n + 1) * natQ (n + 1)) * (natQ (n + 1) * natQ (n + 1))) := by
      rw [hs01_sq, Q.div_def, Q.inv_mul_rev, Q.inv_mul_rev, hinv]
    rw [hk_eq]
    have hge1 : (1 : Q) ≤ natQ (n + 1) := one_le_natQ_succ n
    have hnn : (0 : Q) ≤ natQ (n + 1) := Q.le_of_lt (natQ_succ_pos n)
    have hsq : natQ (n + 1) ≤ natQ (n + 1) * natQ (n + 1) := by
      have hm := Q.mul_le_mul_of_nonneg_left hge1 hnn
      rwa [Q.mul_one] at hm
    have hsq1 : (1 : Q) ≤ natQ (n + 1) * natQ (n + 1) := Q.le_trans hge1 hsq
    have hsq_nn : 0 ≤ natQ (n + 1) * natQ (n + 1) := Q.mul_nonneg hnn hnn
    have hq4 : natQ (n + 1) ≤ (natQ (n + 1) * natQ (n + 1)) * (natQ (n + 1) * natQ (n + 1)) := by
      have hm := Q.mul_le_mul_of_nonneg_left hsq1 hsq_nn
      rw [Q.mul_one] at hm
      exact Q.le_trans hsq hm
    have hk64 : (1 : Q) ≤ 64 / 27 := by decide
    have hq4_nn : 0 ≤ (natQ (n + 1) * natQ (n + 1)) * (natQ (n + 1) * natQ (n + 1)) :=
      Q.mul_nonneg hsq_nn hsq_nn
    have hk_ge : (natQ (n + 1) * natQ (n + 1)) * (natQ (n + 1) * natQ (n + 1)) ≤
        (64 / 27) * ((natQ (n + 1) * natQ (n + 1)) * (natQ (n + 1) * natQ (n + 1))) := by
      have hm := Q.mul_le_mul_of_nonneg_right hk64 hq4_nn
      rwa [Q.one_mul] at hm
    exact Q.lt_of_lt_of_le hn (Q.le_trans hq4 hk_ge)

def kasnerMinimalScaleTerms : ExternalScaleTerms 4 where
  refI := 0
  refJ := 1
  refValue := -1
  refValue_ne_zero := by decide
  clockScale := 1
  clockScale_pos := by decide
  massScale := none
  massScale_pos _ h := by cases h

theorem kasnerPinch_obstruction_and_discharge (n : Nat) (hn : n ≠ 0) :
    ActiveObstruction (obsStage (conformalObs 4) volume4GramDet)
      kasnerAnisoBase (kasnerPinch n) ∧
    ActiveObstruction (obsStage (conformalObs 4) (discreteKretschmann (64 / 27)))
      kasnerAnisoBase (kasnerPinch n) ∧
    suppliesTerms kasnerMinimalScaleTerms.providedTerms metricTerms ∧
    (∀ T₁ T₂ : { T : SqTable 4 // T.s kasnerMinimalScaleTerms.refI kasnerMinimalScaleTerms.refJ ≠ 0 },
      ZeroRel (calibratedObs 4 kasnerMinimalScaleTerms.refI kasnerMinimalScaleTerms.refJ)
        T₁.1 T₂.1 →
      volume4GramDet T₁.1 = volume4GramDet T₂.1 ∧
      discreteKretschmann (64 / 27) T₁.1 = discreteKretschmann (64 / 27) T₂.1) := by
  have heq : ZeroRel (conformalObs 4) kasnerAnisoBase (kasnerPinch n) :=
    conformalEquiv_symm (obsQuotient_exact (conformalObs 4) (kasnerPinch_pi_eq n))
  have hu_lt : pinchParam n < 1 := by
    dsimp [pinchParam]
    have hpos := natQ_succ_pos n
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hgt1 : (1 : Q) < natQ (n + 1) := by
      change (1 : Int) * 1 < ((n + 1 : Nat) : Int) * 1
      omega
    have hmul := (q_mul_lt_mul_left_iff_of_pos hpos).mpr hgt1
    have hmul' : natQ (n + 1) * ((1 : Q) / natQ (n + 1)) < natQ (n + 1) * 1 := by
      rw [Q.mul_div_cancel (Q.ne_of_gt hpos), Q.mul_one]
      exact hgt1
    exact (q_mul_lt_mul_left_iff_of_pos hpos).mp hmul'
  have hu0 : 0 < pinchParam n := pinchParam_pos n
  have hu2_lt : pinchParam n * pinchParam n < 1 := by
    have h1 := (q_mul_lt_mul_left_iff_of_pos hu0).mpr hu_lt
    rw [Q.mul_one] at h1
    exact Q.lt_trans h1 hu_lt
  have hu2_pos : 0 < pinchParam n * pinchParam n := Q.mul_pos hu0 hu0
  have hu4_lt : (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) < 1 := by
    have h1 := (q_mul_lt_mul_left_iff_of_pos hu2_pos).mpr hu2_lt
    rw [Q.mul_one] at h1
    exact Q.lt_trans h1 hu2_lt
  have hu4_pos : 0 < (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) :=
    Q.mul_pos hu2_pos hu2_pos
  have hu8_lt :
      ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
        ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) < 1 := by
    have h1 := (q_mul_lt_mul_left_iff_of_pos hu4_pos).mpr hu4_lt
    rw [Q.mul_one] at h1
    exact Q.lt_trans h1 hu4_lt
  have hvol_ne : volume4GramDet kasnerAnisoBase ≠ volume4GramDet (kasnerPinch n) := by
    intro hveq
    have hdet : volume4GramDet (kasnerPinch n) =
        (((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
          ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n))) * (-16) := by
      dsimp [volume4GramDet, kasnerPinch]
      rw [gramMat4_rescale, det4_matSmul, kasnerAnisoBase_properties.1]
      rat_ring
    have hbase : volume4GramDet kasnerAnisoBase = -16 := kasnerAnisoBase_properties.1
    rw [hbase, hdet] at hveq
    have h16 : (-16 : Q) = (-16 : Q) * 1 := (Q.mul_one (-16)).symm
    have hne16 : (-16 : Q) ≠ 0 := by decide
    have hcanc : (((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) *
        ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n))) = 1 := by
      apply q_mul_left_cancel hne16
      rw [Q.mul_comm (-16), Q.mul_one, ← hveq]
    exact Q.ne_of_gt hu8_lt hcanc.symm
  have hk_ne : discreteKretschmann (64 / 27) kasnerAnisoBase ≠
      discreteKretschmann (64 / 27) (kasnerPinch n) := by
    intro hkeq
    have hs01_ne : (kasnerPinch n).s 0 1 ≠ 0 := by
      dsimp [kasnerPinch, rescaleTable]
      rw [kasnerAnisoBase_properties.2.1]
      intro h0
      have hneg : pinchParam n * pinchParam n = 0 := by
        have h1 : (pinchParam n * pinchParam n) * (-1) = -(pinchParam n * pinchParam n) := by
          rat_ring
        rw [h1] at h0
        have h2 := congrArg Neg.neg h0
        rwa [Q.neg_neg, Q.neg_zero] at h2
      exact Q.ne_of_gt hu2_pos hneg
    have hkbase : discreteKretschmann (64 / 27) kasnerAnisoBase = some (64 / 27) :=
      kasnerAnisoBase_properties.2.2.2.2.2.2.2
    have hkpinch : discreteKretschmann (64 / 27) (kasnerPinch n) =
        some ((64 / 27) / ((kasnerPinch n).s 0 1 * (kasnerPinch n).s 0 1)) := by
      dsimp [discreteKretschmann]
      rw [if_neg hs01_ne]
    rw [hkbase, hkpinch] at hkeq
    injection hkeq with hq
    have hs_eq : (kasnerPinch n).s 0 1 * (kasnerPinch n).s 0 1 =
        (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) := by
      dsimp [kasnerPinch, rescaleTable]
      rw [kasnerAnisoBase_properties.2.1]
      rat_ring
    rw [hs_eq] at hq
    have h64_ne : (64 / 27 : Q) ≠ 0 := by decide
    have hu4_ne : (pinchParam n * pinchParam n) * (pinchParam n * pinchParam n) ≠ 0 :=
      Q.ne_of_gt hu4_pos
    have hmul := ((Q.eq_div_iff hu4_ne).mp hq)
    have hmul' : (64 / 27 : Q) * ((pinchParam n * pinchParam n) * (pinchParam n * pinchParam n)) =
        (64 / 27 : Q) * 1 := by
      rw [Q.mul_one]; exact hmul
    have hcanc := q_mul_left_cancel h64_ne hmul'
    exact Q.ne_of_gt hu4_lt hcanc.symm
  refine ⟨⟨trivial, heq, hvol_ne⟩, ⟨trivial, heq, hk_ne⟩,
    externalScale_supplies_metricTerms kasnerMinimalScaleTerms, ?_⟩
  intro T₁ T₂ hz
  exact ⟨calibratedObs_descends_all kasnerMinimalScaleTerms volume4GramDet T₁ T₂ hz,
    calibratedObs_descends_all kasnerMinimalScaleTerms (discreteKretschmann (64 / 27)) T₁ T₂ hz⟩

end GR002.ConformalScaleDescent
