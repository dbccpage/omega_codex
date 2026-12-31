import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Classical in
def negLogNormValuation (p : ℕ) [Fact p.Prime] (CC : Type*) [NormedField CC] [IsUltrametricDist CC] :
    AddValuation CC (WithTop ℝ) :=
  AddValuation.of
    (fun z : CC => if z = 0 then (⊤ : WithTop ℝ) else (((-Real.logb p ‖z‖ : ℝ)) : WithTop ℝ))
    (by simp)
    (by simp)
    (by
      intro a b
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      by_cases hab : a + b = 0
      · simp [hab]
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      simp only [ha, hb, hab, if_false]
      have hle : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b
      have hpos : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
      rcases le_total ‖a‖ ‖b‖ with h | h
      · rw [max_eq_right h] at hle
        have : Real.logb p ‖a + b‖ ≤ Real.logb p ‖b‖ := Real.logb_le_logb_of_le hp hpos hle
        exact min_le_of_right_le (by exact_mod_cast neg_le_neg this)
      · rw [max_eq_left h] at hle
        have : Real.logb p ‖a + b‖ ≤ Real.logb p ‖a‖ := Real.logb_le_logb_of_le hp hpos hle
        exact min_le_of_left_le (by exact_mod_cast neg_le_neg this))
    (by
      intro a b
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [ha, hb, hab, if_false, norm_mul]
      rw [Real.logb_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
      rw [neg_add, WithTop.coe_add])

def baseAdjoinAllRoots {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) (r : Fin S.g → ℕ → CC) : Subfield CC :=
  Subfield.closure ((S.FF0 : Set CC) ∪ Set.range (fun q : Fin S.g × ℕ => r q.1 q.2))

def kummerKernelEqRootStabilizer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ σ : isometricAutFixing S.FF, σ ∈ kummerKernel S κ ↔ ∀ i n, σ.1 (r i n) = r i n

def constantFieldProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    isRootClosedConstantSet p (negLogNormValuation p CC) (S.C' : Set CC)

def rootFieldPthPowerProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    hasConstValuesAndPthPowersMod p (negLogNormValuation p CC) (S.C' : Set CC) (baseAdjoinAllRoots S r : Set CC)

def rootFieldAutIsometric : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (L : IntermediateField (baseAdjoinAllRoots S r) CC), FiniteDimensional (baseAdjoinAllRoots S r) L →
    ∀ (ρ : L ≃ₐ[baseAdjoinAllRoots S r] L) (z : L), ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖

def rootFieldAutExtends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ →
    ∀ (L : IntermediateField (baseAdjoinAllRoots S r) CC), FiniteDimensional (baseAdjoinAllRoots S r) L →
    ∀ (hx : S.x ∈ L) (ρ : L ≃ₐ[baseAdjoinAllRoots S r] L), ρ ⟨S.x, hx⟩ = ⟨S.x, hx⟩ →
    (∀ z : L, ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖) →
    ∃ σ : isometricAutFixing S.FF, σ ∈ kummerKernel S κ ∧ ∀ z : L, σ.1 (z : CC) = ((ρ z : L) : CC)

def almostTraceOfTraceLemmaAndIsometry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    almostPurityLemma →
    (∀ ε r κ, isKummerData S ε r κ → hasConstValuesAndPthPowersMod p (negLogNormValuation p CC) (S.C' : Set CC) (baseAdjoinAllRoots S r : Set CC)) →
    (∀ ε r κ, isKummerData S ε r κ →
      ∀ (L : IntermediateField (baseAdjoinAllRoots S r) CC), FiniteDimensional (baseAdjoinAllRoots S r) L →
      ∀ (ρ : L ≃ₐ[baseAdjoinAllRoots S r] L) (z : L), ‖((ρ z : L) : CC)‖ = ‖(z : CC)‖) →
    ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ

def almostTraceOfTraceLemma : Prop :=
  almostPurityLemma →
  ∀ (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC),
    ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
