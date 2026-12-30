import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TorsionDuality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaIndependence.ThetaShift
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.TranslationPreservesSections

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def KummerFunctionNumerator (T : ThetaVarietyData K Ω) (m : ℕ) (a b : T.M) : T.M → Ω :=
  fun Z => T.ϑ (m • Z + b + a) / T.χx (m • a) Z

def KummerFunctionDenominator (T : ThetaVarietyData K Ω) (m : ℕ) (b : T.M) : T.M → Ω := fun Z => T.ϑ (m • Z + b)

theorem kummerFunctionNumerator_shift {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (a b c X : T.M) (ha : m • a ∈ T.Λ)
    (hc : m • c ∈ T.Λ) : KummerFunctionNumerator T m a b (X + c) =
      (T.cx (m • c) * T.χx (m • c) (m • X + b)) * (T.ee m c a * KummerFunctionNumerator T m a b X) :=
  ThetaShiftCharacter.phi_shift T hT m b a c X ha hc

theorem kummerFunctionDenominator_shift {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (b c X : T.M) (hc : m • c ∈ T.Λ) :
    KummerFunctionDenominator T m b (X + c) = (T.cx (m • c) * T.χx (m • c) (m • X + b)) * KummerFunctionDenominator T m b X := by
  unfold KummerFunctionDenominator
  have e : m • (X + c) + b = (m • X + b) + m • c := by rw [smul_add]; abel
  rw [e, ThetaShiftCharacter.theta_shift T hT _ _ hc]

theorem kummerFunction_quotient_add {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (a b c X : T.M) (ha : m • a ∈ T.Λ)
    (hc : m • c ∈ T.Λ) :
    KummerFunctionNumerator T m a b (X + c) / KummerFunctionDenominator T m b (X + c) =
      T.ee m c a * (KummerFunctionNumerator T m a b X / KummerFunctionDenominator T m b X) := by
  rw [kummerFunctionNumerator_shift hT m a b c X ha hc, kummerFunctionDenominator_shift hT m b c X hc]
  have h1 : T.cx (m • c) ≠ 0 := ThetaShiftCharacter.cx_ne_zero T _
  have h2 : T.χx (m • c) (m • X + b) ≠ 0 := ThetaShiftCharacter.chi_ne T _ _
  by_cases hg : KummerFunctionDenominator T m b X = 0
  · simp [hg]
  · field_simp

theorem kummerFunction_numerator_denominator_mem_sections {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hS0c : S0c)
    (m : ℕ) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (a b : T.M) (ha : T.IsFixedOverSubfield (k0 K k Ω) a) (hb : T.IsFixedOverSubfield (k0 K k Ω) b)
    (hma : m • a ∈ T.Λ) :
    KummerFunctionNumerator T m a b ∈ T.Sec (k0 K k Ω) (m ^ 2) (m • b) ∧ KummerFunctionDenominator T m b ∈ T.Sec (k0 K k Ω) (m ^ 2) (m • b) := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hS := hS0c p K k Ω hp hU h T hT _ hk0
  refine ⟨?_, hS.2 m b hm hpm hb⟩
  have h1 := hS.2 m (b + a) hm hpm (fx_add_of_fx hb ha)
  have hy : -(m • a) ∈ T.Λ := T.Λ.neg_mem hma
  have hyF : T.IsFixedOverSubfield (k0 K k Ω) (-(m • a)) := fx_neg_of_fx (fx_nsmul_of_fx m ha)
  have h2 := (hS.1 (m ^ 2) (m • (b + a)) 0 _ (by nlinarith) (fx_nsmul_of_fx m (fx_add_of_fx hb ha))
    (fun σ _ => smul_zero σ) h1).2.1 _ hy hyF
  have e1 : m • (b + a) + -(m • a) = m • b := by rw [smul_add]; abel
  rw [e1] at h2
  convert h2 using 1
  funext X
  unfold KummerFunctionNumerator
  rw [TranslationPreservesSections.χx_neg_left T hma, div_eq_mul_inv, mul_comm]
  simp only [add_assoc]

end PadicSections.G
