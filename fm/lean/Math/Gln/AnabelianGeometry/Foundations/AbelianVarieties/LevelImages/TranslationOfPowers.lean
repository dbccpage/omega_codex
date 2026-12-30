import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical

namespace PadicSections.G.TranslationOfPowers

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem tr_tr {n : ℕ} {A B : T.M} (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) (g : T.M → Ω) :
    T.Tr n A (T.Tr n B g) = (T.χx (n • B) A)⁻¹ • T.Tr n (A + B) g := by
  funext X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul, smul_add]
  rw [chi_add_right T hB, chi_add_left T hA hB, add_assoc]
  have h1 := chi_ne_zero T (n • A) X
  have h2 := chi_ne_zero T (n • B) X
  have h3 := chi_ne_zero T (n • B) A
  field_simp

theorem tr_lat {n : ℕ} {A' B y : T.M} (hB : n • B ∈ T.Λ) (hy : y ∈ T.Λ) (g : T.M → Ω)
    (hper : ∀ X, ∀ y ∈ T.Λ, g (X + y) = T.cx y ^ n * T.χx y (n • X + A') * g X) :
    T.Tr n (B + y) g = (T.cx y ^ n * T.χx y (n • B + A')) • T.Tr n B g := by
  funext X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul, smul_add]
  have hny : n • y ∈ T.Λ := T.Λ.nsmul_mem hy n
  rw [← add_assoc, hper (X + B) y hy, chi_add_left T hB hny, chi_swap T hy n X]
  have e : n • (X + B) + A' = n • X + (n • B + A') := by rw [smul_add, add_assoc]
  rw [e, chi_add_right T hy, chi_nsmul_right T hy]
  have h1 := chi_ne_zero T (n • B) X
  have h2 := chi_ne_zero T y X
  field_simp

theorem tr_pow {ν r : ℕ} {w : T.M} (hw : ν • w ∈ T.Λ) {f : T.M → Ω} {a : Ω}
    (ha : T.Tr ν w f = a • f) :
    T.Tr (r * ν) w (fun Y => f Y ^ r) = a ^ r • fun Y => f Y ^ r := by
  funext X
  have hX := congrFun ha X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at hX ⊢
  have h1 := chi_ne_zero T (ν • w) X
  have e : f (X + w) = a * f X * T.χx (ν • w) X := by
    rw [← hX]; field_simp
  rw [e, mul_smul, chi_nsmul_left T hw]
  have h2 : T.χx (ν • w) X ^ r ≠ 0 := pow_ne_zero _ h1
  field_simp
  ring

end PadicSections.G.TranslationOfPowers
