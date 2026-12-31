import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity

noncomputable section

open Classical

namespace PadicSections.G.WeilPairingBilinear

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem weilPairing_add_left {n : ℕ} {A A' B : T.M} (hA : n • A ∈ T.Λ) (hA' : n • A' ∈ T.Λ)
    (hB : n • B ∈ T.Λ) : T.ee n (A + A') B = T.ee n A B * T.ee n A' B := by
  simp only [ThetaVarietyData.ee, smul_add]
  rw [chi_add_left T hA hA', chi_add_right T hB]
  have h1 := chi_ne_zero T (n • B) A
  have h2 := chi_ne_zero T (n • B) A'
  field_simp

theorem weilPairing_add_right₂ {n : ℕ} {A A' B : T.M} (hA : n • A ∈ T.Λ) (hA' : n • A' ∈ T.Λ)
    (hB : n • B ∈ T.Λ) : T.ee n B (A + A') = T.ee n B A * T.ee n B A' := by
  simp only [ThetaVarietyData.ee, smul_add]
  rw [chi_add_left T hA hA', chi_add_right T hB]
  have h1 := chi_ne_zero T (n • A) B
  have h2 := chi_ne_zero T (n • A') B
  field_simp

theorem weilPairing_eq_one_of_mem_lattice {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {n : ℕ} {A B : T.M} (hA : n • A ∈ T.Λ) (hB : B ∈ T.Λ) :
    T.ee n A B = 1 ∧ T.ee n B A = 1 := by
  have e : T.χx (n • B) A = T.χx (n • A) B := by
    rw [chi_swap T hB n A, chi_symm hT hB hA]
  simp only [ThetaVarietyData.ee, e]
  exact ⟨div_self (chi_ne_zero T _ _), div_self (chi_ne_zero T _ _)⟩

theorem weilPairing_pow_eq_one {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {n : ℕ} {A B : T.M} (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) :
    T.ee n A B ^ n = 1 := by
  simp only [ThetaVarietyData.ee, div_pow]
  rw [← chi_nsmul_right T hA, ← chi_nsmul_right T hB, chi_symm hT hA hB]
  exact div_self (chi_ne_zero T _ _)

theorem weilPairing_self (n : ℕ) (A : T.M) : T.ee n A A = 1 := by
  simp only [ThetaVarietyData.ee]
  exact div_self (chi_ne_zero T _ _)

theorem weilPairing_mul_level (m n : ℕ) {A B : T.M} (hB : n • B ∈ T.Λ) :
    T.ee (m * n) A B = T.ee n (m • A) B := by
  simp only [ThetaVarietyData.ee]
  have e1 : (m * n) • A = n • m • A := by rw [smul_smul, mul_comm]
  have e2 : (m * n) • B = m • n • B := by rw [smul_smul]
  rw [e1, e2, chi_swap T hB m A]

theorem tr_comm (n : ℕ) {A B : T.M} (hA : n • A ∈ T.Λ) (hB : n • B ∈ T.Λ) (f : T.M → Ω) :
    T.Tr n A (T.Tr n B f) = T.ee n B A ^ (((-1 : ℤˣ) : ℤ)) • T.Tr n B (T.Tr n A f) := by
  funext X
  simp only [ThetaVarietyData.Tr, ThetaVarietyData.ee, Pi.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, zpow_neg,
    zpow_one]
  rw [chi_add_right T hB, chi_add_right T hA, add_right_comm X A B]
  have h1 := chi_ne_zero T (n • A) X
  have h2 := chi_ne_zero T (n • B) X
  have h3 := chi_ne_zero T (n • A) B
  have h4 := chi_ne_zero T (n • B) A
  field_simp

end PadicSections.G.WeilPairingBilinear
