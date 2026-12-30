import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.QuasiPeriodicity

noncomputable section

open Classical

namespace PadicSections.G.ThetaTranslationOperators

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem c_ne_zero (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx
  split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

def lam (m : ℕ) (A B : T.M) : Ω := T.cx (m • B) * T.χx (m • B) A

def W (m : ℕ) (A B : T.M) (f : T.M → Ω) : T.M → Ω :=
  fun X => f (X + B) / (T.χx ((m ^ 2) • B) X * lam T m A B)

theorem lam_ne_zero (m : ℕ) (A B : T.M) : lam T m A B ≠ 0 :=
  mul_ne_zero (c_ne_zero T _) (chi_ne_zero T _ _)

theorem W_eq (m : ℕ) (A B : T.M) (f : T.M → Ω) :
    W T m A B f = (lam T m A B)⁻¹ • T.Tr (m ^ 2) B f := by
  funext X
  simp only [W, ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  ring

theorem sq_smul (m : ℕ) (B : T.M) : (m ^ 2) • B = m • (m • B) := by
  rw [pow_two, mul_nsmul']

variable {T}

theorem W_add {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (m : ℕ) (A : T.M) {B B' : T.M} (hB : m • B ∈ T.Λ)
    (hB' : m • B' ∈ T.Λ) (f : T.M → Ω) :
    W T m A (B + B') f = W T m A B (W T m A B' f) := by
  funext X
  have hmB := T.Λ.nsmul_mem hB m
  have hmB' := T.Λ.nsmul_mem hB' m
  simp only [W, lam, sq_smul, smul_add]
  rw [chi_add_left T hmB hmB', chi_add_right T hmB', c_add hT hB hB', chi_add_left T hB hB',
    chi_swap T hB' m B, chi_symm hT hB' hB, add_assoc]
  have h1 := chi_ne_zero T (m • m • B) X
  have h2 := chi_ne_zero T (m • m • B') X
  have h3 := chi_ne_zero T (m • B) (m • B')
  have h4 := c_ne_zero T (m • B)
  have h5 := c_ne_zero T (m • B')
  have h6 := chi_ne_zero T (m • B) A
  have h7 := chi_ne_zero T (m • B') A
  field_simp

def g (m : ℕ) (A b : T.M) : T.M → Ω := fun X => T.ϑ (m • X + A + b) / T.χx (m • b) X

theorem W_g {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (m : ℕ) (A : T.M) {B b : T.M} (hB : m • B ∈ T.Λ)
    (hb : m • b ∈ T.Λ) :
    W T m A B (g m A b) = T.ee m B b • g m A b := by
  funext X
  simp only [W, g, lam, ThetaVarietyData.ee, Pi.smul_apply, smul_eq_mul, sq_smul]
  have e : m • (X + B) + A + b = (m • X + A + b) + m • B := by rw [smul_add]; abel
  rw [e, theta_add hT hB, chi_add_right T hB, chi_add_right T hB, chi_add_right T hb,
    chi_swap T hB m X]
  have h1 := chi_ne_zero T (m • B) (m • X)
  have h2 := chi_ne_zero T (m • b) X
  have h3 := chi_ne_zero T (m • b) B
  have h4 := c_ne_zero T (m • B)
  have h6 := chi_ne_zero T (m • B) A
  field_simp

theorem W_lat (m : ℕ) (A : T.M) {y : T.M} (hy : y ∈ T.Λ) (f : T.M → Ω)
    (hf : ∀ X, f (X + y) = T.cx y ^ (m ^ 2) * T.χx y ((m ^ 2) • X + m • A) * f X) :
    W T m A y f = (T.cx y ^ (m ^ 2) * T.χx y (m • A) / lam T m A y) • f := by
  funext X
  simp only [W, Pi.smul_apply, smul_eq_mul, hf, chi_add_right T hy, chi_swap T hy]
  have h1 := chi_ne_zero T y ((m ^ 2) • X)
  have h2 := lam_ne_zero T m A y
  field_simp

end PadicSections.G.ThetaTranslationOperators
