import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.AutomorphyFactorMultiples

noncomputable section

open Classical

namespace PadicSections.G.ThetaDescentRepresentative

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators PadicSections.G.ThetaMultiplierRationality PadicSections.G.ThetaCocycleIdentities

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem translation_relation_on_torsion (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L)
    (m : ℕ) (A : T.M) (f : T.M → Ω) (hfl : ∀ B ∈ T.TorsionPreimageSubgroup m, T.fl B ≤ k0 K k Ω)
    (hq : ∀ X, ∀ y ∈ T.Λ, f (X + y) = T.cx y ^ (m ^ 2) * T.χx y ((m ^ 2) • X + m • A) * f X)
    (htr : ∀ B ∈ T.TorsionPreimageSubgroup m, T.IsFixedOverSubfield L B → T.Tr (m ^ 2) B f = (T.cx (m • B) * T.χx (m • B) A) • f) :
    ∀ B ∈ T.TorsionPreimageSubgroup m, ∀ X, f (X + B) = T.χx ((m ^ 2) • B) X * (T.cx (m • B) * T.χx (m • B) A) * f X := by
  have hWr : ∀ B ∈ T.TorsionPreimageSubgroup m, T.IsFixedOverSubfield L B → W T m A B f = f := by
    intro B hB hF
    rw [W_eq (T := T), htr B hB hF, smul_smul]
    have e : (lam T m A B)⁻¹ * (T.cx (m • B) * T.χx (m • B) A) = 1 :=
      inv_mul_cancel₀ (lam_ne_zero (T := T) m A B)
    rw [e, one_smul]
  have hWl : ∀ y ∈ T.Λ, W T m A y f = f := by
    intro y hy
    rw [W_lat (T := T) m A hy f (fun X => hq X y hy)]
    have e : T.cx y ^ (m ^ 2) * T.χx y (m • A) / lam T m A y = 1 := by
      unfold lam
      rw [automorphyFactor_nsmul hT L hL hy, chi_swap T hy]
      exact div_self (mul_ne_zero (pow_ne_zero _ (c_ne_zero T y)) (chi_ne_zero T _ _))
    rw [e, one_smul]
  have hW : ∀ B ∈ T.TorsionPreimageSubgroup m, W T m A B f = f := by
    intro B hB
    have hBL : T.fl B ≤ L := le_trans (hfl B hB) (k0_le hU L hL)
    obtain ⟨y, hy, hFy⟩ := hT.o6b L hL B hBL
    have hB' : m • B ∈ T.Λ := hB
    have e := W_add (T := T) hT m A hB' (T.Λ.nsmul_mem hy m) f
    rw [hWl y hy, hWr (B + y) ((T.TorsionPreimageSubgroup m).add_mem hB (T.Λ.nsmul_mem hy m)) hFy] at e
    exact e.symm
  intro B hB X
  have e := congrFun (hW B hB) X
  simp only [W] at e
  have hne : T.χx ((m ^ 2) • B) X * lam T m A B ≠ 0 :=
    mul_ne_zero (chi_ne_zero T _ _) (lam_ne_zero (T := T) m A B)
  rw [div_eq_iff hne] at e
  rw [e]; unfold lam; ring

def descendedFunction (m : ℕ) (A : T.M) (f : T.M → Ω) (hs : ∀ Y : T.M, ∃ X : T.M, m • X - Y ∈ T.Λ)
    (Y : T.M) : Ω :=
  T.cx (Y - m • (hs Y).choose) * T.χx (Y - m • (hs Y).choose) (m • (hs Y).choose + A) *
    f (hs Y).choose

theorem descendedFunction_value_translate_eq (hT : T.IsThetaVariety p k h) (m : ℕ) (A : T.M) (f : T.M → Ω)
    (hE : ∀ B ∈ T.TorsionPreimageSubgroup m, ∀ X, f (X + B) = T.χx ((m ^ 2) • B) X * (T.cx (m • B) * T.χx (m • B) A) * f X)
    (X0 B y : T.M) (hB : m • B ∈ T.Λ) (hy : y ∈ T.Λ) :
    T.cx (y + m • B) * T.χx (y + m • B) (m • X0 + A) * f X0 =
      T.cx y * T.χx y (m • (X0 + B) + A) * f (X0 + B) := by
  rw [hE B hB X0, c_add hT hy hB, chi_add_left T hy hB, smul_add]
  have e : m • X0 + m • B + A = (m • X0 + A) + m • B := by abel
  rw [e, chi_add_right T hy (m • X0 + A) (m • B), chi_add_right T hB (m • X0) A, sq_smul T m B,
    chi_swap T hB m X0]
  ring

theorem descendedFunction_nsmul_add (hT : T.IsThetaVariety p k h) (m : ℕ) (A : T.M) (f : T.M → Ω)
    (hs : ∀ Y : T.M, ∃ X : T.M, m • X - Y ∈ T.Λ)
    (hE : ∀ B ∈ T.TorsionPreimageSubgroup m, ∀ X, f (X + B) = T.χx ((m ^ 2) • B) X * (T.cx (m • B) * T.χx (m • B) A) * f X)
    (X y : T.M) (hy : y ∈ T.Λ) :
    descendedFunction m A f hs (m • X + y) = T.cx y * T.χx y (m • X + A) * f X := by
  unfold descendedFunction
  have h0 : m • (hs (m • X + y)).choose - (m • X + y) ∈ T.Λ := (hs _).choose_spec
  generalize (hs (m • X + y)).choose = X0 at h0 ⊢
  have hB : m • (X - X0) ∈ T.Λ := by
    have e : m • (X - X0) = -(m • X0 - (m • X + y)) - y := by rw [smul_sub]; abel
    rw [e]; exact T.Λ.sub_mem (T.Λ.neg_mem h0) hy
  have e1 : m • X + y - m • X0 = y + m • (X - X0) := by rw [smul_sub]; abel
  rw [e1, descendedFunction_value_translate_eq hT m A f hE X0 (X - X0) y hB hy, add_sub_cancel]

end PadicSections.G.ThetaDescentRepresentative
