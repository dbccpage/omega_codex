import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

noncomputable def ConjDerivation₂ {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (d : Derivation Ω C.F C.F) :
    Derivation Ω C.F C.F where
  toFun f := γ.symm (d (γ f))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    simp

theorem conjDerivation₂_apply {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (d : Derivation Ω C.F C.F) (f : C.F) :
    ConjDerivation₂ γ d f = γ.symm (d (γ f)) := rfl

theorem charP_functionField_of_um (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) : CharP C.F p := by
  haveI := hU.1
  exact charP_of_injective_algebraMap (algebraMap K C.F).injective p

theorem derivation_sum_pow_mul_pow {C : Cv K Ω} (p : ℕ) [CharP C.F p] (d : Derivation Ω C.F C.F) (τ : C.F)
    (a : Fin p → C.F) : d (∑ i, a i ^ p * τ ^ (i : ℕ)) =
      d τ * ∑ i : Fin p, a i ^ p * (((i : ℕ) : C.F) * τ ^ ((i : ℕ) - 1)) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [CharP.cast_eq_zero, zero_smul, nsmul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  ring

theorem derivation_eq_mul_dr (hDe2 : DerivationStatementTwo) (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (d : Derivation Ω C.F C.F) (f : C.F) : d f = d Δ.t₀ * Δ.dr f := by
  haveI := charP_functionField_of_um p k hU C
  obtain ⟨a, ha, -⟩ := (hDe2 p K k Ω hp hU C hC Δ).2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  rw [ha, derivation_sum_pow_mul_pow p d, derivation_sum_pow_mul_pow p Δ.dr, Δ.h₁, one_mul]

section Sh
variable (hDe2 : DerivationStatementTwo) (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
include hDe2 hp hU hC

theorem dr_algEquiv_chain_rule (γ : C.F ≃ₐ[Ω] C.F) (f : C.F) :
    Δ.dr (γ f) = γ (Δ.dr f) * Δ.dr (γ Δ.t₀) := by
  have h := derivation_eq_mul_dr hDe2 p k hp hU C hC Δ (ConjDerivation₂ γ Δ.dr) f
  simp only [conjDerivation₂_apply] at h
  have h2 := congrArg γ h
  simp only [AlgEquiv.apply_symm_apply, map_mul] at h2
  rw [h2, mul_comm]

theorem sh_mul_eq_sh_sh (γ₂ γ : C.F ≃ₐ[Ω] C.F) (h : C.F) :
    Δ.sh (γ₂ * γ) h = Δ.sh γ₂ (Δ.sh γ h) := by
  simp only [CoordinateDerivation₂.sh, AlgEquiv.mul_apply, map_mul]
  rw [dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ₂ (γ Δ.t₀)]
  ring

theorem sh_dr_eq_dr_apply (γ : C.F ≃ₐ[Ω] C.F) (f : C.F) : Δ.sh γ (Δ.dr f) = Δ.dr (γ f) := by
  rw [CoordinateDerivation₂.sh, dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ f]

theorem sh_dl_eq_dl_apply (γ : C.F ≃ₐ[Ω] C.F) (f : C.F) : Δ.sh γ (Δ.dl f) = Δ.dl (γ f) := by
  simp only [CoordinateDerivation₂.sh, CoordinateDerivation₂.dl, map_div₀]
  rw [dr_algEquiv_chain_rule hDe2 p k hp hU hC Δ γ f]
  ring

end Sh

theorem sh_one_eq_self {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (h : C.F) : Δ.sh 1 h = h := by
  simp [CoordinateDerivation₂.sh, Δ.h₁]

theorem sh_map_add {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F) (h h' : C.F) :
    Δ.sh γ (h + h') = Δ.sh γ h + Δ.sh γ h' := by
  simp [CoordinateDerivation₂.sh, add_mul]

theorem sh_pow_mul_eq {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F) (n : ℕ) (f h : C.F) :
    Δ.sh γ (f ^ n * h) = (γ f) ^ n * Δ.sh γ h := by
  simp [CoordinateDerivation₂.sh, mul_assoc]

end PadicSections.G.Mv
