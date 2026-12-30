import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightBasesRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TraceOfWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.GaloisActionTorsionPoint

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem vecMul_fibreMatrix_rows {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) {d : ℕ} (g : Fin d → V) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsLocallyConstant ψ) (n : ℕ) (hψn : ∀ v, ψ v ^ (p ^ n) = 1)
    (H : Subgroup (padicInertiaSubgroup p)) (hHH0 : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V)
    (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d))
    (hA3 : ∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ φ ∈ crossedHomSubmodule p V ψ, ∀ j,
      φ ⟨ρ σ (g j : F), (hK σ hσ (g j : F)).2 (g j).2⟩ =
        ∑ i, φ (g i) * AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries p (fun k => (ψ (g k) : ℂ_[p]) - 1) (U σ i j))
    (hchi : ∀ σ ∈ H, (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1)
    (hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p])) :
    (∀ σ ∈ H, Matrix.vecMul (fun j => (ψ (g j) : ℂ_[p]) - 1)
        (Matrix.of (AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.fibreMatrix p U (fun k => (ψ (g k) : ℂ_[p]) - 1) σ)) =
          (fun j => (ψ (g j) : ℂ_[p]) - 1) ∧
        ∀ j, σ • ((ψ (g j) : ℂ_[p]) - 1) = (ψ (g j) : ℂ_[p]) - 1) ∧
    ∀ (φ : V → ℂ_[p]) (k : ℤ) (H' : Subgroup (padicInertiaSubgroup p)), φ ∈ crossedHomSubmodule p V ψ →
      (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' → twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ) →
      ∃ c : padicInertiaSubgroup p → ℂ_[p], ∀ σ ∈ H ⊓ H',
        Matrix.vecMul (fun j => φ (g j))
            (Matrix.of (AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.fibreMatrix p U (fun k => (ψ (g k) : ℂ_[p]) - 1) σ)) =
          cyclotomicCharPow p σ k • (fun j => σ • φ (g j)) + c σ • fun j => (ψ (g j) : ℂ_[p]) - 1 := by
  classical
  have hfix : ∀ σ ∈ H, ∀ v : V, σ • (ψ v : ℂ_[p]) = (ψ v : ℂ_[p]) := fun σ hσ v =>
    AbsoluteGrothendieck.SenDataFromTilt.J.smul_eq_of_pow_eq_one_of_isOneModPow (by rw [← Units.val_pow_eq_pow_val, hψn v, Units.val_one]) σ (hchi σ hσ)
  have hpsi := locallyConstant_char_sub_one_mem_crossedHomSubmodule V ψ hψ
  refine ⟨fun σ hσ => ⟨?_, fun j => ?_⟩, fun φ k H' hφ htw => ?_⟩
  · funext j
    have h := hA3 ⟨σ, hHH0 hσ⟩ hσ _ hpsi j
    simp only at h
    rw [hkeep ⟨σ, hHH0 hσ⟩ hσ, hfix σ hσ] at h
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.fibreMatrix]
    exact h.symm
  · rw [padicInertia_smul_sub, inertia_smul_one, hfix σ hσ]
  · have hex : ∀ (σ : padicInertiaSubgroup p) (hσ : σ ∈ H ⊓ H'), ∃ c : ℂ_[p], ∀ v : V,
        ∀ h : ρ (⟨σ, hHH0 hσ.1⟩ : H0) (v : F) ∈ V,
        φ ⟨ρ (⟨σ, hHH0 hσ.1⟩ : H0) (v : F), h⟩ -
          cyclotomicCharPow p σ k * (σ • φ v) = c * (σ • (ψ v : ℂ_[p]) - 1) := fun σ hσ =>
      twisted_difference_eq_mul_smul_char_sub_one ρ V ψ ⟨σ, hHH0 hσ.1⟩ (hK ⟨σ, hHH0 hσ.1⟩ hσ.1)
        (hkeep ⟨σ, hHH0 hσ.1⟩ hσ.1) φ hφ k (htw ⟨σ, hHH0 hσ.1⟩ hσ.2)
    refine ⟨fun σ => if h : σ ∈ H ⊓ H' then (hex σ h).choose else 0, fun σ hσ => ?_⟩
    funext j
    have h1 := (hex σ hσ).choose_spec (g j) ((hK ⟨σ, hHH0 hσ.1⟩ hσ.1 (g j : F)).2 (g j).2)
    have h2 := hA3 ⟨σ, hHH0 hσ.1⟩ hσ.1 φ hφ j
    rw [h2, hfix σ hσ.1 (g j)] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.fibreMatrix, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, dif_pos hσ]
    linear_combination h1

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
