import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
  [TopologicalSpace F] {ρ : H0 →* MulAut F} {V : Subgroup F}

theorem action_apply_inv_apply (σ : H0) (u : F) : ρ σ (ρ σ⁻¹ u) = u := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem action_inv_apply_apply (σ : H0) (u : F) : ρ σ⁻¹ (ρ σ u) = u := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem transport_char_inv (σ : H0) (hkeep : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V) (ψ ψ' : V →* ℂ_[p]ˣ)
    (hrel : ∀ v : V, ∀ hv : ρ σ (v : F) ∈ V, (ψ' ⟨ρ σ (v : F), hv⟩ : ℂ_[p]) =
      (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p])) :
    (∀ u : F, ρ σ⁻¹ u ∈ V ↔ u ∈ V) ∧
    ∀ v : V, ∀ hv : ρ σ⁻¹ (v : F) ∈ V, (ψ ⟨ρ σ⁻¹ (v : F), hv⟩ : ℂ_[p]) =
      ((σ⁻¹ : H0) : padicInertiaSubgroup p) • (ψ' v : ℂ_[p]) := by
  have hk : ∀ u : F, ρ σ⁻¹ u ∈ V ↔ u ∈ V := fun u => by
    rw [← hkeep (ρ σ⁻¹ u), action_apply_inv_apply]
  refine ⟨hk, fun v hv => ?_⟩
  have h := hrel ⟨ρ σ⁻¹ (v : F), hv⟩ ((hkeep _).2 hv)
  rw [show (⟨ρ σ ((⟨ρ σ⁻¹ (v : F), hv⟩ : V) : F), (hkeep _).2 hv⟩ : V) = v from
    Subtype.ext (action_apply_inv_apply (ρ := ρ) σ v)] at h
  rw [h, Subgroup.coe_inv, inertia_inv_smul_smul]

theorem c4chi_conj (s t : padicInertiaSubgroup p) (k : ℤ) :
    cyclotomicCharPow p (s⁻¹ * t * s) k = cyclotomicCharPow p t k := by
  have : inertiaCyclotomicChar p (s⁻¹ * t * s) = inertiaCyclotomicChar p t := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (inertiaCyclotomicChar p s), ← mul_assoc, mul_inv_cancel,
      one_mul]
  simp only [cyclotomicCharPow, this]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
