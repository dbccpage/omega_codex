import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
theorem exponentialCalculus_holds : ExpCalc := by
  refine ⟨fun g X d => ?_, fun g X Y d d' ex ex' φ D h h' hD v => ?_, fun g X d ex v h hv => ?_⟩
  · obtain ⟨Γ, e, H⟩ := Un.ex_unif X
    obtain ⟨ℓ, l⟩ := UnitarySimilitudeShimura.un0.1 g X d Γ e H
    exact ⟨(Un.pt H).comp ℓ.toLinearMap.toAddMonoidHom, Γ, e, ℓ, H, l, fun v => Un.pt_val H _⟩
  · obtain ⟨Γ, e, ℓ, H, l, hx⟩ := h
    obtain ⟨Γ', e', ℓ', H', l', hx'⟩ := h'
    apply Subtype.ext
    have := UnitarySimilitudeShimura.un0.2 g g X Y d d' Γ e Γ' e' ℓ ℓ' φ D H H' l l' hD v
    rw [Hom.app_val, hx, hx']
    exact this.symm
  · obtain ⟨Γ, e, ℓ, H, l, hx⟩ := h
    have key : ∀ u, ex u = 0 → ℓ u ∈ Γ := fun u hu => (Un.pt_zero H).1 (by
      have : Un.pt H (ℓ u) = ex u := Subtype.ext ((Un.pt_val H _).trans (hx u).symm)
      rw [this, hu])
    have h0 : ℓ v = 0 := Un.lat_zero H.lat fun n hn => ⟨ℓ ((n : ℂ)⁻¹ • v), key _ (hv n hn), by
      rw [map_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]⟩
    simpa using h0
end UnitaryShimuraModels.PeriodMap₃
