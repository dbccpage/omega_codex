import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.WeightedSums
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem span_eq_image_of_injective {l : ℕ} [Fact l.Prime] {W Z H : Type} [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W]
    [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup H] [Module ℚ_[l] H] (io : W →ₗ[ℚ_[l]] Z) (hinj : Function.Injective io)
    (V : Submodule ℚ_[l] Z) (hV : V = LinearMap.range io) (d : ℕ) (hd : Module.finrank ℚ_[l] W = 2 * d)
    (gW : Au l → Module.End ℚ_[l] W) (gZ : Au l → Module.End ℚ_[l] Z) (P : Au l → Prop) (χ : Au l → ℂ_[l])
    (hg : ∀ σ, P σ → ∀ w, gZ σ (io w) = io (gW σ w))
    (hdet : ∀ σ, P σ → algebraMap _ ℂ_[l] (LinearMap.det (gW σ)) = χ σ ^ d) {m : ℕ} (fq : Fin m → Z →ₗ[ℚ_[l]] H)
    (hind : LinearIndependent ℚ_[l] fun q => fq q ∘ₗ io) :
    FiniteDimensional ℚ_[l] V ∧ Module.finrank ℚ_[l] V = 2 * d ∧
    (∃ gV : Au l → V →ₗ[ℚ_[l]] V, ∀ σ, P σ → (∀ z, (gV σ z).1 = gZ σ z) ∧
      algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = χ σ ^ d) ∧
    LinearIndependent ℚ_[l] fun q => fq q ∘ₗ V.subtype := by
  let eqv : W ≃ₗ[ℚ_[l]] V := (LinearEquiv.ofInjective io hinj).trans (LinearEquiv.ofEq _ _ hV.symm)
  have heqv : ∀ w, (eqv w : Z) = io w := fun w => rfl
  have hfd : FiniteDimensional ℚ_[l] V := LinearEquiv.finiteDimensional eqv
  refine ⟨hfd, by rw [← LinearEquiv.finrank_eq eqv, hd], ⟨fun σ => eqv.conj (gW σ), fun σ hσ => ⟨fun z => ?_, ?_⟩⟩, ?_⟩
  · rw [LinearEquiv.conj_apply_apply, heqv]
    conv_rhs => rw [← eqv.apply_symm_apply z, heqv]
    exact (hg σ hσ _).symm
  · show algebraMap _ _ (LinearMap.det (eqv.conj (gW σ))) = _
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]; exact hdet σ hσ
  · let fL : (W →ₗ[ℚ_[l]] H) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] H) := (eqv.arrowCongr (LinearEquiv.refl ℚ_[l] H)).toLinearMap
    have hfL : LinearMap.ker fL = ⊥ := LinearMap.ker_eq_bot.mpr (eqv.arrowCongr (LinearEquiv.refl ℚ_[l] H)).injective
    have h := hind.map' fL hfL
    have heq : (fun q => fq q ∘ₗ V.subtype) = fL ∘ (fun q => fq q ∘ₗ io) := by
      funext q
      apply LinearMap.ext; intro v
      show fq q (v : Z) = fq q (io (eqv.symm v))
      rw [← heqv, LinearEquiv.apply_symm_apply]
    rw [heq]; exact h
end PadicSections.G.LocalCurveModels
