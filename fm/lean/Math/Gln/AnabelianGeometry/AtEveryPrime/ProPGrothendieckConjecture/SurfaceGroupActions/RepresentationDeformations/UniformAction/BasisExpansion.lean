import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasisExpansion
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace

theorem basisDualToPoints_holds_atEveryPrime : BasisDualToPointsAtEveryPrime := by
  intro p _ X W hfd hW
  obtain ⟨d, φ, x, hsp, hdu, hbd⟩ := exists_basis_dual_to_points_norm_le_one W (fun f hf => (hW f hf).1)
  have hφW : ∀ i, φ i ∈ W := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hexp : ∀ g ∈ W, ∀ q, g q = ∑ k, g (x k) * φ k q := fun g hg => eq_sum_mul_of_dual_to_points φ x hdu (hsp.symm ▸ hg)
  have hcomp : ∀ i e, (φ i ∘ X.κ e) ∈ W := fun i e => (hW _ (hφW i)).2 e
  have hcont : ∀ i, Continuous (φ i) := fun i => (hW _ (hφW i)).1
  let ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p] :=
    { toFun := fun e => Matrix.of fun k i => φ i (X.κ e⁻¹ (x k))
      map_one' := by
        ext k i
        simp only [inv_one, map_one, MulAut.one_apply, Matrix.of_apply, hdu, Matrix.one_apply]
        exact if_congr eq_comm rfl rfl
      map_mul' := fun e e' => by
        ext k i
        simp only [Matrix.of_apply, Matrix.mul_apply, _root_.mul_inv_rev, map_mul, MulAut.mul_apply]
        have h1 := hexp _ (hcomp i e'⁻¹) (X.κ e⁻¹ (x k))
        simp only [Function.comp] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _ }
  have hρc : Continuous ρ := by
    refine continuous_matrix fun k i => ?_
    exact (hcont i).comp (X.con.2.2.comp (continuous_inv.prodMk continuous_const))
  refine ⟨d, ρ, φ, x, ⟨hρc, fun i => ⟨hcont i, fun e q => ?_⟩⟩, hsp, hdu, hbd⟩
  have h1 := hexp _ (hcomp i e⁻¹) q
  simp only [Function.comp] at h1
  exact h1

end ProPGrothendieck.SurfaceGroupOuterActions.C
