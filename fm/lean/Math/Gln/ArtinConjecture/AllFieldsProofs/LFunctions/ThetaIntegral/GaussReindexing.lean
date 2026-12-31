import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaIntegralCoordinateChange
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open ArtinSoluble.Z.K (Frac gauss gaussAt herm)
namespace ArtinAllFieldsLemmas.GaussThetaIntegralReindexing

theorem herm_sub {J J' : Type} [Fintype J] [Fintype J'] (o : J ≃ J') (H : Matrix J' J' ℂ) (z w : J → ℂ) :
    herm (H.submatrix o o) z w = herm H (z ∘ o.symm) (w ∘ o.symm) := by
  rw [herm, herm, submatrix_mulVec_equiv, comp_equiv_symm_dotProduct]; rfl

theorem gauss_re {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] (o : J ≃ J')
    (H : J' → Matrix J' J' ℂ) (α : Frac J') :
    gauss (fun j => (H (o j)).submatrix o o) (fun z u => α (z ∘ o.symm) (u ∘ o.symm)) = gauss H α := by
  have mp := volume_preserving_arrowCongr' o.symm (.refl ℝ) (.id _)
  rw [gauss, gauss, ← mp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  refine congrArg₂ (fun s (f : (J' → ℝ) → ℂ) => ∫ t in s, f t)
    (Set.ext fun t => o.forall_congr_right (q := (0 < t ·))) (funext fun t => ?_)
  show gaussAt _ _ (t ∘ o) = _
  have hs : ∑ j, ((t ∘ o) j : ℂ) • (H (o j)).submatrix o o = (∑ j, (t j : ℂ) • H j).submatrix o o := by
    ext; simp [Matrix.sum_apply, ← o.sum_comp]
  rw [gaussAt, gaussAt, hs, ← (o.arrowCongr (.refl ℂ)).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [← det_submatrix_equiv_self o, herm_sub]
  refine congrArg₂ (fun u (A : Matrix J J ℂ) => α (z ∘ o.symm) u * _ * A.det) ?_ ?_ <;>
    ext <;> simp [submatrix_mulVec_equiv] <;> rfl

end ArtinAllFieldsLemmas.GaussThetaIntegralReindexing

theorem ArtinAllFieldsProofs.Z.X.headGaussReindex_holds : ArtinAllFieldsProofs.Z.X.HeadGaussReindex := by
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussReindex
  intro J J' _ _ _ _ e H α
  exact ArtinAllFieldsLemmas.GaussThetaIntegralReindexing.gauss_re e.symm H α
