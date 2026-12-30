import Gln.ArtinConjecture.GaloisFields.Analysis.KoszulVinberg.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.KoecherVinbergHomogeneity
open ArtinGalois.TFanR ArtinGalois.TFan MeasureTheory
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma openDualCone_smul (Ω : Set E) {t : ℝ} (ht : 0 < t) (ξ : E) : t • ξ ∈ openDualCone Ω ↔ ξ ∈ openDualCone Ω := by
  simp only [openDualCone, Set.mem_ofPred_eq, real_inner_smul_left, mul_pos_iff_of_pos_left ht]

lemma smul_dual (Ω : Set E) {t : ℝ} (ht : 0 < t) :
    t • ((coord E).symm ⁻¹' openDualCone Ω) = (coord E).symm ⁻¹' openDualCone Ω := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', Set.mem_preimage, Set.mem_preimage, map_smul,
    openDualCone_smul Ω (inv_pos.mpr ht)]

lemma koszulVinberg_smul (Ω : Set E) (x : E) {t : ℝ} (ht : 0 < t) :
    kv Ω (t • x) = t ^ (-(Module.finrank ℝ E : ℝ)) * kv Ω x := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (fun y => Real.exp (-inner ℝ ((coord E).symm y) (x))) ((coord E).symm ⁻¹' openDualCone Ω) ht
  rw [smul_dual Ω ht, finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [Real.rpow_neg ht.le, Real.rpow_natCast]
  unfold kv
  rw [← h]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]

end ArtinGaloisProofs.KoecherVinbergHomogeneity

namespace ArtinGalois.TFanR

theorem koszulVinbergHomogeneous_holds : ArtinGalois.TFanR.KoszulVinbergHomogeneous := by
  unfold ArtinGalois.TFanR.KoszulVinbergHomogeneous
  intro E _ _ _ Ω _ x _ t ht
  exact ArtinGaloisProofs.KoecherVinbergHomogeneity.koszulVinberg_smul Ω x ht

end ArtinGalois.TFanR
