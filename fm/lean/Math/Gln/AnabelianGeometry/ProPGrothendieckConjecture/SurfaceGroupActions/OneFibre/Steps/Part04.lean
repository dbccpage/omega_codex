import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GeometricPart

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem oneFibre_G2_holds : G2 := by
  rintro p _ Y k _ _ _ F E _ _ _ _ _ _ _ _ j π κ - - ⟨η⟩ j1 j2 - - j3 j4 ⟨Ω, _, _, _, M, θ, i, hC, ic, is, ik, ie⟩
  have : CharZero F := (algebraMap F k).charZero
  have := hC.2.2.2.1
  have hn := Ge_normal₃ M
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom j1 j2 j3 ic is ik ie
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_tower_embedding_compatible_with_automorphisms Y η ι.toRingEquiv hC ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩ h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  refine ⟨T, t1, fun e => ?_⟩
  obtain ⟨s, rfl⟩ := is e
  obtain ⟨τ, hτ⟩ := t4 s
  refine ⟨τ, fun c => ε.injective ?_, fun d z => ε.injective ?_, by simp⟩
  · rw [hτ, t2, t2, ie]
  · obtain ⟨v, rfl⟩ := h2 d
    have : κ (i s) (h v) = h ⟨s * v.1 * s⁻¹, hn.conj_mem _ v.2 s⟩ := j2 (by simp [j4, hh])
    rw [hτ, t3, this, t3, hτ]
    simp
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
