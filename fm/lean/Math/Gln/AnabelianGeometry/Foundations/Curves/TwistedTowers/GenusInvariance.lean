import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.ResidueDegree
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

namespace PadicSections.G.GenusTransportEquiv

open PadicSections.B PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport PadicSections.G.ResidueDegreeTransport

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

theorem hdeg (D : HDiv k F) : HDiv.deg (dm e σ he D) = HDiv.deg D := by
  unfold HDiv.deg
  rw [divisorMap_eq_mapDomain, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [deg_eq]

theorem divisorMap_surjective₂ (D' : HDiv k F') : ∃ D : HDiv k F, dm e σ he D = D' :=
  ⟨Finsupp.equivMapDomain (hq e σ he).symm D', by ext W; simp [divisorMap_apply, Finsupp.equivMapDomain_apply]⟩

include e σ he in
theorem genus_iff (g : ℤ) : IsGenus k F g ↔ IsGenus k F' g := by
  constructor
  · rintro ⟨h1, D, hD⟩
    refine ⟨fun D' => ?_, dm e σ he D, by rw [hdeg, finrank_riemannRochSpace_divisorMap, hD]⟩
    obtain ⟨D, rfl⟩ := divisorMap_surjective₂ e σ he D'
    rw [finiteDimensional_riemannRochSpace_divisorMap_iff, hdeg, finrank_riemannRochSpace_divisorMap]; exact h1 D
  · rintro ⟨h1, D', hD⟩
    obtain ⟨D, rfl⟩ := divisorMap_surjective₂ e σ he D'
    refine ⟨fun D => ?_, D, by rw [← hdeg e σ he, ← finrank_riemannRochSpace_divisorMap e σ he, hD]⟩
    have := h1 (dm e σ he D)
    rwa [finiteDimensional_riemannRochSpace_divisorMap_iff, hdeg, finrank_riemannRochSpace_divisorMap] at this

include e σ he in
theorem nhk_iff_of_semilinear_equiv : PadicSections.G.Mv.NHk k F ↔ PadicSections.G.Mv.NHk k F' := by
  unfold PadicSections.G.Mv.NHk
  constructor
  · intro h g hg
    obtain ⟨h3, h4⟩ := h g ((genus_iff e σ he g).2 hg)
    refine ⟨h3, fun D' hD' => ?_⟩
    obtain ⟨D, rfl⟩ := divisorMap_surjective₂ e σ he D'
    rw [finrank_riemannRochSpace_divisorMap]; rw [hdeg] at hD'; exact h4 D hD'
  · intro h g hg
    obtain ⟨h3, h4⟩ := h g ((genus_iff e σ he g).1 hg)
    refine ⟨h3, fun D hD => ?_⟩
    rw [← finrank_riemannRochSpace_divisorMap e σ he]; exact h4 _ (by rw [hdeg]; exact hD)

end PadicSections.G.GenusTransportEquiv
