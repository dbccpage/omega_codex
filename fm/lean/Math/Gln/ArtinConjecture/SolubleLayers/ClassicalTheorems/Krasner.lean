import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.AbsoluteGaloisGroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.FrobeniusAndInertia
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part23
namespace ArtinSoluble.ClassicalResults

theorem krasner (v : QPlace) (n : ℕ) : ∃ N : Subgroup GQ, IsOpen (N : Set GQ) ∧
    ∀ U : Subgroup GQ, U.Normal → IsOpen (U : Set GQ) → U.index ≤ n → v.D ⊓ N ≤ U := open ComplementsTheory in by
  have := FrobeniusInertiaGalois₂.nf ⊥
  obtain ⟨N, hN, H⟩ := LocalCyclicSolvable.locFin_holds ⊥ v.ideal n v.isMaximal
  refine ⟨FrobeniusInertiaGalois₂.Gal N, FrobeniusInertiaGalois₂.isOpen_Gal N, fun U _ hU hi g hg => ?_⟩
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨M, hM, e⟩ := GQ.exists_field hU
  exact (QuotientGroup.eq_one_iff g).1 (H (GQ ⧸ U) QuotientGroup.mk hi (fun _ _ _ _ => rfl)
    ⟨M, hM, fun x _ hx => (QuotientGroup.eq_one_iff x).2 (e.le hx)⟩ g
    ⟨⟨v.D_eq.le hg.1, FrobeniusInertiaGalois₂.Gal_bot g⟩, hg.2⟩)

end ArtinSoluble.ClassicalResults
