import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.M

theorem art : ART := by
  intro p _ M X Y hM hθ hc hex
  have hs := MonodromyResidueSums.sums PolarisedDeformation.hu.cheb p M X Y hM hθ hex
  have hrel := MonodromyResidueSums.rel_of_sum (H := Gal M) (L := kl p) p X Y (MonodromyResidueSums.res (Gal M)) hc fun h => by
    rw [Multiset.map_congr rfl fun θ hm => MonodromyResidueSums.res_apply (Gal M)
        (hθ θ (Multiset.mem_add.2 (Or.inl hm))).1 h,
      Multiset.map_congr (t := Y) rfl fun θ hm => MonodromyResidueSums.res_apply (Gal M)
        (hθ θ (Multiset.mem_add.2 (Or.inr hm))).1 h]
    exact hs h h.2
  refine hrel.mono fun a ha b hb hab g hg => ?_
  have h1 := DFunLike.congr_fun hab ⟨g, hg⟩
  rw [MonodromyResidueSums.res_apply _ (hθ a (Multiset.mem_add.2 (Or.inl ha))).1,
    MonodromyResidueSums.res_apply _ (hθ b (Multiset.mem_add.2 (Or.inr hb))).1] at h1
  exact Units.ext h1

end DworkFamily.M
