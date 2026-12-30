import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Filter
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open BaseChangeAndInduction.G BaseChangeAndInduction.InductionLocalClassLemmas
theorem localIdentity_goodPlace : InductionGoodLocalFactors := by
  intro k k' _ _ _ s σ η C _ b n hn ρ T c ub G PK PdK εK J v hv P Pd ε L t
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have g1 : G1L := BaseChangeAndInduction.Main.g1L
  have P' : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have hd : Nat.Prime 2 := Nat.prime_two
  obtain ⟨uρ, uT, W, X, c0, c1, loc, -⟩ := G
  have hg := (Ai.dat_gen P' gl C hd b v hv).1
  by_cases hs : SplitIn C.le v
  · have cv1 : c v = 1 := c_split gl P' C hd hs ρ T hn X (c v) (loc v 1 continuous_const)
    have per := fun (w : AutomorphicTensorProduct.Pl k') (m : w ∈ ov C.le v) =>
      local_factors_prod_of_split gl P' C hd (BaseChangeAndInduction.mem_placesOver₆.1 m) hs ρ T hn X b (Pf := P) (Pdf := Pd) (εf := ε)
        (fun a h => hg a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (fun a h => L a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (J w)
    have ev : ∀ w ∈ ov C.le v, ∀ Q : Polynomial ℂ, evq w Q t = evq v Q t := fun w m Q => by
      have hu := BaseChangeAndInduction.mem_placesOver₆.1 m
      have hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by
        rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w, hu, fd_split P' C hd hu hs, pow_one]
      simp only [evq, hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).2.1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod, cv1, one_pow, one_mul]
      exact Finset.prod_congr rfl fun w m => (congrFun (per w m).2.2 t).symm
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P' C hd v).1 hs
    have sph := (hv.resolve_left hs) w (by rw [hw]; exact Finset.mem_singleton_self w)
    have eD : Ai.Dat C.le η 2 b v = Ai.InductionLocalDatum C.le η 2 b v w := by simp [Ai.Dat, hw]
    rw [eD] at hg L ⊢
    simp only [hw, Finset.prod_singleton]
    obtain ⟨e1, e2, e3⟩ := local_identity_at_nonsplit_place gl g1 C hd hw hs ρ hn uρ T uT (c v) (c0 v) (loc v) b sph hg L (J w) t
    refine ⟨e1, e2, ?_⟩
    rw [e3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (c0 v), one_pow, one_mul]
end TotallyRealFunctoriality
