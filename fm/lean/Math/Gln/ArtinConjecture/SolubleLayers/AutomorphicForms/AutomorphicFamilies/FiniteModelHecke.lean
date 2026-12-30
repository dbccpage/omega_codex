import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Main
namespace ArtinSoluble.X.Fr
open ArtinGalois.Fam

set_option maxHeartbeats 800000 in
theorem FinModelH_of (h : FinModelHG) : FinModelH := by
  intro a1 a2 a3 a4 B D c W0 C b1 b2 b3 n χ f c1 c2 c3 c4 c5 c6 I d1 d2 d3
  obtain ⟨π, hπ, c0, H⟩ := h a1 a2 a3 a4 adUniqEx_holds permUniqEx_holds B D c W0 C b1 b2 b3 n χ f c1 c2 c3 c4 c5 c6 I d1 d2 d3
  refine ⟨π, hπ, c0, fun cc le o => ?_⟩
  obtain ⟨rk, d, ι, κ, u, v, t, hu, hv, ht, f1, f2, dd, bd, cm, red, e, he⟩ := H cc le o
  refine ⟨rk, d, ι, κ, u, v, fun x => t (.inl x), hu, hv, fun x => ht (.inl x), f1, f2, dd, bd, ?_, fun m => ?_, e,
    fun i => ⟨(he i).1, (he i).2.1, (he i).2.2.1⟩⟩
  · rintro x (y | y)
    exacts [cm x (.inl y), cm x (.inr (.inl y))]
  · obtain ⟨F, hF, a, b⟩ := red m
    exact ⟨F, hF, a, fun x => b (.inl x)⟩

end ArtinSoluble.X.Fr
