import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FiniteDegree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FundamentalIdentity

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pushforwardPullbackDegree_holds : PushforwardPullbackDegree := by
  intro k F E _ _ _ _ _ hk hF hE a D D' D'' hPu hPh
  haveI := hk
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  haveI : FiniteDimensional F E := finiteDimensional_of_funField_algHom hF hE a
  ext V
  obtain ⟨S, e, hS, he, hsum⟩ := sum_ramificationIndex_eq_finrank hF hE V
  have hW : ∀ W ∈ S, D' W = (e W : ℤ) * D V := by
    intro W hWS
    obtain ⟨-, hov, hr⟩ := he W hWS
    obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
    obtain ⟨u, hu⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hE W
    have h1 := hPu W V t u hov ht hu
    have h2 := hr t u ht hu
    change W.1.valuation (algebraMap F E t) ^ D V = _ at h1
    rw [h2, ← zpow_natCast, ← zpow_mul] at h1
    exact (valuation_uniformizer_zpow_injective₂ W hu h1).symm
  rw [hPh V, Finsupp.smul_apply, ← hsum, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_congr rfl (fun W h => (hW W h).symm)]
  unfold Finsupp.sum
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro W hW
    rw [Finset.mem_filter] at hW
    exact (hS W).2 hW.2
  · intro W hWS hWn
    rw [Finset.mem_filter, not_and] at hWn
    by_contra h0
    exact hWn (Finsupp.mem_support_iff.2 h0) ((hS W).1 hWS)

end PadicSections.G.Mv
