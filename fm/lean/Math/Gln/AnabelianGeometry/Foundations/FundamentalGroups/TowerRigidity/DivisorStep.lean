import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.KummerReduction

noncomputable section

namespace PadicSections.G

open B

private theorem genRigDiv_push {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F)
    {f : F} {E : HDiv K F} (hE : IsDivOf K F f E) : IsDivOf K F (s.σ f) (HDiv.push s E) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hE V _ (IsUnif.of_push s V ht)

theorem genRigDiv : DivisorOfCocycleFactor := by
  intro K F _ _ _ s m hm f h D hf hfD hsf W t ht
  have e1 := genRigDiv_push s hfD W t ht
  rw [hsf, map_mul, map_pow, map_nsmul, hfD W t ht] at e1
  have ht0 := Voc_unif_ne_zero W ht
  have e3 : W.1.valuation h ^ m * W.1.valuation t ^ ((m : ℤ) * D W) =
      W.1.valuation t ^ ((m : ℤ) * (HDiv.push s D) W) := by
    simpa [Finsupp.smul_apply, nsmul_eq_mul] using e1
  have e4 : W.1.valuation h ^ m = W.1.valuation t ^ ((m : ℤ) * (HDiv.push s D) W) /
      W.1.valuation t ^ ((m : ℤ) * D W) := by
    rw [← e3, mul_div_cancel_right₀ _ (zpow_ne_zero _ ht0)]
  have key : (W.1.valuation h) ^ m =
      (W.1.valuation t ^ ((HDiv.push s D - D) W)) ^ m := by
    rw [e4, ← zpow_sub₀ ht0, ← zpow_natCast (_ ^ _), ← zpow_mul, Finsupp.sub_apply]
    congr 1
    ring
  exact (pow_left_inj hm).mp key

end PadicSections.G
