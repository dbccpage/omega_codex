import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.RiemannRochSpaceProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_effective_supported_inL_add {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (u : B.HPlace Ω F → F)
    (hu : ∀ V, B.IsUnif V (u V)) (f : F) (Df : B.HDiv Ω F) (hDf : B.IsDivOf Ω F f Df)
    (D : B.HDiv Ω F) (S : Finset (B.HPlace Ω F))
    (hout : ∀ V ∉ S, V.1.valuation f ≤ V.1.valuation (u V) ^ (-D V)) :
    ∃ Z : B.HDiv Ω F, 0 ≤ Z ∧ (∀ V ∉ S, Z V = 0) ∧ B.InL (D + Z) f := by
  have key : ∀ V ∉ S, -(D V) ≤ Df V := fun V hV =>
    le_of_zpow_le_zpow_of_lt_one (B.Voc_unif_ne_zero V (hu V)) (hu V).1 (by rw [← hDf V _ (hu V)]; exact hout V hV)
  have hsupp : ∀ V, max 0 (-(Df V) - D V) ≠ 0 → V ∈ S := by
    intro V hV
    by_contra hS
    apply hV
    have := key V hS
    exact max_eq_left (by omega)
  refine ⟨Finsupp.onFinset S (fun V => max 0 (-(Df V) - D V)) hsupp, fun V => ?_, fun V hV => ?_,
    fun V t ht => ?_⟩
  · rw [Finsupp.onFinset_apply]; exact le_max_left _ _
  · rw [Finsupp.onFinset_apply]; have := key V hV; exact max_eq_left (by omega)
  · rw [hDf V t ht]
    refine zpow_le_zpow_of_lt_one_of_le (B.Voc_unif_ne_zero V ht) ht.1 ?_
    rw [Finsupp.add_apply, Finsupp.onFinset_apply]
    have := le_max_right 0 (-(Df V) - D V)
    omega

theorem not_inL_sub_single_mul {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {X Y : B.HDiv Ω F}
    {f g : F} {V : B.HPlace Ω F} {u : F} (hu : B.IsUnif V u)
    (hfe : V.1.valuation f = V.1.valuation u ^ (-X V)) {Dg : B.HDiv Ω F}
    (hDg : B.IsDivOf Ω F g Dg) (hg : B.InL Y g) (hng : ¬ B.InL (Y - Finsupp.single V 1) g) :
    ¬ B.InL (X + Y - Finsupp.single V 1) (f * g) := by
  unfold B.InL at hng
  push_neg at hng
  obtain ⟨W, t, ht, hW⟩ := hng
  by_cases hWV : W = V
  swap
  · exfalso
    have e : (Y - Finsupp.single V 1 : B.HDiv Ω F) W = Y W := by
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hWV), sub_zero]
    rw [e] at hW
    exact absurd (hg W t ht) (not_le.2 hW)
  subst hWV
  have ht0 := B.Voc_unif_ne_zero W ht
  have h1 : -(Y W) ≤ Dg W := le_of_zpow_le_zpow_of_lt_one ht0 ht.1 (by rw [← hDg W t ht]; exact hg W t ht)
  have h2 : Dg W < -((Y - Finsupp.single W 1 : B.HDiv Ω F) W) := by
    by_contra hc
    push_neg at hc
    rw [hDg W t ht] at hW
    exact absurd (zpow_le_zpow_of_lt_one_of_le ht0 ht.1 hc) (not_le.2 hW)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h2
  intro hin
  have h3 := hin W t ht
  rw [map_mul, hfe, valuation_eq_of_isUnif₁₂ hu ht, hDg W t ht, ← zpow_add₀ ht0] at h3
  have h4 := le_of_zpow_le_zpow_of_lt_one ht0 ht.1 h3
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same] at h4
  omega

end PadicSections.G.Mv
