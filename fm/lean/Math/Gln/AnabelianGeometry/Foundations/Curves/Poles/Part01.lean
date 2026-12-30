import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PoleCount

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem places_hypothesis_holds (g : ℤ) : HypPlaces g := by
  intro K F _ _ _ hK hF _
  have := hK
  obtain ⟨-, -, -, -, hInf, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  exact hInf.nonempty

theorem poleCount_hypothesis_holds (g : ℤ) : HypPoleCount g := by
  intro K F _ _ _ hK hF hG x
  have := hK
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  by_cases hx : IsAlgebraic K x
  · have : {Q : HPlace K F | x ∉ Q.1} = ∅ := by
      ext Q; simp [mem_place_of_isAlgebraic₃ hF hx Q]
    rw [this]; simp
  · obtain ⟨E, hE⟩ := hdiv x (ne_zero_of_not_isAlgebraic hx)
    obtain ⟨hS, hc⟩ := card_support_poleDiv_le_deg hunif hdeg hE
    have key := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F g) hK hF hG hunif hdeg hL0 hx hE
    refine ⟨(Finset.finite_toSet _).subset hS, ?_⟩
    have h1 := Set.ncard_le_ncard hS (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    omega

theorem poleBound_hypothesis_holds (g : ℤ) : HypPoleBound g := by
  intro K F _ _ _ hK hF hG Q x y hx
  have := hK
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hxa : ¬ IsAlgebraic K x := fun h => hx (mem_place_of_isAlgebraic₃ hF h Q)
  by_cases hy : IsAlgebraic K y
  · rw [functionDegree_eq_zero_of_isAlgebraic₂ hF hy, pow_zero, mul_one]; exact mem_place_of_isAlgebraic₃ hF hy Q
  · obtain ⟨Ex, hEx⟩ := hdiv x (ne_zero_of_not_isAlgebraic hxa)
    obtain ⟨Ey, hEy⟩ := hdiv y (ne_zero_of_not_isAlgebraic hy)
    have key := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F g) hK hF hG hunif hdeg hL0 hy hEy
    obtain ⟨t, ht⟩ := hunif Q
    have hxQ : Ex Q < 0 := by
      have := (mem_place_iff_divisor_nonneg₂ hEx Q ht).not.1 hx; omega
    have hpt := effective_divisor_apply_le_deg hdeg (D := poleDiv Ey)
      (fun V => by rw [poleDiv_apply₂]; exact le_max_left _ _) Q
    rw [poleDiv_apply₂] at hpt
    have hd := isDivOf_mul_add₇ hEy (isDivOf_pow_nsmul₅ (isDivOf_inv₄ hEx) (functionDegree₂ K F y))
    rw [mem_place_iff_divisor_nonneg₂ hd Q ht]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, nsmul_eq_mul]
    have hmax := le_max_right 0 (-(Ey Q))
    nlinarith [mul_nonneg (Int.natCast_nonneg (functionDegree₂ K F y)) (show 0 ≤ -Ex Q - 1 by omega)]

theorem onePole_hypothesis_holds (g : ℤ) : HypOnePole g := by
  intro K F _ _ _ hK hF hG Q
  classical
  have := hK
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hg0 : 0 ≤ g := by
    have h := (hG.1 0).2
    rw [hL0] at h
    simp [HDiv.deg] at h
    omega
  set n := (g + 1).toNat with hn
  have hn' : (n : ℤ) = g + 1 := Int.toNat_of_nonneg (by omega)
  set D : HDiv K F := Finsupp.single Q (n : ℤ) with hDdef
  have hDdeg : D.deg = n := by
    rw [hDdef, divisor_deg_single₇, hdeg Q]; simp
  have h2 : (2 : ℤ) ≤ Module.finrank K (LSp D) := by
    have := (hG.1 D).2; omega
  have hfd := (hG.1 D).1
  have hDV : ∀ V, 0 ≤ D V := by
    intro V; rw [hDdef, Finsupp.single_apply]; split_ifs <;> omega
  obtain ⟨f, hfL, hfa⟩ : ∃ f ∈ LSp D, ¬ IsAlgebraic K f := by
    by_contra hcon
    push_neg at hcon
    have hle : LSp D ≤ K ∙ (1 : F) := by
      intro f hf
      obtain ⟨c, rfl⟩ := hF.2.2 f (hcon f hf)
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    have h3 := Submodule.finrank_mono hle
    rw [finrank_span_singleton (one_ne_zero)] at h3
    omega
  have hIn := PadicSections.V.inL_of_mem_LSp₂ hfL
  have hoff : ∀ P : HPlace K F, P ≠ Q → f ∈ P.1 := by
    intro P hP
    obtain ⟨t, ht⟩ := hunif P
    have h := hIn P t ht
    simp [hDdef, Finsupp.single_apply, Ne.symm hP] at h
    exact h
  refine ⟨f, ?_, hoff, ?_⟩
  · intro hfQ
    obtain ⟨V, hV⟩ := exists_pole_of_not_isAlgebraic hL0 hfa
    have hm : f ∈ V.1 := by
      by_cases hVQ : V = Q
      · subst hVQ; exact hfQ
      · exact hoff V hVQ
    exact absurd ((V.1.valuation_le_one_iff _).2 hm) (not_le.2 hV)
  · obtain ⟨E, hE⟩ := hdiv f (ne_zero_of_not_isAlgebraic hfa)
    have key := key_functionDegree_eq_deg_poleDiv (fdeg_eq_deg_poleDivisor K F g) hK hF hG hunif hdeg hL0 hfa hE
    have hle : ∀ V, poleDiv E V ≤ D V := by
      intro V
      obtain ⟨t, ht⟩ := hunif V
      have h1 := hIn V t ht
      rw [hE V t ht, PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht] at h1
      rw [poleDiv_apply₂]
      have := hDV V
      omega
    have := divisor_deg_mono hle
    omega

end UltralimitFunctionField
end G
end PadicSections
