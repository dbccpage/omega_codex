import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.NoDefect
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V _root_.PadicSections.K IsLocalRing

theorem unif_ne {K F : Type} [Field K] [Field F] [Algebra K F] (P : HPlace K F) {t : F} (ht : IsUnif P t) :
    P.1.valuation t ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ P.1 := by
    by_contra hc; push Not at hc; exact P.2.2 (eq_top_iff.2 fun a _ => hc a)
  have h1 : 1 < P.1.valuation a := not_le.1 fun hle => ha ((P.1.valuation_le_one_iff a).1 hle)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (zero_mem _)
  have h2 : P.1.valuation a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 a⁻¹ h2
  rw [h0] at h3
  have : P.1.valuation a⁻¹ = 0 := le_antisymm h3 zero_le
  exact inv_ne_zero ha0 ((Valuation.zero_iff _).1 this)

theorem inL_of_isDivOf₂ {K F : Type} [Field K] [Field F] [Algebra K F] {f : F} {R D : HDiv K F}
    (hR : IsDivOf K F f R) (h : ∀ P, -(D P) ≤ R P) : InL D f := by
  intro P t ht
  rw [hR P t ht]
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (unif_ne P ht)) ht.1.le (h P)

theorem neg_le_of_inL_of_isDivOf {K F : Type} [Field K] [Field F] [Algebra K F] (hU : ∀ P : HPlace K F, ∃ t, IsUnif P t)
    {f : F} {R D : HDiv K F} (hR : IsDivOf K F f R) (h : InL D f) : ∀ P, -(D P) ≤ R P := by
  intro P
  obtain ⟨t, ht⟩ := hU P
  have := h P t ht
  rw [hR P t ht] at this
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (unif_ne P ht)) ht.1).1 this

theorem mapDomain_eval {α β : Type} [DecidableEq β] (ρ : α → β) (D : α →₀ ℤ) (w : β) :
    D.mapDomain ρ w = ∑ P ∈ D.support, if ρ P = w then D P else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finsupp.single_apply]

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {u : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField u) Fb]

theorem red_in_L [IsAlgClosed E] (hC : ClosedRk1 E u) (G : GoodRed E u L Fb) (hND : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ P : HPlace E L, P.deg = 1) {V V' : HPlace E L} (hVV : V ≠ V') (n : ℕ)
    {W : HPlace (ResidueField u) Fb} (hV : G.redPt2 h V (hdeg V) = W) (hV' : G.redPt2 h V' (hdeg V') = W)
    {f : L} (hf0 : f ≠ 0) (hfL : f ∈ LSp (Finsupp.single V (n : ℤ) - Finsupp.single V' 1)) (hfA : f ∈ G.A)
    (hfv : G.A.valuation f = 1) :
    G.red f ∈ LSp (Finsupp.single W ((n : ℤ) - 1)) := by
  classical
  have : IsAlgClosed (ResidueField u) := hC.2.2.2.1
  obtain ⟨hU, hDv⟩ := exists_isUnif_and_exists_isDivOf₂ G.fun_F
  obtain ⟨Df, hDf⟩ := hDv f hf0
  have hR := rankOne_unitReduction E u L Fb hC inferInstance G hND h f Df hfA hfv hDf (fun P _ => hdeg P)
  rw [redDiv2_eq G h hdeg] at hR
  have hb := neg_le_of_inL_of_isDivOf hU hDf (mem_riemannRochSpace_iff_inL₃.1 hfL)
  have hDvP : ∀ P, P ≠ V → P ≠ V' → 0 ≤ Df P := fun P h1 h2 => by
    have := hb P; simp [Finsupp.single_apply, Ne.symm h1, Ne.symm h2] at this; exact this
  have hDvV : -(n : ℤ) ≤ Df V := by
    have := hb V; simp [Finsupp.single_apply, hVV, Ne.symm hVV] at this; linarith
  have hDvV' : 1 ≤ Df V' := by
    have := hb V'; simp [Finsupp.single_apply, hVV, Ne.symm hVV] at this; linarith
  refine Submodule.subset_span (inL_of_isDivOf₂ hR fun w => ?_)
  rw [mapDomain_eval]
  by_cases hw : W = w
  · subst hw
    have hV'S : V' ∈ Df.support := Finsupp.mem_support_iff.2 (by omega)
    have key : ∑ P ∈ Df.support, ((if P = V then -(n : ℤ) else 0) + (if P = V' then 1 else 0)) ≤
        ∑ P ∈ Df.support, (if G.redPt2 h P (hdeg P) = G.redPt2 h V (hdeg V) then Df P else 0) := by
      refine Finset.sum_le_sum fun P _ => ?_
      by_cases h1 : P = V
      · subst h1; simp [hVV]; exact hDvV
      · by_cases h2 : P = V'
        · subst h2; rw [if_pos (hV'.trans hV.symm)]; simp [h1]; exact hDvV'
        · simp only [h1, h2, if_false, add_zero]
          split_ifs
          · exact hDvP P h1 h2
          · exact le_refl _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hV'S] at key
    rw [hV] at key
    simp only [Finsupp.single_eq_same]
    split_ifs at key <;> omega
  · simp only [Finsupp.single_apply, if_neg hw, neg_zero]
    refine Finset.sum_nonneg fun P _ => ?_
    split_ifs with hP
    · refine hDvP P ?_ ?_
      · rintro rfl; exact hw (hV.symm.trans hP)
      · rintro rfl; exact hw (hV'.symm.trans hP)
    · exact le_refl _

end PadicSections.G.ReductionWithoutDefect
