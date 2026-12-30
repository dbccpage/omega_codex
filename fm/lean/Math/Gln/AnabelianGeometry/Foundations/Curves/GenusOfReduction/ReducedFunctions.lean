import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.GluedRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionBasis.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem eq_of_over_of_good (hM2 : M2) {Q : HPlace Ω F} {w w' : M.SpecialFibrePlace} (hw : M.Gd w) (h1 : M.PlaceReducesTo₂ Q w)
    (h2 : M.PlaceReducesTo₂ Q w') : w' = w :=
  hw.1 w' ((((hM2 l Ω κ F b M).2.2 w).2.1 Q w' h1).1 h2)

theorem divisor_apply_eq_zero_of_over_bad (hM2 : M2) {D : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) {Q : HPlace Ω F} {w : M.SpecialFibrePlace}
    (hw : ¬ M.Gd w) (hQ : M.PlaceReducesTo₂ Q w) : D Q = 0 := by
  by_contra h
  obtain ⟨w', hw', hQ'⟩ := hDon Q (Finsupp.mem_support_iff.2 h)
  have e := eq_of_over_of_good M hM2 hw' hQ' hQ
  exact hw (e ▸ hw')

theorem sum_over_bad_place_eq_zero₂ (hM2 : M2) {D : HDiv Ω F} (hDon : M.IsSupportedOverGoodPoints D) {i : Fin M.n}
    {W : HPlace κ (M.Fb i)} (hw : ¬ M.Gd ⟨i, W⟩) :
    (D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) = 0 := by
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero (fun Q _ => ?_)
  split_ifs with h
  · exact divisor_apply_eq_zero_of_over_bad M hM2 hDon hw h
  · rfl

theorem red_zero_eq_zero₃ (i : Fin M.n) : M.red i 0 = 0 := by
  rw [reduction_eq_residueMap M i (zero_mem _)]; exact map_zero (M.R i)

theorem red_mem_gluedRiemannRochSpace (hM2 : M2) (hCn : ModelConstantsStatement) (D : HDiv Ω F) (hDon : M.IsSupportedOverGoodPoints D)
    (Db : ∀ i, HDiv κ (M.Fb i))
    (hDb : ∀ i W, Db i W = D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0)
    (a : F) (ha : a ∈ LSp D) (hV : ∀ i, a ∈ M.V i) : (fun i => M.red i a) ∈ GluedRiemannRochSpace M Db := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, huF, hdivF, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hbF : ∀ i, _ := fun i => PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  have hM := hM2 l Ω κ F b M
  have haL := mem_riemannRochSpace_iff_inL₃.1 ha
  have hreg : ∀ w, ¬ M.Gd w → ∃ c, ∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 a) c := by
    intro w hw
    have hQ1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1 := by
      intro Q hQ
      obtain ⟨τ, hτ⟩ := huF Q
      have := haL Q τ hτ
      rw [divisor_apply_eq_zero_of_over_bad M hM2 hDon hw hQ, neg_zero, zpow_zero] at this
      exact (Q.1.valuation_le_one_iff _).1 this
    obtain ⟨c, hc, -⟩ := (hM.2.2 w).2.2 a hQ1 (fun w' _ => hV w'.1)
    exact ⟨c, hc⟩
  refine ⟨fun i => ?_, fun w hw => ?_, fun w w' hw hw' hs => ?_⟩
  · rw [mem_riemannRochSpace_iff_inL₃]
    intro W τ hτ
    beta_reduce
    by_cases h0 : M.red i a = 0
    · rw [h0, map_zero]; exact zero_le'
    by_cases hg : M.Gd ⟨i, W⟩
    · have ha0 : a ≠ 0 := by rintro rfl; exact h0 (red_zero_eq_zero₃ M i)
      have hc : ∀ j, ∃ c : Ω, M.red j (algebraMap Ω F c * a) ≠ 0 ∧ (M.red j a ≠ 0 → c = 1) := by
        intro j
        by_cases hj : M.red j a = 0
        · obtain ⟨c, hcv⟩ := LtL_holds M j a ha0
          refine ⟨c, ?_, fun h => absurd hj h⟩
          have hm : algebraMap Ω F c * a ∈ M.V j := ((M.V j).valuation_le_one_iff _).1 hcv.le
          rw [reduction_eq_residueMap M j hm]; exact (residueMap_ne_zero_iff₂ M j _).2 hcv
        · exact ⟨1, by rwa [map_one, one_mul], fun _ => rfl⟩
      choose c hcne hc1 using hc
      obtain ⟨E, hE⟩ := hdivF a ha0
      have hE' : ∀ j, ∃ E', IsDivOf κ (M.Fb j) (M.red j (algebraMap Ω F (c j) * a)) E' :=
        fun j => (hbF j).2.2.1 _ (hcne j)
      choose E' hE' using hE'
      have hcn := hCn l Ω κ F b M a E c E' ⟨i, W⟩ ⟨ha0, hE⟩ (fun j => ⟨hcne j, hE' j⟩)
      have hR : (∑ j, (E' j).sum fun W' m => if M.SameChartValues ⟨i, W⟩ ⟨j, W'⟩ then m else 0) = E' i W := by
        rw [Finset.sum_eq_single i]
        · have e : ((E' i).sum fun W' m => if M.SameChartValues ⟨i, W⟩ ⟨i, W'⟩ then m else 0) =
              (E' i).sum fun W' m => if W = W' then m else 0 := by
            refine Finsupp.sum_congr (fun W' _ => ?_)
            by_cases hW : W = W'
            · subst hW; rw [if_pos (hM.1.refl _), if_pos rfl]
            · rw [if_neg hW, if_neg]
              intro hs
              apply hW
              have := hg.1 _ hs
              exact (eq_of_heq (Sigma.mk.inj_iff.1 this).2).symm
          rw [e, Finsupp.sum_ite_self_eq]
        · intro j _ hj
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero (fun W' _ => ?_)
          rw [if_neg]
          intro hs
          exact hj (congrArg Sigma.fst (hg.1 _ hs))
        · simp
      have h0D : 0 ≤ E + D := (mem_riemannRochSpace_iff_nonneg huF hE).1 haL
      have hsplit : ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) =
          (E.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) +
            (D.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) :=
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)
      have hnn : 0 ≤ ((E + D).sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0) := by
        rw [Finsupp.sum]
        refine Finset.sum_nonneg (fun Q _ => ?_)
        split_ifs
        · simpa using Finsupp.le_def.1 h0D Q
        · exact le_rfl
      have hge : -(Db i W) ≤ E' i W := by
        rw [hDb, ← hR, ← hcn]; linarith
      have hred : M.red i (algebraMap Ω F (c i) * a) = M.red i a := by
        rw [hc1 i h0, map_one, one_mul]
      rw [← hred, hE' i W τ hτ]
      exact (valuation_zpow_le_zpow_iff_of_isUnif₂ hτ _ _).2 hge
    · rw [hDb, sum_over_bad_place_eq_zero₂ M hM2 hDon hg, neg_zero, zpow_zero]
      obtain ⟨c, hc⟩ := hreg ⟨i, W⟩ hg
      have hv : Val W (M.red i a) c := hc ⟨i, W⟩ (hM.1.refl _)
      rw [val_iff_valuation_sub_lt_one] at hv
      have e : M.red i a = (M.red i a - algebraMap κ _ c) + algebraMap κ _ c := by ring
      rw [e]
      refine le_trans (Valuation.map_add _ _ _) (max_le hv.le ?_)
      exact (W.1.valuation_le_one_iff _).2 (W.2.1 c)
  · obtain ⟨c, hc⟩ := hreg w hw
    exact ⟨c, hc w (hM.1.refl _)⟩
  · obtain ⟨c, hc⟩ := hreg w hw
    show ValueAtPlace₃ w.2 (M.red w.1 a) = ValueAtPlace₃ w'.2 (M.red w'.1 a)
    rw [valueAtPlace_eq_of_val (hc w (hM.1.refl _)), valueAtPlace_eq_of_val (hc w' hs)]
end C
end PadicSections.G.LocalCurveModels
