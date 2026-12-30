import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDivisors.FixedComponent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
variable {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_good_place_ov_iff_eq (hM2 : M2) {E : HDiv Ω F} (hOn : M.IsSupportedOverGoodPoints E) {Q : HPlace Ω F} (hQ : Q ∈ E.support) :
    ∃ w0, M.Gd w0 ∧ ∀ w, M.PlaceReducesTo₂ Q w ↔ w = w0 := by
  obtain ⟨w0, hg0, hov0⟩ := hOn Q hQ
  refine ⟨w0, hg0, fun w => ⟨fun hw => hg0.1 w ((((hM2 l Ω κ F b M).2.2 w0).2.1 Q w hov0).1 hw), ?_⟩⟩
  rintro rfl; exact hov0

theorem sum_ov_eq_zero_of_not_gd (hM2 : M2) {E : HDiv Ω F} (hOn : M.IsSupportedOverGoodPoints E) {w : M.SpecialFibrePlace} (hw : ¬ M.Gd w) :
    (E.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = 0 := by
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro Q hQ
  obtain ⟨w0, hg0, hiff⟩ := exists_good_place_ov_iff_eq M hM2 hOn hQ
  rw [if_neg]
  intro hov
  rw [(hiff w).1 hov] at hw
  exact hw hg0

theorem sum_sm_eq_apply_of_gd (hM2 : M2) (E' : ∀ i, HDiv κ (M.Fb i)) {w : M.SpecialFibrePlace} (hw : M.Gd w) :
    (∑ i, (E' i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0) = E' w.1 w.2 := by
  obtain ⟨i0, W0⟩ := w
  rw [Finset.sum_eq_single i0]
  · rw [Finsupp.sum, Finset.sum_eq_single W0]
    · rw [if_pos ((hM2 l Ω κ F b M).1.refl _)]
    · intro W _ hne
      rw [if_neg]
      intro hS
      apply hne
      have := hw.1 _ hS
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
      exact this
    · intro hn
      simp only [Finsupp.mem_support_iff, not_not] at hn
      simp [hn]
  · intro i _ hne
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro W _
    rw [if_neg]
    intro hS
    exact hne (congrArg Sigma.fst (hw.1 _ hS))
  · intro h; exact absurd (Finset.mem_univ _) h

def BadPlaceOrdersMod (N : ℕ) (E' : ∀ i, HDiv κ (M.Fb i)) : M.SpecialFibrePlace → ZMod N :=
  fun w => if M.Gd w then 0 else ((E' w.1 w.2 : ℤ) : ZMod N)

theorem finsum_sm_badPlaceOrdersMod_eq_zero (hM2 : M2) (hCn : ModelConstantsStatement) {h : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf h E) (hOn : M.IsSupportedOverGoodPoints E) (N : ℕ)
    (c : Fin M.n → Ω) (E' : ∀ i, HDiv κ (M.Fb i))
    (hE' : ∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * h)) (E' i)) (w : M.SpecialFibrePlace) :
    ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, BadPlaceOrdersMod M N E' w' = 0 := by
  by_cases hw : M.Gd w
  · rw [finsum_mem_congr rfl (g := fun _ => (0 : ZMod N)) ?_, finsum_mem_zero]
    intro w' hw'
    have := hw.1 w' hw'
    subst this
    simp [BadPlaceOrdersMod, hw]
  · have hbad : ∀ w', M.SameChartValues w w' → ¬ M.Gd w' := fun w' hS hg' => by
      have := hg'.1 w ((hM2 l Ω κ F b M).1.symm hS)
      rw [this] at hw
      exact hw hg'
    have hcn := hCn l Ω κ F b M h E c E' w hE hE'
    rw [sum_ov_eq_zero_of_not_gd M hM2 hOn hw] at hcn
    have h2 : (∑ i, ∑ W ∈ (E' i).support, (if M.SameChartValues w ⟨i, W⟩ then E' i W else 0)) = 0 := hcn.symm
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := Finset.univ.sigma fun i => (E' i).support) ?_]
    · have : ∀ w' ∈ Finset.univ.sigma fun i => (E' i).support,
          Set.indicator {w' | M.SameChartValues w w'} (BadPlaceOrdersMod M N E') w'
            = (((if M.SameChartValues w w' then E' w'.1 w'.2 else 0 : ℤ)) : ZMod N) := by
        intro w' _
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, BadPlaceOrdersMod]
        by_cases hS : M.SameChartValues w w'
        · simp [hS, hbad w' hS]
        · simp [hS]
      rw [Finset.sum_congr rfl this, ← Int.cast_sum, Finset.sum_sigma]
      rw [h2, Int.cast_zero]
    · intro w' hw'
      rw [Function.mem_support] at hw'
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      apply hw'
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, BadPlaceOrdersMod, h0, Int.cast_zero]
      split_ifs <;> rfl

theorem finsum_part_badPlaceOrdersMod_eq_zero (hM2 : M2) (hCn : ModelConstantsStatement) (hBase : PadicSections.V.CurveBasicProperties.{0}) (hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0})
    {h : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf h E) (hOn : M.IsSupportedOverGoodPoints E) (N : ℕ) (hN : ∀ i, (N : ℤ) ∣ M.dg E i)
    (c : Fin M.n → Ω) (E' : ∀ i, HDiv κ (M.Fb i))
    (hE' : ∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * h)) (E' i)) (i : Fin M.n) :
    ∑ᶠ W, BadPlaceOrdersMod M N E' ⟨i, W⟩ = 0 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hff : IsFunField κ (M.Fb i) := (M.rd i).1
  have hdeg : ∑ W ∈ (E' i).support, E' i W = 0 := by
    have h1 := hDP κ (M.Fb i) hff (E' i) ⟨_, (hE' i).1, (hE' i).2⟩
    have h2 := (hBase κ (M.Fb i) hff).2.2.2.2.2.1
    unfold HDiv.deg Finsupp.sum at h1
    simpa [h2] using h1
  have hfin : {W : HPlace κ (M.Fb i) | ∃ Q ∈ E.support, M.PlaceReducesTo₂ Q ⟨i, W⟩}.Finite := by
    have : {W : HPlace κ (M.Fb i) | ∃ Q ∈ E.support, M.PlaceReducesTo₂ Q ⟨i, W⟩} =
        ⋃ Q ∈ (E.support : Set (HPlace Ω F)), {W | M.PlaceReducesTo₂ Q ⟨i, W⟩} := by
      ext W; simp
    rw [this]
    refine Set.Finite.biUnion E.support.finite_toSet fun Q hQ => Set.Subsingleton.finite ?_
    intro W1 h1 W2 h2
    obtain ⟨w0, _, hiff⟩ := exists_good_place_ov_iff_eq M hM2 hOn hQ
    have e1 := (hiff _).1 h1
    have e2 := (hiff _).1 h2
    rw [← e2] at e1
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e1
    exact e1
  set U := (E' i).support ∪ hfin.toFinset with hU
  have hA1 : ∑ W ∈ (E' i).support with M.Gd ⟨i, W⟩, E' i W = ∑ W ∈ U with M.Gd ⟨i, W⟩, E' i W := by
    apply Finset.sum_subset
    · intro W hW
      simp only [Finset.mem_filter] at hW ⊢
      exact ⟨Finset.mem_union_left _ hW.1, hW.2⟩
    · intro W _ hW
      simp only [Finset.mem_filter, not_and] at hW
      by_contra h0
      exact hW (Finsupp.mem_support_iff.2 h0) (by
        simp only [Finset.mem_filter] at *; tauto)
  have hA2 : ∀ W, M.Gd ⟨i, W⟩ → E' i W = ∑ Q ∈ E.support, if M.PlaceReducesTo₂ Q ⟨i, W⟩ then E Q else 0 := by
    intro W hW
    have hcn := hCn l Ω κ F b M h E c E' ⟨i, W⟩ hE hE'
    rw [sum_sm_eq_apply_of_gd M hM2 E' hW] at hcn
    exact hcn.symm
  have hA3 : ∑ W ∈ U with M.Gd ⟨i, W⟩, E' i W = M.dg E i := by
    rw [Finset.sum_congr rfl fun W hW => hA2 W (Finset.mem_filter.1 hW).2, Finset.sum_comm]
    unfold GaussModel.dg
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro Q hQ
    obtain ⟨w0, hg0, hiff⟩ := exists_good_place_ov_iff_eq M hM2 hOn hQ
    by_cases hex : ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩
    · obtain ⟨W0, hW0⟩ := hex
      rw [if_pos ⟨W0, hW0⟩]
      have hg : M.Gd ⟨i, W0⟩ := by rw [(hiff _).1 hW0]; exact hg0
      have hmem : W0 ∈ U.filter (fun W => M.Gd ⟨i, W⟩) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_union_right _ ?_, hg⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨Q, hQ, hW0⟩
      rw [Finset.sum_eq_single_of_mem W0 hmem, if_pos hW0]
      intro W _ hne
      rw [if_neg]
      intro hW
      apply hne
      have e1 := (hiff _).1 hW
      rw [← (hiff _).1 hW0] at e1
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e1
      exact e1
    · rw [if_neg hex]
      apply Finset.sum_eq_zero
      intro W _
      rw [if_neg fun h => hex ⟨W, h⟩]
  have hgood : ∑ W ∈ (E' i).support with M.Gd ⟨i, W⟩, E' i W = M.dg E i := hA1.trans hA3
  rw [finsum_eq_sum_of_support_subset _ (s := (E' i).support) ?_]
  · have hc : ∀ W ∈ (E' i).support, BadPlaceOrdersMod M N E' ⟨i, W⟩ =
        (((if M.Gd ⟨i, W⟩ then 0 else E' i W : ℤ)) : ZMod N) := by
      intro W _
      simp only [BadPlaceOrdersMod]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hc, ← Int.cast_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not (E' i).support (fun W => M.Gd ⟨i, W⟩) (fun W => E' i W)
    have hite : ∑ W ∈ (E' i).support, (if M.Gd ⟨i, W⟩ then 0 else E' i W) =
        ∑ W ∈ (E' i).support with ¬ M.Gd ⟨i, W⟩, E' i W := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro W _
      split_ifs <;> simp_all
    rw [hite]
    have hneg : ∑ W ∈ (E' i).support with ¬ M.Gd ⟨i, W⟩, E' i W = - M.dg E i := by
      rw [hgood] at hsplit; linarith
    rw [hneg, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2]
    exact (dvd_neg).2 (hN i)
  · intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hW
    simp [BadPlaceOrdersMod, h0]

theorem fl_badPlaceOrdersMod (hM2 : M2) (hCn : ModelConstantsStatement) (hBase : PadicSections.V.CurveBasicProperties.{0}) (hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0})
    {h : F} {E : HDiv Ω F} (hE : IsPrincipalDivisorOf h E) (hOn : M.IsSupportedOverGoodPoints E) (N : ℕ) (hN : ∀ i, (N : ℤ) ∣ M.dg E i)
    (c : Fin M.n → Ω) (E' : ∀ i, HDiv κ (M.Fb i))
    (hE' : ∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * h)) (E' i)) : M.IsFlow₂ (BadPlaceOrdersMod M N E') :=
  ⟨fun w hw => by simp [BadPlaceOrdersMod, hw], finsum_sm_badPlaceOrdersMod_eq_zero M hM2 hCn hE hOn N c E' hE',
    finsum_part_badPlaceOrdersMod_eq_zero M hM2 hCn hBase hDP hE hOn N hN c E' hE'⟩

end C
end PadicSections.G.LocalCurveModels
