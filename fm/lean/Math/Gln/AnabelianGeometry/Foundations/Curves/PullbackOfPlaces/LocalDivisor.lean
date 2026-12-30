import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.ZerosAndPoles
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXdE
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem finsupp_sum_ite_congr {α : Type} (E D : α →₀ ℤ) (P : α → Prop) (h : ∀ a, P a → E a = D a) :
    (E.sum fun a m => if P a then m else 0) = D.sum fun a m => if P a then m else 0 := by
  rw [Finsupp.sum_of_support_subset E (Finset.subset_union_left (s₂ := D.support)) (fun a m => if P a then m else 0)
      (fun _ _ => by simp),
    Finsupp.sum_of_support_subset D (Finset.subset_union_right (s₁ := E.support)) (fun a m => if P a then m else 0)
      (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a
  · rw [if_pos hp, if_pos hp, h a hp]
  · rw [if_neg hp, if_neg hp]
theorem finsupp_sum_ite_eq_apply {α : Type} (E : α →₀ ℤ) (x : α) (P : α → Prop) (hP : ∀ y, P y ↔ y = x) :
    (E.sum fun y m => if P y then m else 0) = E x := by
  rw [Finsupp.sum_eq_single x (fun y _ hy => if_neg fun h => hy ((hP y).1 h)) (fun _ => by simp)]
  exact if_pos ((hP x).2 rfl)
theorem divisor_order_criteria_of_isUnif {K L : Type} [Field K] [Field L] [Algebra K L] {W : HPlace K L} {s f : L} (hs : IsUnif W s)
    {D : HDiv K L} (hD : IsDivOf K L f D) :
    (f ∈ W.1 ↔ 0 ≤ D W) ∧ (W.1.valuation f < 1 ↔ 0 < D W) ∧ (IsUnif W f → D W = 1) := by
  have h0 := Voc_unif_ne_zero W hs
  have hv := LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff h0 hs.1 (D W)
  have e := hD W s hs
  refine ⟨?_, ?_, fun hf => ?_⟩
  · rw [← W.1.valuation_le_one_iff, e]; exact hv.1
  · rw [e]; exact hv.2.1
  · have e2 := hD W f hf
    exact (LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero W hf) hf.1 (D W)).2.2.1 e2.symm
theorem degree_over_good_disc_eq_order_red (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (M : GaussModel b F) (i₀ : Fin M.n) (W₀ : HPlace κ (M.Fb i₀))
    (hgd : M.Gd ⟨i₀, W₀⟩) (f : F) (hf : f ≠ 0) (Df : HDiv Ω F) (hDf : IsDivOf Ω F f Df)
    (D₁ : HDiv κ (M.Fb i₀)) (hD₁ : IsDivOf κ (M.Fb i₀) (M.red i₀ f) D₁) (hred : M.red i₀ f ≠ 0) :
    (Df.sum fun V m => if M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ then m else 0) = D₁ W₀ := by
  have hsc : ∀ i, ∃ c : Ω, (M.V i).valuation (algebraMap Ω F c * f) = 1 :=
    fun i => (h1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i _ hf
  choose cs hcs using hsc
  let c : Fin M.n → Ω := Function.update cs i₀ 1
  have hci : c i₀ = 1 := Function.update_self _ _ _
  have hE' : ∀ i, ∃ E' : HDiv κ (M.Fb i), IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c i) * f)) E' := by
    intro i
    have hne : M.red i (algebraMap Ω F (c i) * f) ≠ 0 := by
      by_cases hi : i = i₀
      · rw [hi, hci, map_one, one_mul]; exact hred
      · rw [show c i = cs i from Function.update_of_ne hi _ _]
        exact LtL_D1_PtA.red_ne_zero_of_val (hcs i)
    obtain ⟨E', hE'⟩ := CapCntZ.div_exists (M.rd i).1 hne
    exact ⟨E', hne, hE'⟩
  choose E' hE' using hE'
  rw [hCn l Ω κ F b M f Df c E' ⟨i₀, W₀⟩ ⟨hf, hDf⟩ hE']
  rw [Finset.sum_eq_single i₀]
  rotate_left
  · intro i _ hi
    exact Finset.sum_eq_zero fun W _ => if_neg fun h => hi (congrArg Sigma.fst (hgd.1 ⟨i, W⟩ h))
  · intro h; exact absurd (Finset.mem_univ _) h
  rw [finsupp_sum_ite_eq_apply (E' i₀) W₀ _ (fun W => ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 (hgd.1 _ h)).2,
    fun h => by rw [h]; exact (h2 l Ω κ F b M).1.refl _⟩)]
  have hd := (hE' i₀).2
  rw [hci, map_one, one_mul] at hd
  rw [isDivOf_unique₄ (fun V => SUnitFiniteGeneration.unif_ex (M.rd i₀).1 V) hd hD₁]
theorem red_sub_const_eq_and_ne_zero (M : GaussModel b F) (i₀ : Fin M.n) (W₀ : HPlace κ (M.Fb i₀)) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q ⟨i₀, W₀⟩)
    (a : F) (ha : a ∈ IntegralOverChart b (M.ch ⟨i₀, W₀⟩)) (hu : IsUnif W₀ (M.red i₀ a)) (cQ : b.O) (hcQ : Val Q a cQ.1) :
    M.red i₀ a ≠ 0 ∧ a ∈ M.V i₀ ∧ b.r cQ = 0 ∧ M.red i₀ (a - algebraMap Ω F cQ.1) = M.red i₀ a ∧
      a - algebraMap Ω F cQ.1 ≠ 0 := by
  have hred0 : M.red i₀ a ≠ 0 := fun h => Voc_unif_ne_zero W₀ hu (by rw [h, map_zero])
  have haV : a ∈ M.V i₀ := by by_contra h; apply hred0; unfold GaussModel.red; rw [dif_neg h]
  have hcV : algebraMap Ω F cQ.1 ∈ M.V i₀ := LtL_D1_PtA.const_mem.2 cQ.2
  have hr : b.r cQ = 0 := by
    obtain ⟨c', hc'Q, hc'W⟩ := hQ a ha
    have e : cQ = c' := Subtype.ext (APEv.val_unique hcQ hc'Q)
    subst e
    refine APEv.val_unique hc'W ?_
    show W₀.1.valuation (M.red i₀ a - algebraMap κ (M.Fb i₀) 0) < 1
    rw [map_zero, sub_zero]; exact hu.1
  have hgred : M.red i₀ (a - algebraMap Ω F cQ.1) = M.red i₀ a := by
    rw [gaussModel_red_sub₃ M i₀ haV hcV, red_c M i₀ cQ, hr, map_zero, sub_zero]
  exact ⟨hred0, haV, hr, hgred, fun h => hred0 (by rw [← hgred, h, gaussModel_red_zero₃])⟩
theorem div_loc (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (M : GaussModel b F) (i₀ : Fin M.n) (W₀ : HPlace κ (M.Fb i₀))
    (hgd : M.Gd ⟨i₀, W₀⟩) (Q : HPlace Ω F) (hQ : M.PlaceReducesTo₂ Q ⟨i₀, W₀⟩) (a : F) (ha : a ∈ IntegralOverChart b (M.ch ⟨i₀, W₀⟩))
    (hu : IsUnif W₀ (M.red i₀ a)) (cQ : b.O) (hcQ : Val Q a cQ.1) (Dg : HDiv Ω F)
    (hDg : IsDivOf Ω F (a - algebraMap Ω F cQ.1) Dg) :
    ∀ V, M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ → Dg V = if V = Q then 1 else 0 := by
  have hF := M.ff.1
  obtain ⟨hred0, -, -, hgred, hg0⟩ := red_sub_const_eq_and_ne_zero M i₀ W₀ Q hQ a ha hu cQ hcQ
  obtain ⟨D₁, hD₁⟩ := CapCntZ.div_exists (M.rd i₀).1 hred0
  have hcn := degree_over_good_disc_eq_order_red h1 h2 hCn M i₀ W₀ hgd _ hg0 Dg hDg D₁ (by rw [hgred]; exact hD₁) (by rw [hgred]; exact hred0)
  rw [(divisor_order_criteria_of_isUnif hu hD₁).2.2 hu] at hcn
  have hnon : ∀ V, M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ → 0 ≤ Dg V := by
    intro V hV
    obtain ⟨s, hs⟩ := SUnitFiniteGeneration.unif_ex hF V
    obtain ⟨c', hc', -⟩ := hV a ha
    have hm : a - algebraMap Ω F cQ.1 ∈ V.1 := V.1.sub_mem (APEv.mem_of_val hc') (V.2.1 _)
    exact (divisor_order_criteria_of_isUnif hs hDg).1.1 hm
  obtain ⟨sQ, hsQ⟩ := SUnitFiniteGeneration.unif_ex hF Q
  have hpos : 0 < Dg Q := (divisor_order_criteria_of_isUnif hsQ hDg).2.1.1 hcQ
  have hQs : Q ∈ Dg.support := Finsupp.mem_support_iff.2 (ne_of_gt hpos)
  have hsum : ∑ V ∈ Dg.support, (if M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ then Dg V else 0) = 1 := hcn
  rw [← Finset.add_sum_erase _ _ hQs, if_pos hQ] at hsum
  have hnn : ∀ V ∈ Dg.support.erase Q, 0 ≤ (if M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ then Dg V else 0) := fun V _ => by
    split_ifs with h
    · exact hnon V h
    · exact le_refl 0
  have hrest := Finset.sum_nonneg hnn
  have hDQ : Dg Q = 1 := by omega
  have hzero : ∑ V ∈ Dg.support.erase Q, (if M.PlaceReducesTo₂ V ⟨i₀, W₀⟩ then Dg V else 0) = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero
  intro V hV
  by_cases hVQ : V = Q
  · rw [if_pos hVQ, hVQ, hDQ]
  · rw [if_neg hVQ]
    by_cases hVs : V ∈ Dg.support
    · have h3 := hzero V (Finset.mem_erase.2 ⟨hVQ, hVs⟩)
      rwa [if_pos hV] at h3
    · simpa using hVs
theorem divisor_sub_const_eq_pullback (hΩ : IsAlgClosed Ω) (hF : IsFunField Ω F) {E : Type} [Field E] [Algebra Ω E] (hE : IsFunField Ω E)
    (p : F →ₐ[Ω] E) (Q : HPlace Ω F) (g : F) (Dg : HDiv Ω F) (hDg : IsDivOf Ω F g Dg) (D' Ep : HDiv Ω E)
    (hD : ZarhinThetaJacobians.IsDivisorPullback₂ p (Finsupp.single Q 1) D') (hEp : IsDivOf Ω E (p g) Ep) (Q'' : HPlace Ω E)
    (hV : Dg (VBelowMap.placeBelowAlongEmbedding hF hE p Q'') = if VBelowMap.placeBelowAlongEmbedding hF hE p Q'' = Q then 1 else 0) : Ep Q'' = D' Q'' := by
  have := hΩ
  set V := VBelowMap.placeBelowAlongEmbedding hF hE p Q'' with hVdef
  have hVb : VBelow p Q'' V := rfl
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hF V
  obtain ⟨s, hs⟩ := SUnitFiniteGeneration.unif_ex hE Q''
  have e1 := PullbackExistsPrincipal.fz p hVb ht hDg
  have e2 := hD Q'' V t s rfl ht hs
  have e3 := hEp Q'' s hs
  have hsv : Dg V = (Finsupp.single Q 1 : HDiv Ω F) V := by
    rw [hV, Finsupp.single_apply]
    by_cases h : V = Q
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsv] at e1
  rw [e1] at e3
  exact valuation_unif_zpow_inj₂ hs (e3.symm.trans e2)
end PXdE
end PadicSections.G.LocalCurveModels
