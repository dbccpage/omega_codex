import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.FamilyInductionLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationSingleStep

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationAuxiliary Classical

noncomputable section

theorem orthogonalization_step : AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.orthogonalizationStep := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW K la C0 c' cx hK1 hla hC0 hc' hcx
  set M0 : ℝ := max (max la cx) C0 with hM0
  set C1 : ℝ := 2 * max 1 (K * M0 / c') with hC1
  refine ⟨max 1 (max (K * max 1 C1) (K * M0)), le_max_left _ _, ?_⟩
  intro L Y n hT q k W naA XX P b cls x v hWA hWadd hWsm hWna hLeib hla' hC0' hPW hPsm hPsum
    hPid hyp253 hst hlow hx hxn hvW hPv hPv' hnav hR
  obtain ⟨hst1, hst2, hst3, hst4, -⟩ := hst
  have hK := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  have hK0 : (0 : ℝ) ≤ K := zero_le_one.trans hK1
  have hbW : ∀ j, b j ∈ W := fun j => (hst1 j).1
  have hbA : ∀ j a, b j a ∈ S.A n ⊤ := fun j a => hWA _ (hbW j) a
  have hvA : ∀ a, v a ∈ S.A n ⊤ := hWA v hvW
  have hsn := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S
  have han : ∀ u : Fin q → S.Ainf, 0 ≤ vectorSpectralNorm S u := fun u =>
    AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.vectorSpectralNorm_nonneg₂ S u
  have hspos : ∀ f ∈ S.A n ⊤, f ≠ 0 → 0 < S.snorm f := fun f hf hf0 =>
    lt_of_le_of_ne (hsn f) fun h => hf0 (hK.2.2 f hf h.symm)
  have hCx : ∀ c : Cp, S.mono 0 (MvPowerSeries.C c) ∈ S.A n ⊤ :=
    AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.mono_zero_C_mem_level S n
  have hdAm : ∀ f ∈ S.A n ⊤, Y.dA n f ∈ S.A n ⊤ := fun f hf =>
    AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.dA_mem_A (Y := Y) n n hf
  have hnegW : ∀ u ∈ W, -u ∈ W := fun u hu => by
    have h := hWsm (-1) (neg_mem (one_mem _)) u hu
    rwa [neg_one_smul] at h
  have hspan : ∀ j, ∃ e ∈ S.A n ⊤, e ≠ 0 ∧ ∃ h : Fin k → S.Ainf, (∀ i, h i ∈ S.A n ⊤) ∧
      e • naA (b j) = ∑ i, h i • b i := by
    intro j
    obtain ⟨dj, hdj, hdj0, ej, hej, hej0, cc, hcc, -, heq, -⟩ := hst4 j
    refine ⟨ej * dj, Subring.mul_mem _ hej hdj, mul_ne_zero_of_mem_level S hW n hT hej hdj hej0 hdj0, ?_⟩
    have hid : (ej * dj) • naA (b j) = ej • (dj • naA (b j) - Y.dA n dj • b j -
        S.mono 0 (MvPowerSeries.C (cls j)) • (dj • b j)) +
        (ej * Y.dA n dj + ej * S.mono 0 (MvPowerSeries.C (cls j)) * dj) • b j := by
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨h, hh, hEq⟩ : AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b ((ej * dj) • naA (b j)) := by
      rw [hid, heq]
      refine AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_add S
        (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_sum S _ _ fun i _ =>
          AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S (hcc i) (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_mem S b i))
        (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S ?_ (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_mem S b j))
      exact add_mem (Subring.mul_mem _ hej (hdAm _ hdj))
        (Subring.mul_mem _ (Subring.mul_mem _ hej (hCx _)) hdj)
    exact ⟨h, hh, hEq⟩
  choose e he he0 hh hh' heq using hspan
  set E : S.Ainf := ∏ j, e j with hEdef
  have hEP := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.snorm_prod S L hK.1 Finset.univ e (fun i _ => he i)
  have hEm : E ∈ S.A n ⊤ := hEP.1
  have hEpos : 0 < S.snorm E := by
    rw [hEP.2]; exact Finset.prod_pos fun i _ => hspos _ (he i) (he0 i)
  have hE0 : E ≠ 0 := fun h0 => by
    rw [h0, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S] at hEpos; exact lt_irrefl _ hEpos
  have hEb : ∀ j, AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b (E • naA (b j)) := by
    intro j
    rw [hEdef, ← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ j), mul_comm, mul_smul, heq j]
    exact AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S (Subring.prod_mem _ fun i _ => he i) ⟨hh j, hh' j, rfl⟩
  obtain ⟨δ, hδ, hδlow, d, hd, hd0, g, hg, hdg⟩ :=
    AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.positiveDistanceToSpan_holds p Cp G S hW n hT q k b v hbA hvA hR 2 one_lt_two
  set g' : Fin k → S.Ainf := fun j => if cls j = x then g j else 0 with hg'def
  have hg' : ∀ j, g' j ∈ S.A n ⊤ := fun j => by
    simp only [hg'def]; split_ifs
    · exact hg j
    · exact zero_mem _
  have hyW : ∑ j, g j • b j ∈ W := sum_smul_mem_of_family_mem S W v hvW hWadd hWsm b hbW g hg _
  have hPy : P x (∑ j, g j • b j) = ∑ j, g' j • b j :=
    proj_comb S (P x) W b cls x (hPsm x hx) hbW (fun j => hst2 j x hx) g hg
  obtain ⟨y', hy'def⟩ : ∃ y' : Fin q → S.Ainf, y' = ∑ j, g' j • b j := ⟨_, rfl⟩
  rw [← hy'def] at hPy
  have hy'W : y' ∈ W := by rw [← hPy]; exact (hPW x hx _ hyW).1
  obtain ⟨b', hb'def⟩ : ∃ b' : Fin q → S.Ainf, b' = d • v - y' := ⟨_, rfl⟩
  have hb'W : b' ∈ W := by
    rw [hb'def, sub_eq_add_neg]; exact hWadd _ (hWsm d hd v hvW) _ (hnegW _ hy'W)
  have hb'A : ∀ a, b' a ∈ S.A n ⊤ := hWA _ hb'W
  have hNew := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.adjoinedVectorBound_holds p Cp G S hW L Y n hT q k W naA XX P b cls x v
    K la C0 c' 2 δ d g hWA hWadd hWsm hWna hLeib hla hla' hC0 hC0' hPW hPsm hPsum hst1 hst2 hK0
    hst3 (fun j => ⟨e j, he j, he0 j, hh j, hh' j, heq j⟩) hc' hlow hx hvW hPv hPv' hnav
    one_le_two hd hd0 hg hdg
  rw [hPy, ← hb'def] at hNew
  have hm : max (max la ‖x‖) C0 ≤ M0 := max_le_max (max_le_max le_rfl hxn) le_rfl
  have h1 : K * max (max la ‖x‖) C0 / c' ≤ K * M0 / c' :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK0) hc'.le
  have hc1 : 2 * max 1 (K * max (max la ‖x‖) C0 / c') ≤ C1 :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl h1) (by norm_num)
  have hδd : 0 ≤ δ * S.snorm d := mul_nonneg hδ.le (hsn d)
  have hb'C : vectorSpectralNorm S b' ≤ C1 * (δ * S.snorm d) := by
    calc vectorSpectralNorm S b' ≤ 2 * max 1 (K * max (max la ‖x‖) C0 / c') * δ * S.snorm d := hNew
      _ = 2 * max 1 (K * max (max la ‖x‖) C0 / c') * (δ * S.snorm d) := by ring
      _ ≤ C1 * (δ * S.snorm d) := mul_le_mul_of_nonneg_right hc1 hδd
  have hC1pos : 0 ≤ C1 := by
    rw [hC1]; exact mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  have hM0K : K * M0 ≤ max 1 (max (K * max 1 C1) (K * M0)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hKK' : K ≤ max 1 (max (K * max 1 C1) (K * M0)) :=
    (le_mul_of_one_le_right hK0 (le_max_left 1 C1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hPb' : P x b' = b' := by
    rw [hb'def, map_sub, (hPsm x hx d hd v hvW), hPv, ← hPy, hPid x hx _ hyW]
  have hPb'0 : ∀ x' ∈ XX, x' ≠ x → P x' b' = 0 := by
    intro x' hx' hne
    rw [hb'def, map_sub, (hPsm x' hx' d hd v hvW), hPv' x' hx' hne, ← hPy,
      hyp253 x' hx' x hx hne _ hyW, smul_zero, sub_zero]
  obtain ⟨z', hz'def⟩ : ∃ z' : Fin q → S.Ainf,
      z' = d • naA b' - Y.dA n d • b' - S.mono 0 (MvPowerSeries.C x) • (d • b') := ⟨_, rfl⟩
  have hnb : naA b' = Y.dA n d • v + d • (S.mono 0 (MvPowerSeries.C x) • v) - naA y' := by
    rw [hb'def, map_sub, hLeib d hd v hvW, hnav]
  have hEz : E • z' = -(d • (E • naA y') - (E * Y.dA n d) • y' -
      (E * S.mono 0 (MvPowerSeries.C x) * d) • y') := by
    rw [hz'def, hnb, hb'def]
    funext a
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hy'S : AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b (∑ j, g' j • b j) := ⟨g', hg', rfl⟩
  obtain ⟨c, hc, hcEq⟩ : AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.memLevelSpan S n b (E • z') := by
    rw [hEz, hy'def]
    refine AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_neg S (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_sub S
      (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_sub S (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S hd
        (naA_span S Y W naA b E hEm hbW hLeib hEb g' hg'))
        (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S (Subring.mul_mem _ hEm (hdAm d hd)) hy'S))
      (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.span_span_smul S
        (Subring.mul_mem _ (Subring.mul_mem _ hEm (hCx x)) hd) hy'S))
  have hnaW : naA b' ∈ W := hWna _ hb'W
  have hz'W : z' ∈ W := by
    rw [hz'def, sub_eq_add_neg, sub_eq_add_neg]
    exact hWadd _ (hWadd _ (hWsm d hd _ hnaW) _ (hnegW _ (hWsm _ (hdAm d hd) _ hb'W))) _
      (hnegW _ (hWsm _ (hCx x) _ (hWsm d hd _ hb'W)))
  have hPz : P x z' = z' := by
    rw [hz'def, map_sub, map_sub, hPsm x hx d hd _ hnaW, (hPW x hx b' hb'W).2, hPb',
      hPsm x hx _ (hdAm d hd) _ hb'W, hPb', hPsm x hx _ (hCx x) _ (hWsm d hd _ hb'W),
      hPsm x hx d hd _ hb'W, hPb']
  set c'' : Fin k → S.Ainf := fun j => if cls j = x then c j else 0 with hc''def
  have hc'' : ∀ j, c'' j ∈ S.A n ⊤ := fun j => by
    simp only [hc''def]; split_ifs
    · exact hc j
    · exact zero_mem _
  have hEzc : E • z' = ∑ j, c'' j • b j := by
    have h := proj_comb S (P x) W b cls x (hPsm x hx) hbW (fun j => hst2 j x hx) c hc
    rw [← hcEq, hPsm x hx E hEm _ hz'W, hPz] at h
    exact h
  have hnaA : ∀ a, naA b' a ∈ S.A n ⊤ := hWA _ hnaW
  have hz'bd : vectorSpectralNorm S z' ≤ M0 * S.snorm d * vectorSpectralNorm S b' := by
    have hA1 : ∀ a, (d • naA b') a ∈ S.A n ⊤ := fun a => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ hd (hnaA a)
    have hA2 : ∀ a, (Y.dA n d • b') a ∈ S.A n ⊤ := fun a => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ (hdAm d hd) (hb'A a)
    have hA3 : ∀ a, (S.mono 0 (MvPowerSeries.C x) • (d • b')) a ∈ S.A n ⊤ := fun a => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Subring.mul_mem _ (hCx x) (Subring.mul_mem _ hd (hb'A a))
    have hA12 : ∀ a, (d • naA b' - Y.dA n d • b') a ∈ S.A n ⊤ := fun a => by
      rw [Pi.sub_apply]; exact sub_mem (hA1 a) (hA2 a)
    have hdb : ∀ a, (d • b') a ∈ S.A n ⊤ := fun a => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact Subring.mul_mem _ hd (hb'A a)
    have hsb := mul_nonneg (hsn d) (han b')
    have hlaM : la ≤ M0 := (le_max_left _ _).trans (le_max_left _ _)
    have hC0M : C0 ≤ M0 := le_max_right _ _
    have hcxM : cx ≤ M0 := (le_max_right la cx).trans (le_max_left _ _)
    have e1 : vectorSpectralNorm S (d • naA b') ≤ M0 * S.snorm d * vectorSpectralNorm S b' := by
      refine (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S hd hnaA).trans ?_
      have := mul_le_mul_of_nonneg_left (hla' b' hb'W) (hsn d)
      nlinarith [mul_le_mul_of_nonneg_right hlaM hsb]
    have e2 : vectorSpectralNorm S (Y.dA n d • b') ≤ M0 * S.snorm d * vectorSpectralNorm S b' := by
      refine (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S (hdAm d hd) hb'A).trans ?_
      have := mul_le_mul_of_nonneg_right (hC0' d hd) (han b')
      nlinarith [mul_le_mul_of_nonneg_right hC0M hsb]
    have e3 : vectorSpectralNorm S (S.mono 0 (MvPowerSeries.C x) • (d • b')) ≤
        M0 * S.snorm d * vectorSpectralNorm S b' := by
      rw [AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_C_smul S x]
      have h3 := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S hd hb'A
      have := mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
      nlinarith [mul_le_mul_of_nonneg_right (hxn.trans hcxM) hsb, norm_nonneg x]
    rw [hz'def]
    exact (AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_sub S hA12 hA3).trans (max_le
      ((AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_sub S hA1 hA2).trans (max_le e1 e2)) e3)
  obtain ⟨R, hR⟩ := hR
  refine ⟨b', ⟨?_, ?_, ?_, ?_, ⟨R, by rw [hb'def, hy'def]; exact orthStep_minor S hW n hT b v R d hd hd0 g' hbA hvA hR⟩⟩⟩
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]; exact ⟨hb'W, hx⟩
    · simp only [Fin.snoc_castSucc]; exact hst1 j
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro x' hx'
      simp only [Fin.snoc_last]
      refine ⟨fun h => ?_, fun h => hPb'0 x' hx' (Ne.symm h)⟩
      subst h; exact hPb'
    · simp only [Fin.snoc_castSucc]; exact hst2 j
  · refine fun h hh0 j => (almostOrthogonal_snoc S b b' hbA hb'A K C1 hK1 hst3 ?_ h hh0 j).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (han _))
    intro e0 he0m h0 hh0m
    have hid : ∑ i, h0 i • b i + e0 • b' =
        (e0 * d) • v - ∑ i, (e0 * g' i - h0 i) • b i := by
      rw [hb'def, hy'def, smul_sub, Finset.smul_sum]
      simp only [smul_smul, sub_smul, Finset.sum_sub_distrib]
      abel
    have hlo := hδlow (e0 * d) (Subring.mul_mem _ he0m hd) (fun i => e0 * g' i - h0 i)
      (fun i => sub_mem (Subring.mul_mem _ he0m (hg' i)) (hh0m i))
    rw [← hid, hK.1 _ he0m _ hd] at hlo
    calc S.snorm e0 * vectorSpectralNorm S b' ≤ S.snorm e0 * (C1 * (δ * S.snorm d)) :=
          mul_le_mul_of_nonneg_left hb'C (hsn e0)
      _ = C1 * (δ * (S.snorm e0 * S.snorm d)) := by ring
      _ ≤ C1 * vectorSpectralNorm S (∑ i, h0 i • b i + e0 • b') := mul_le_mul_of_nonneg_left hlo hC1pos
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last]
      refine ⟨d, hd, hd0, E, hEm, hE0, Fin.snoc (α := fun _ => S.Ainf) c'' 0, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]; exact zero_mem _
        · simp only [Fin.snoc_castSucc]; exact hc'' i
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro _; simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, hc''def]; intro hne; rw [if_neg hne]
      · rw [sum_filter_lt_last_eq_sum_castSucc]
        simp only [Fin.snoc_castSucc]
        rw [← hEzc, hz'def]
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro hlt; exact absurd hlt (lt_irrefl _)
        · intro _
          simp only [Fin.snoc_castSucc]
          refine (hst3 c'' hc'' i).trans ?_
          rw [← hEzc]
          have hsE := AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance.anorm_smul S hEm (hWA _ hz'W)
          have hX := mul_nonneg (mul_nonneg (hsn E) (hsn d)) (han b')
          calc K * vectorSpectralNorm S (E • z') ≤ K * (S.snorm E * (M0 * S.snorm d * vectorSpectralNorm S b')) :=
                mul_le_mul_of_nonneg_left (hsE.trans (mul_le_mul_of_nonneg_left hz'bd (hsn E))) hK0
            _ = (K * M0) * (S.snorm E * S.snorm d * vectorSpectralNorm S b') := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hM0K hX
    · simp only [Fin.snoc_castSucc]
      obtain ⟨dj, hdj, hdj0, ej, hej, hej0, cc, hcc, hcc0, heqj, hbd⟩ := hst4 j
      refine ⟨dj, hdj, hdj0, ej, hej, hej0, Fin.snoc (α := fun _ => S.Ainf) cc 0, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]; exact zero_mem _
        · simp only [Fin.snoc_castSucc]; exact hcc i
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro _; simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]; exact hcc0 i
      · rw [sum_filter_lt_castSucc_eq]
        simp only [Fin.snoc_castSucc]
        exact heqj
      · intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro hlt; exact absurd hlt (not_lt.2 (Fin.castSucc_lt_last j).le)
        · intro hlt
          simp only [Fin.snoc_castSucc]
          exact (hbd i (Fin.castSucc_lt_castSucc_iff.1 hlt)).trans (mul_le_mul_of_nonneg_right hKK'
            (mul_nonneg (mul_nonneg (hsn ej) (hsn dj)) (han _)))

end

end AbsoluteGrothendieck.UniformSenBounds.Core.OrthogonalizationSingleStep
