import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.LowerBoundStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.TriangularLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionLowerBound

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

noncomputable section

theorem connectionLowerBoundOtherClasses_holds : connectionLowerBoundOtherClasses := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW c q hc
  classical
  have htl := fun (K : ℝ) (k : ℕ) => AbsoluteGrothendieck.UniformSenBounds.Core.triangular_lower_bound_quotient p Cp G S hW K c hc k
  let cf : ℝ → ℝ := fun K => (Finset.range (q + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩
    (fun k => Classical.choose (htl K k))
  have hcf : ∀ K, 0 < cf K := fun K => (Finset.lt_inf'_iff _).mpr fun k _ =>
    (Classical.choose_spec (htl K k)).1
  have hcf_le : ∀ K k, k ≤ q → cf K ≤ Classical.choose (htl K k) := fun K k hk =>
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨cf, hcf, ?_⟩
  intro L Y n hT W naA XX P hWA hWna hleib hQ K hK1 k b cls hS x hx x' hx' hne h hh hcl D hD
  have hnn : ∀ u : Fin q → S.Ainf, 0 ≤ vectorSpectralNorm S u := fun u =>
    Real.iSup_nonneg fun _ => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _
  by_cases hD0 : D = 0
  · subst hD0
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S, mul_zero, mul_zero]
    exact hnn _
  obtain ⟨hmem, hcls, hAO, htri, R, hR⟩ := hS
  have hRinj : Function.Injective R := by
    intro a a' heq
    by_contra hne'
    exact hR (Matrix.det_zero_of_row_eq hne' (by funext j; simp [Matrix.of_apply, heq]))
  have hkq : k ≤ q := by simpa using Fintype.card_le_of_injective R hRinj
  choose dd hddA hdd0 ee heeA hee0 ccf hccA hcc0 heq hbd using htri
  let b2 : Fin k → Fin q → S.Ainf := fun j => if cls j = x' then b j else 0
  let cc2 : Fin k → Fin k → S.Ainf := fun j i => if cls j = x' then ccf j i else 0
  let d2 : Fin k → S.Ainf := fun j => if cls j = x' then dd j else 1
  let e2 : Fin k → S.Ainf := fun j => if cls j = x' then ee j else 1
  have h10 : (1 : S.Ainf) ≠ 0 := by
    intro h1
    have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_one S L
    rw [h1, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S] at h2
    exact zero_ne_one h2
  have hbA : ∀ j i, b j i ∈ S.A n ⊤ := fun j i => hWA _ (hmem j).1 i
  have hb2A : ∀ j i, b2 j i ∈ S.A n ⊤ := by
    intro j i; simp only [b2]; split_ifs
    · exact hbA j i
    · exact zero_mem _
  have hcc2A : ∀ j i, cc2 j i ∈ S.A n ⊤ := by
    intro j i; simp only [cc2]; split_ifs
    · exact hccA j i
    · exact zero_mem _
  have hsum2 : ∀ g : Fin k → S.Ainf, (∀ j, cls j ≠ x' → g j = 0) →
      ∑ j, g j • b2 j = ∑ j, g j • b j := by
    intro g hg
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b2]; split_ifs with hj
    · rfl
    · rw [hg j hj, zero_smul, zero_smul]
  have hAO2 : ∀ g : Fin k → S.Ainf, (∀ j, g j ∈ S.A n ⊤) → ∀ j,
      S.snorm (g j) * vectorSpectralNorm S (b2 j) ≤ K * vectorSpectralNorm S (∑ i, g i • b2 i) := by
    intro g hg j
    let g' : Fin k → S.Ainf := fun i => if cls i = x' then g i else 0
    have hg' : ∀ i, g' i ∈ S.A n ⊤ := fun i => by
      simp only [g']; split_ifs
      · exact hg i
      · exact zero_mem _
    have hs : ∑ i, g i • b2 i = ∑ i, g' i • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b2, g']; split_ifs <;> simp
    rw [hs]
    simp only [b2]
    split_ifs with hj
    · have := hAO g' hg' j
      simp only [g', if_pos hj] at this
      exact this
    · have h0 : vectorSpectralNorm S (0 : Fin q → S.Ainf) = 0 := by
        unfold vectorSpectralNorm; simp [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S]
      rw [h0, mul_zero]
      exact mul_nonneg (by linarith) (hnn _)
  have hleib2 : ∀ f ∈ S.A n ⊤, ∀ j, naA (f • b2 j) = Y.dA n f • b2 j + f • naA (b2 j) := by
    intro f hf j
    simp only [b2]; split_ifs
    · exact hleib f hf _ (hmem j).1
    · simp
  have hna2 : ∀ j i, naA (b2 j) i ∈ S.A n ⊤ := by
    intro j i; simp only [b2]; split_ifs
    · exact hWA _ (hWna _ (hmem j).1) i
    · simp only [map_zero, Pi.zero_apply]; exact zero_mem _
  have hde2 : ∀ j, d2 j ∈ S.A n ⊤ ∧ d2 j ≠ 0 ∧ e2 j ∈ S.A n ⊤ ∧ e2 j ≠ 0 := by
    intro j; simp only [d2, e2]; split_ifs
    · exact ⟨hddA j, hdd0 j, heeA j, hee0 j⟩
    · exact ⟨one_mem _, h10, one_mem _, h10⟩
  have heq2 : ∀ j, e2 j • (d2 j • naA (b2 j) - Y.dA n (d2 j) • b2 j -
      S.mono 0 (MvPowerSeries.C x') • (d2 j • b2 j)) =
      ∑ i ∈ Finset.univ.filter (fun i => i < j), cc2 j i • b2 i := by
    intro j
    by_cases hj : cls j = x'
    · simp only [b2, cc2, d2, e2, if_pos hj]
      have h1 := heq j
      rw [hj] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : cls i = x'
      · rw [if_pos hi]
      · rw [if_neg hi, hcc0 j i (by rw [hj]; exact hi), zero_smul, zero_smul]
    · simp only [b2, cc2, d2, e2, if_neg hj]
      simp
  have hbd2 : ∀ j i, i < j → S.snorm (cc2 j i) * vectorSpectralNorm S (b2 i) ≤
      K * (S.snorm (e2 j) * S.snorm (d2 j) * vectorSpectralNorm S (b2 j)) := by
    intro j i hij
    have hnn3 : 0 ≤ K * (S.snorm (e2 j) * S.snorm (d2 j) * vectorSpectralNorm S (b2 j)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg
        (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _))
        (hnn _))
    by_cases hj : cls j = x'
    · by_cases hi : cls i = x'
      · simp only [b2, cc2, d2, e2, if_pos hj, if_pos hi]
        exact hbd j i hij
      · simp only [cc2, if_pos hj]
        rw [hcc0 j i (by rw [hj]; exact hi), AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S, zero_mul]
        exact hnn3
    · simp only [cc2, if_neg hj]
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S, zero_mul]
      exact hnn3
  have hqlb : ∀ F ∈ S.A n ⊤, ∀ w ∈ S.A n ⊤, w ≠ 0 → c * (S.snorm F * S.snorm w) ≤
      S.snorm (Y.dA n F * w - F * Y.dA n w + S.mono 0 (MvPowerSeries.C (x' - x)) * (F * w)) :=
    hQ x hx x' hx' hne
  have hmain := (Classical.choose_spec (htl K k)).2 L Y n hT q naA b2 cc2 d2 e2 x' x hb2A hcc2A
    hAO2 hleib2 hna2 hde2 heq2 hbd2 hqlb h hh D hD hD0
  rw [hsum2 h hcl] at hmain
  refine le_trans ?_ hmain
  exact mul_le_mul_of_nonneg_right (hcf_le K k hkq)
    (mul_nonneg (hnn _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _))

end

end AbsoluteGrothendieck.UniformSenBounds.Core.ConnectionLowerBound
