import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.EquivarianceLemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Filter Topology Polynomial

set_option maxHeartbeats 1600000 in
theorem equivariantCoordinateFunctionals_thm (p : ℕ) (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] [IsAlgClosed L] [CharZero L] : equivariantCoordinateFunctionals p L := by
  classical
  intro K' C Ph0 H' F' r y Hgen G _ _ k th hp hnp hKc hdisc htot hCc hKC hCalg hCd hy0 hyi hmono
    hPc hPgen hPd hHgen hH' hreg hFc hHF hCF hFd hiso hfix hCst hFst hthH hthind
  have hKP : K' ≤ Ph0 := fun z hz => hPgen (Subfield.subset_closure (Or.inl hz))
  have hPH : Ph0 ≤ H' := fun z hz => by rw [hH']; exact Subfield.subset_closure (Or.inl hz)
  have hKH : K' ≤ H' := hKP.trans hPH
  obtain ⟨M, hM0, l, hl⟩ := exists_bounded_dual_functionals K' hKc hdisc k th hthind
  obtain ⟨B, hB0, hB⟩ := norm_functional_sum_le p K' Ph0 H' r y Hgen hp hnp hdisc htot hy0 hyi hmono hPc
    hPgen hPd hHgen hH' hreg
  set A := M * B with hA
  have hA0 : 0 ≤ A := mul_nonneg hM0 hB0
  have hladd : ∀ j z w, l j (z + w) = l j z + l j w := fun j => (hl j).2.1
  have hlneg : ∀ j z, l j (-z) = -l j z := by
    intro j z
    have h1 := hladd j z (-z)
    have h0 : l j 0 = 0 := by
      have := hladd j 0 0; simp only [add_zero] at this; linear_combination (-1 : L) * this
    rw [add_neg_cancel, h0] at h1
    linear_combination (-1 : L) * h1
  have hbound : ∀ j (ρ : finiteSumData L), sumDataIsAdmissible K' H' ρ →
      ‖sumDataFunctionalValue (l j) ρ‖ ≤ A * ‖sumDataValue ρ‖ := by
    intro j ρ hρ
    exact hB (Fin ρ.1) ρ.2.1 ρ.2.2 hρ.1 hρ.2 (l j) M hM0 (hladd j) (hl j).2.2.1 (hl j).2.2.2.1
  have hWD : ∀ j (ρ ρ' : finiteSumData L), sumDataIsAdmissible K' H' ρ → sumDataIsAdmissible K' H' ρ' →
      sumDataValue ρ = sumDataValue ρ' → sumDataFunctionalValue (l j) ρ = sumDataFunctionalValue (l j) ρ' := by
    intro j ρ ρ' hρ hρ' he
    have hv := sumDataIsAdmissible_app hρ (sumDataIsAdmissible_neg hρ')
    have h1 := hbound j _ hv
    rw [sumDataValue_app, sumDataValue_neg, he, add_neg_cancel, norm_zero, mul_zero,
      sumDataFunctionalValue_app, sumDataFunctionalValue_neg _ (hlneg j)] at h1
    have h2 := norm_le_zero_iff.mp h1
    linear_combination h2
  set P : L → Prop := fun z => ∃ ρ : finiteSumData L, sumDataIsAdmissible K' H' ρ ∧ sumDataValue ρ = z with hPdef
  set l0 : Fin k → L → L := fun j z =>
    if hz : P z then sumDataFunctionalValue (l j) hz.choose else 0 with hyp439
  have hl0 : ∀ j (ρ : finiteSumData L), sumDataIsAdmissible K' H' ρ → l0 j (sumDataValue ρ) = sumDataFunctionalValue (l j) ρ := by
    intro j ρ hρ
    have hz : P (sumDataValue ρ) := ⟨ρ, hρ, rfl⟩
    simp only [hyp439, dif_pos hz]
    exact hWD j _ _ hz.choose_spec.1 hρ hz.choose_spec.2
  have hPsub : ∀ z w, P z → P w → P (z - w) := by
    rintro z w ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
    exact ⟨_, sumDataIsAdmissible_app hρ (sumDataIsAdmissible_neg hρ'),
      by rw [sumDataValue_app, sumDataValue_neg, sub_eq_add_neg]⟩
  have hPadd : ∀ z w, P z → P w → P (z + w) := by
    rintro z w ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
    exact ⟨_, sumDataIsAdmissible_app hρ hρ', by rw [sumDataValue_app]⟩
  have hl0sub : ∀ j z w, P z → P w → l0 j (z - w) = l0 j z - l0 j w := by
    rintro j z w ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
    have e1 : sumDataValue ρ - sumDataValue ρ' = sumDataValue (sumDataAppend ρ (sumDataNeg ρ')) := by
      rw [sumDataValue_app, sumDataValue_neg, sub_eq_add_neg]
    rw [e1, hl0 j _ (sumDataIsAdmissible_app hρ (sumDataIsAdmissible_neg hρ')), hl0 j _ hρ, hl0 j _ hρ',
      sumDataFunctionalValue_app, sumDataFunctionalValue_neg _ (hlneg j), sub_eq_add_neg]
  have hl0add : ∀ j z w, P z → P w → l0 j (z + w) = l0 j z + l0 j w := by
    rintro j z w ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
    rw [← sumDataValue_app, hl0 j _ (sumDataIsAdmissible_app hρ hρ'), hl0 j _ hρ, hl0 j _ hρ', sumDataFunctionalValue_app]
  have hl0b : ∀ j z, P z → ‖l0 j z‖ ≤ A * ‖z‖ := by
    rintro j z ⟨ρ, hρ, rfl⟩
    rw [hl0 j _ hρ]; exact hbound j ρ hρ
  have hPsmul : ∀ c z, IsAlgebraic K' c → P z → P (c * z) ∧ ∀ j, l0 j (c * z) = c * l0 j z := by
    rintro c z hc ⟨ρ, hρ, rfl⟩
    have hv : sumDataIsAdmissible K' H' (sumDataSMul c ρ) :=
      ⟨hρ.1, fun m => (hc.isIntegral.mul (hρ.2 m).isIntegral).isAlgebraic⟩
    refine ⟨⟨_, hv, sumDataValue_smulR c ρ⟩, fun j => ?_⟩
    rw [← sumDataValue_smulR, hl0 j _ hv, hl0 j _ hρ, sumDataFunctionalValue_smulR]
  have hfixK : ∀ (σ : G), ∀ x ∈ K', σ • x = x := fun σ x hx => hfix σ x (hKH hx)
  have hPact : ∀ (σ : G) z, P z → P (σ • z) ∧ ∀ j, l0 j (σ • z) = σ • l0 j z := by
    rintro σ z ⟨ρ, hρ, rfl⟩
    set ρ' : finiteSumData L := ⟨ρ.1, (ρ.2.1, fun m => σ • ρ.2.2 m)⟩ with hρ'
    have hv : sumDataIsAdmissible K' H' ρ' := ⟨hρ.1, fun m => isAlgebraic_smul_of_fixes_subfield σ (hfixK σ) (hρ.2 m)⟩
    have e1 : σ • sumDataValue ρ = sumDataValue ρ' := by
      simp only [sumDataValue, hρ', Finset.smul_sum, smul_mul', hfix σ _ (hρ.1 _)]
      rfl
    refine ⟨⟨ρ', hv, e1.symm⟩, fun j => ?_⟩
    rw [e1, hl0 j _ hv, hl0 j _ hρ]
    simp only [sumDataFunctionalValue, hρ', Finset.smul_sum, smul_mul', hfixK σ _ ((hl j).1 _)]
    rfl
  have hPth : ∀ i, P (th i) ∧ ∀ j, l0 j (th i) = if i = j then 1 else 0 := by
    intro i
    have hv : sumDataIsAdmissible K' H' (⟨1, (fun _ => th i, fun _ => 1)⟩ : finiteSumData L) :=
      ⟨fun _ => hthH i, fun _ => isAlgebraic_one⟩
    have e1 : sumDataValue (⟨1, (fun _ => th i, fun _ => 1)⟩ : finiteSumData L) = th i := by
      simp [sumDataValue]
    refine ⟨⟨_, hv, e1⟩, fun j => ?_⟩
    rw [← e1, hl0 j _ hv]
    simp [sumDataFunctionalValue, (hl j).2.2.2.2 i]
  have hl0C : ∀ j z, P z → l0 j z ∈ C := by
    rintro j z ⟨ρ, hρ, rfl⟩
    rw [hl0 j _ hρ]
    exact C.sum_mem (fun m _ => C.mul_mem (hKC ((hl j).1 _)) (hCalg _ (hρ.2 m)))
  have hclos : ∀ z ∈ Subfield.closure ((H' : Set L) ∪ {w | IsAlgebraic K' w}), P z := by
    intro z hz
    set D := IntermediateField.adjoin H' {w : L | IsAlgebraic K' w} with hD
    have h1 := IntermediateField.adjoin_toSubfield H' {w : L | IsAlgebraic K' w}
    have h2 : Set.range (algebraMap H' L) = (H' : Set L) := by
      ext w; constructor
      · rintro ⟨u, rfl⟩; exact u.2
      · intro hw; exact ⟨⟨w, hw⟩, rfl⟩
    rw [h2] at h1
    have hzD : z ∈ D := by
      have : z ∈ D.toSubfield := by rw [h1]; exact hz
      exact this
    have halg : ∀ w ∈ {w : L | IsAlgebraic K' w}, IsAlgebraic H' w := fun w hw =>
      (isIntegral_of_subfield_le hKH (Set.mem_setOf_eq ▸ hw).isIntegral).isAlgebraic
    have hzA : z ∈ Algebra.adjoin H' {w : L | IsAlgebraic K' w} := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]; exact hzD
    clear hzD hz
    induction hzA using Algebra.adjoin_induction with
    | mem w hw =>
      refine ⟨⟨1, (fun _ => 1, fun _ => w)⟩, ⟨fun _ => H'.one_mem, fun _ => hw⟩, ?_⟩
      simp [sumDataValue]
    | algebraMap a =>
      refine ⟨⟨1, (fun _ => (a : L), fun _ => 1)⟩, ⟨fun _ => a.2, fun _ => isAlgebraic_one⟩, ?_⟩
      simp [sumDataValue]; rfl
    | add z w _ _ hz hw => exact hPadd z w hz hw
    | mul z w _ _ hz hw =>
      obtain ⟨ρ, hρ, rfl⟩ := hz
      obtain ⟨ρ', hρ', rfl⟩ := hw
      refine ⟨sumDataMul ρ ρ', ⟨fun m => H'.mul_mem (hρ.1 _) (hρ'.1 _),
        fun m => ((hρ.2 _).isIntegral.mul (hρ'.2 _).isIntegral).isAlgebraic⟩, sumDataValue_mulR ρ ρ'⟩
  have hdense : ∀ x ∈ (F' : Set L), ∀ ε : ℝ, 0 < ε → ∃ d, P d ∧ ‖x - d‖ < ε := by
    intro x hx ε hε
    obtain ⟨z, hz, hxz⟩ := hFd x hx ε hε
    exact ⟨z, hclos z hz, hxz⟩
  have hext : ∀ j, ∃ g : L → L, (∀ x ∈ (F' : Set L), ∃ d : ℕ → L, (∀ n, P (d n)) ∧
      Tendsto d atTop (𝓝 x)) ∧ ∀ x ∈ (F' : Set L), ∀ d : ℕ → L, (∀ n, P (d n)) →
        Tendsto d atTop (𝓝 x) → Tendsto (fun n => l0 j (d n)) atTop (𝓝 (g x)) := fun j =>
    orthonormalBaseExtension_lim P (l0 j) A hA0 hPsub (hl0sub j) (hl0b j) (F' : Set L) hdense
  choose g hgseq hglim using hext
  refine ⟨A, g, fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro x hx
    obtain ⟨d, hd, hdx⟩ := hgseq j x hx
    exact hCc.mem_of_tendsto (hglim j x hx d hd hdx) (Eventually.of_forall fun n => hl0C j _ (hd n))
  ·
    intro x hx z hz
    obtain ⟨d, hd, hdx⟩ := hgseq j x hx
    obtain ⟨d', hd', hdz⟩ := hgseq j z hz
    have h1 := hglim j (x + z) (F'.add_mem hx hz) (fun n => d n + d' n)
      (fun n => hPadd _ _ (hd n) (hd' n)) (hdx.add hdz)
    have h2 := (hglim j x hx d hd hdx).add (hglim j z hz d' hd' hdz)
    simp only [← hl0add j _ _ (hd _) (hd' _)] at h2
    exact tendsto_nhds_unique h1 h2
  ·
    intro c hc x hx
    obtain ⟨d, hd, hdx⟩ := hgseq j x hx
    have hcs : ∀ n : ℕ, ∃ c' : L, IsAlgebraic K' c' ∧ ‖c - c'‖ < 1 / ((n : ℝ) + 1) :=
      fun n => hCd c hc _ (by positivity)
    choose cs hcsa hcsc using hcs
    have hcsT : Tendsto cs atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev]; exact (hcsc n).le
    have h1 := hglim j (c * x) (F'.mul_mem (hCF hc) hx) (fun n => cs n * d n)
      (fun n => (hPsmul _ _ (hcsa n) (hd n)).1) (hcsT.mul hdx)
    have h2 := hcsT.mul (hglim j x hx d hd hdx)
    simp only [← fun n => (hPsmul _ _ (hcsa n) (hd n)).2 j] at h2
    exact tendsto_nhds_unique h1 h2
  ·
    intro x hx
    obtain ⟨d, hd, hdx⟩ := hgseq j x hx
    exact le_of_tendsto_of_tendsto' (hglim j x hx d hd hdx).norm (hdx.norm.const_mul A)
      (fun n => hl0b j _ (hd n))
  ·
    intro i
    have hthF : th i ∈ F' := hHF (hthH i)
    have h1 := hglim j (th i) hthF (fun _ => th i) (fun _ => (hPth i).1) tendsto_const_nhds
    rw [(hPth i).2 j] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  ·
    intro σ x hx
    obtain ⟨d, hd, hdx⟩ := hgseq j x hx
    have hc := isometry_cont hiso σ
    have h1 := hglim j (σ • x) (hFst σ x hx) (fun n => σ • d n)
      (fun n => (hPact σ _ (hd n)).1) ((hc.tendsto x).comp hdx)
    have h2 := (hc.tendsto (g j x)).comp (hglim j x hx d hd hdx)
    have e : (fun n => l0 j (σ • d n)) = (fun y => σ • y) ∘ (fun n => l0 j (d n)) := by
      funext n; exact (hPact σ _ (hd n)).2 j
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
