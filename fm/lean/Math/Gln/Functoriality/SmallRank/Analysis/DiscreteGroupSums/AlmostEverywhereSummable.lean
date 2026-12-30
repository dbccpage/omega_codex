import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open MeasureTheory Filter Topology SimpleTraceFormula
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]

theorem cs {X : Type} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] (f : X → ℂ)
    (hf : AEStronglyMeasurable f m) :
    ‖∫ w, f w ∂m‖ₑ ^ 2 ≤ ∫⁻ w, ‖f w‖ₑ ^ 2 ∂m := by
  have h1 : ‖∫ w, f w ∂m‖ₑ ≤ ∫⁻ w, ‖f w‖ₑ ∂m := enorm_integral_le_lintegral_enorm _
  have h2 : (∫⁻ w, ‖f w‖ₑ ∂m) ^ 2 ≤ ∫⁻ w, ‖f w‖ₑ ^ 2 ∂m := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq m (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (f := fun w => ‖f w‖ₑ) (g := fun _ => 1) hf.enorm aemeasurable_const
    simp only [mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at this
    have h3 := ENNReal.rpow_le_rpow this (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at h3
    norm_num at h3
    simpa using h3
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans h2

variable (μ : Measure H) [IsTwoSidedHaarMeasure μ]

theorem step_move (ψ : H → ℝ≥0∞) (hψ : Measurable ψ) (b k : H) (O O' : Set H) (hO : MeasurableSet O)
    (hO' : MeasurableSet O') (hk : ∀ h ∈ O, k * h ∈ O') :
    ∫⁻ h in O, ψ (b * (k * h)) ∂μ ≤ ∫⁻ h in O', ψ (b * h) ∂μ := by
  have e : ∫⁻ h in O', ψ (b * h) ∂μ = ∫⁻ h, O'.indicator (fun h => ψ (b * h)) (k * h) ∂μ := by
    rw [← lintegral_indicator hO',
      lintegral_mul_left_eq_self (μ := μ) (O'.indicator fun h => ψ (b * h)) k]
  rw [e]
  calc ∫⁻ h in O, ψ (b * (k * h)) ∂μ ≤ ∫⁻ h in O, O'.indicator (fun h => ψ (b * h)) (k * h) ∂μ :=
        setLIntegral_mono' hO fun h hh => by rw [Set.indicator_of_mem (hk h hh)]
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem unfold (Γ : Subgroup H) [Countable Γ] (D : Set H) (hD : IsFundamentalDomain Γ D μ)
    (ψ : H → ℝ≥0∞) (hψ : Measurable ψ) (hinv : ∀ γ ∈ Γ, ∀ g, ψ (γ * g) = ψ g) (b : H) (O' : Set H)
    (hO' : MeasurableSet O') :
    ∫⁻ h in O', ψ (b * h) ∂μ =
      ∫⁻ g in D, (∑' γ : Γ, {g | b⁻¹ * g ∈ O'}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g)) * ψ g ∂μ := by
  have hS : MeasurableSet {g | b⁻¹ * g ∈ O'} := (measurable_const_mul b⁻¹) hO'
  have e1 : ∫⁻ h in O', ψ (b * h) ∂μ = ∫⁻ g, {g | b⁻¹ * g ∈ O'}.indicator ψ g ∂μ := by
    rw [← lintegral_indicator hO', ← lintegral_mul_left_eq_self (μ := μ) ({g | b⁻¹ * g ∈ O'}.indicator ψ) b]
    refine lintegral_congr fun h => ?_
    by_cases hh : h ∈ O'
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (by simpa using hh)]
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (by simpa using hh)]
  rw [e1, hD.lintegral_eq_tsum'']
  have hc : ∀ γ : Γ, Measurable fun g => {g | b⁻¹ * g ∈ O'}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) := fun γ =>
    (measurable_const.indicator hS).comp (measurable_const_mul _)
  simp only [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (f := fun (γ : Γ) g => {g | b⁻¹ * g ∈ O'}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) * ψ g) fun γ => ((hc γ).mul hψ).aemeasurable]
  refine tsum_congr fun γ => lintegral_congr fun g => ?_
  show {g | b⁻¹ * g ∈ O'}.indicator ψ (γ.1 * g) = _
  by_cases hh : γ.1 * g ∈ {g | b⁻¹ * g ∈ O'}
  · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, one_mul, hinv _ γ.2]
  · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh, zero_mul]

theorem ae_summable (Γ : Subgroup H) [Countable Γ] (D : Set H) (hD : IsFundamentalDomain Γ D μ)
    (φ : H → ℂ) (hc : Continuous φ) (hinv : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hL : MemLp φ 2 (μ.restrict D))
    (U : Subgroup H) (ν : Measure U) (F : Set U) (hF : ν F = 1) (hNF : NullMeasurableSet F ν)
    (a : H) (q : ℝ) (K' O : Set H) (hK'c : IsCompact K') (hK' : ∀ n : ℕ, ∀ w ∈ F, (a ^ n)⁻¹ * w.1 * a ^ n ∈ K')
    (hO : IsCompact O) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hq : 0 < q)
    (hcnt : ∀ g, ∑' n : ℕ, ENNReal.ofReal (q ^ n)⁻¹ *
      ∑' γ : Γ, {g | (a ^ n)⁻¹ * g ∈ K' * O}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) ≤ C) :
    ∀ᵐ h ∂μ, h ∈ O → Summable fun n : ℕ => (q ^ n)⁻¹ * ‖∫ w in F, φ (w.1 * (a ^ n * h)) ∂ν‖ ^ 2 := by
  set m := ν.restrict F with hm
  haveI : IsProbabilityMeasure m := ⟨by rw [hm, Measure.restrict_apply_univ, hF]⟩
  set ψ : H → ℝ≥0∞ := fun g => ‖φ g‖ₑ ^ 2 with hψd
  have hψ : Measurable ψ := hc.measurable.enorm.pow_const 2
  have hψi : ∀ γ ∈ Γ, ∀ g, ψ (γ * g) = ψ g := fun γ h g => by simp only [hψd, hinv γ h g]
  have hOm : MeasurableSet O := hO.measurableSet
  have hOc : IsCompact (K' * O) := hK'c.mul hO
  have hO'm : MeasurableSet (K' * O) := hOc.measurableSet
  set G : ℕ → H → ℝ≥0∞ := fun n h => ∫⁻ w, ψ (w.1 * (a ^ n * h)) ∂m with hGd
  have hJ : ∀ n, Measurable fun p : H × U => ψ (p.2.1 * (a ^ n * p.1)) := fun n =>
    hψ.comp (Continuous.measurable (by fun_prop))
  have hG : ∀ n, Measurable (G n) := fun n => (hJ n).lintegral_prod_right'
  have h2 : ∀ n, ∫⁻ h in O, G n h ∂μ ≤ ∫⁻ h in K' * O, ψ (a ^ n * h) ∂μ := fun n => by
    rw [hGd]
    simp only
    rw [lintegral_lintegral_swap (hJ n).aemeasurable]
    have : ∀ᵐ w ∂m, ∫⁻ h in O, ψ (w.1 * (a ^ n * h)) ∂μ ≤ ∫⁻ h in K' * O, ψ (a ^ n * h) ∂μ := by
      filter_upwards [ae_restrict_mem₀ hNF] with w hw
      have := step_move μ ψ hψ (a ^ n) ((a ^ n)⁻¹ * w.1 * a ^ n) O (K' * O) hOm hO'm
        fun h hh => Set.mul_mem_mul (hK' n w hw) hh
      refine le_trans (le_of_eq ?_) this
      refine lintegral_congr fun h => ?_
      congr 1
      group
    refine (lintegral_mono_ae this).trans ?_
    simp
  set A : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (q ^ n)⁻¹ with hA
  set Nn : ℕ → H → ℝ≥0∞ := fun n g => ∑' γ : Γ, {g | (a ^ n)⁻¹ * g ∈ K' * O}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) with hNd
  have hNm : ∀ n, Measurable (Nn n) := fun n => Measurable.tsum fun γ =>
    (measurable_const.indicator ((measurable_const_mul _) hO'm)).comp (measurable_const_mul _)
  have hfin : ∫⁻ g in D, ψ g ∂μ < ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num) hL.eLpNorm_lt_top
    simpa [hψd] using this
  have hsum : ∫⁻ h in O, ∑' n, A n * G n h ∂μ < ⊤ := by
    rw [lintegral_tsum fun n => ((hG n).const_mul _).aemeasurable]
    calc ∑' n, ∫⁻ h in O, A n * G n h ∂μ ≤ ∑' n, ∫⁻ g in D, A n * Nn n g * ψ g ∂μ := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [lintegral_const_mul _ (hG n)]
          simp only [mul_assoc]
          rw [lintegral_const_mul (f := fun g => Nn n g * ψ g) _ ((hNm n).mul hψ)]
          refine mul_le_mul' le_rfl ((h2 n).trans (le_of_eq ?_))
          exact unfold μ Γ D hD ψ hψ hψi (a ^ n) (K' * O) hO'm |>.trans (by simp [hNd])
      _ = ∫⁻ g in D, (∑' n, A n * Nn n g) * ψ g ∂μ := by
          simp only [← ENNReal.tsum_mul_right]
          exact (lintegral_tsum fun n => (((hNm n).const_mul _).mul hψ).aemeasurable).symm
      _ ≤ ∫⁻ g in D, C * ψ g ∂μ := lintegral_mono fun g => by gcongr; exact hcnt g
      _ < ⊤ := by
          rw [lintegral_const_mul _ hψ]
          exact ENNReal.mul_lt_top hC.lt_top hfin
  have hae : ∀ᵐ h ∂(μ.restrict O), ∑' n, A n * G n h < ⊤ :=
    ae_lt_top (Measurable.tsum fun n => (hG n).const_mul _) hsum.ne
  rw [ae_restrict_iff' hOm] at hae
  filter_upwards [hae] with h hh hO
  have hb := hh hO
  have key : ∀ n : ℕ, ENNReal.ofReal ((q ^ n)⁻¹ * ‖∫ w in F, φ (w.1 * (a ^ n * h)) ∂ν‖ ^ 2) ≤ A n * G n h := fun n => by
    have hq' : 0 ≤ (q ^ n)⁻¹ := by positivity
    rw [ENNReal.ofReal_mul hq']
    gcongr
    have := cs m (fun w => φ (w.1 * (a ^ n * h)))
      (Continuous.aestronglyMeasurable (by fun_prop))
    refine le_trans (le_of_eq ?_) this
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have := ENNReal.summable_toReal (ne_top_of_le_ne_top hb.ne (ENNReal.tsum_le_tsum key))
  refine this.congr fun n => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Filter Topology SimpleTraceFormula
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
open Classical in
theorem cover_pow {H : Type} [Group H] (V : Set H) (a : H) (T1 : Finset H)
    (hV : ∀ x ∈ V, ∃ t ∈ T1, ∃ y ∈ V, a * x * a⁻¹ = t * y) (n : ℕ) :
    ∃ T : Finset H, T.card ≤ T1.card ^ n ∧ ∀ x ∈ V, ∃ t ∈ T, ∃ y ∈ V, a ^ n * x * (a ^ n)⁻¹ = t * y := by
  induction n with
  | zero => exact ⟨{1}, by simp, fun x hx => ⟨1, by simp, x, hx, by simp⟩⟩
  | succ n ih =>
    obtain ⟨T, hT, h⟩ := ih
    refine ⟨Finset.image₂ (fun t t1 => a * t * a⁻¹ * t1) T T1, ?_, fun x hx => ?_⟩
    · refine Finset.card_image₂_le _ _ _ |>.trans ?_
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ hT
    · obtain ⟨t, ht, y, hy, e⟩ := h x hx
      obtain ⟨t1, ht1, y1, hy1, e1⟩ := hV y hy
      refine ⟨_, Finset.mem_image₂_of_mem ht ht1, y1, hy1, ?_⟩
      have : a ^ (n + 1) * x * (a ^ (n + 1))⁻¹ = a * (a ^ n * x * (a ^ n)⁻¹) * a⁻¹ := by
        rw [pow_succ']; group
      rw [this, e, mul_assoc (a * t * a⁻¹), ← e1]
      group
open Classical in
theorem exists_finset_conj_pow_mem_card_le {H : Type} [Group H] (Γ : Subgroup H) (V Y R W : Set H) (a : H) (T1 : Finset H)
    (hV : ∀ x ∈ V, ∃ t ∈ T1, ∃ y ∈ V, a * x * a⁻¹ = t * y) (m : ℕ)
    (hR : ∀ r ∈ R, ∃ x ∈ V, ∃ y ∈ Y, r = a ^ m * x * (a ^ m)⁻¹ * y) (hY : ∀ y ∈ Y, a * y = y * a)
    (hW : W.Finite) (hWm : ∀ z ∈ Γ, ∀ x ∈ V, ∀ y ∈ Y, ∀ x' ∈ V, ∀ y' ∈ Y, z = (x * y)⁻¹ * (x' * y') → z ∈ W) (n : ℕ) :
    ∃ s : Finset H, s.card ≤ T1.card ^ (n + m) * hW.toFinset.card ∧
      ∀ γ ∈ Γ, (a ^ n)⁻¹ * γ * a ^ n ∈ R → γ ∈ s := by
  obtain ⟨T, hT, h⟩ := cover_pow V a T1 hV (n + m)
  let S : H → Set H := fun t => {γ | γ ∈ Γ ∧ ∃ x ∈ V, ∃ y ∈ Y, γ = t * (x * y)}
  let g0 : H → H := fun t => if h : (S t).Nonempty then h.some else 1
  refine ⟨T.biUnion fun t => hW.toFinset.image fun w => g0 t * w,
    (Finset.card_biUnion_le_card_mul _ _ _ fun t _ => Finset.card_image_le).trans
      (Nat.mul_le_mul_right _ hT), fun γ hγ hr => ?_⟩
  obtain ⟨x, hx, y, hy, e⟩ := hR _ hr
  obtain ⟨t, ht, x', hx', e'⟩ := h x hx
  have hc : ∀ k : ℕ, a ^ k * y = y * a ^ k := fun k => ((show Commute a y from hY y hy).pow_left k).eq
  have e2 : γ = t * (x' * y) := by
    have h1 : γ = a ^ n * ((a ^ n)⁻¹ * γ * a ^ n) * (a ^ n)⁻¹ := by group
    rw [h1, e, ← mul_assoc t, ← e']
    have h2 : (a ^ n)⁻¹ * y = y * (a ^ n)⁻¹ := (((show Commute a y from hY y hy).pow_left n).inv_left).eq
    rw [pow_add]
    simp only [mul_assoc, mul_inv_rev]
    rw [h2]
  have hS : γ ∈ S t := ⟨hγ, x', hx', y, hy, e2⟩
  have hne : (S t).Nonempty := ⟨γ, hS⟩
  obtain ⟨h0Γ, x0, hx0, y0, hy0, e0⟩ := hne.some_mem
  refine Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨(g0 t)⁻¹ * γ, ?_, by simp⟩⟩
  have eg : g0 t = hne.some := dif_pos hne
  rw [Set.Finite.mem_toFinset]
  refine hWm _ (Γ.mul_mem (Γ.inv_mem (eg ▸ h0Γ)) hγ) x0 hx0 y0 hy0 x' hx' y hy ?_
  rw [eg, e0, e2]
  group
open Classical in
theorem exists_const_finset_card_le_mul_pow {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (Γ U : Subgroup H) (P V : Set H)
    (a : H) (T1 : Finset H) (hUc : IsClosed (U : Set H)) (hVc : IsCompact V)
    (hV : ∀ x ∈ V, ∃ t ∈ T1, ∃ y ∈ V, a * x * a⁻¹ = t * y)
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hnorm : ∀ u ∈ U, a⁻¹ * u * a ∈ U)
    (hd : ∀ Q : Set H, IsCompact Q → ∃ Qd : Set H, IsCompact Qd ∧ ∀ (n : ℕ), ∀ γ ∈ Γ, γ ∈ P → (a ^ n)⁻¹ * γ * a ^ n ∈ Q →
      ∃ t ∈ Γ, t ∈ Qd ∧ a * t = t * a ∧ γ * t⁻¹ ∈ U)
    (hU : ∀ R : Set H, IsCompact R → R ⊆ U → ∃ (m : ℕ) (Y : Set H), IsCompact Y ∧ (∀ y ∈ Y, a * y = y * a) ∧
      ∀ r ∈ R, ∃ x ∈ V, ∃ y ∈ Y, r = a ^ m * x * (a ^ m)⁻¹ * y)
    (Q : Set H) (hQ : IsCompact Q) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ s : Finset H, s.card ≤ c * T1.card ^ n ∧
      ∀ γ ∈ Γ, γ ∈ P → (a ^ n)⁻¹ * γ * a ^ n ∈ Q → γ ∈ s := by
  obtain ⟨Qd, hQd, hdd⟩ := hd Q hQ
  have hTf := disc Qd hQd
  have hcl : ∀ t : H, ∃ c : ℕ, ∀ n : ℕ, ∃ s : Finset H, s.card ≤ c * T1.card ^ n ∧
      ∀ γ ∈ Γ, (a ^ n)⁻¹ * γ * a ^ n ∈ (Q * {t⁻¹}) ∩ U → γ ∈ s := fun t => by
    have hR : IsCompact ((Q * {t⁻¹}) ∩ (U : Set H)) :=
      (hQ.mul isCompact_singleton).inter_right hUc
    obtain ⟨m, Y, hYc, hYa, hRd⟩ := hU _ hR Set.inter_subset_right
    have hWc : IsCompact ((V * Y)⁻¹ * (V * Y)) := ((hVc.mul hYc).inv).mul (hVc.mul hYc)
    have hW := disc _ hWc
    refine ⟨T1.card ^ m * hW.toFinset.card, fun n => ?_⟩
    obtain ⟨s, hs, h⟩ := exists_finset_conj_pow_mem_card_le Γ V Y _ _ a T1 hV m hRd hYa hW (fun z hz x hx y hy x' hx' y' hy' e =>
      ⟨e ▸ Set.mul_mem_mul (Set.inv_mem_inv.2 (Set.mul_mem_mul hx hy)) (Set.mul_mem_mul hx' hy'), hz⟩) n
    refine ⟨s, hs.trans (le_of_eq ?_), h⟩
    rw [pow_add]; ring
  choose c hc using hcl
  refine ⟨∑ t ∈ hTf.toFinset, c t, fun n => ?_⟩
  choose s hs hsm using fun t => hc t n
  refine ⟨hTf.toFinset.biUnion fun t => (s t).image fun x => x * t, ?_, fun γ hγ hP hq => ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ => Finset.card_image_le.trans (hs t)
  · obtain ⟨t, htΓ, htd, hta, htU⟩ := hdd n γ hγ hP hq
    refine Finset.mem_biUnion.2 ⟨t, hTf.mem_toFinset.2 ⟨htd, htΓ⟩, Finset.mem_image.2 ⟨γ * t⁻¹, ?_, by simp⟩⟩
    refine hsm t _ (Γ.mul_mem hγ (Γ.inv_mem htΓ)) ⟨?_, ?_⟩
    · have hcm : Commute a t := hta
      have e : (a ^ n)⁻¹ * (γ * t⁻¹) * a ^ n = (a ^ n)⁻¹ * γ * a ^ n * t⁻¹ := by
        have := ((hcm.pow_left n).inv_right).eq
        simp only [mul_assoc]
        rw [this]
      rw [e]
      exact Set.mul_mem_mul hq rfl
    · have : ∀ k : ℕ, ∀ u ∈ U, (a ^ k)⁻¹ * u * a ^ k ∈ U := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          intro u hu
          have := hnorm _ (ih u hu)
          convert this using 1
          rw [pow_succ]; group
      exact this n _ htU
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Filter Topology SimpleTraceFormula
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
open Classical in
theorem tsum_ind_le {H : Type} [Group H] (Γ : Subgroup H) (S : Set H) (g γ0 : H) (s : Finset H)
    (h : ∀ γ : Γ, γ.1 * g ∈ S → γ.1 * γ0⁻¹ ∈ s) :
    ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) ≤ s.card := by
  let G : H → ℝ≥0∞ := (s : Set H).indicator fun _ => 1
  have hi : Function.Injective fun γ : Γ => γ.1 * γ0⁻¹ := fun x y e =>
    Subtype.ext (mul_right_cancel e)
  calc ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) ≤ ∑' γ : Γ, G (γ.1 * γ0⁻¹) :=
        ENNReal.tsum_le_tsum fun γ => by
          by_cases hh : γ.1 * g ∈ S
          · simp [G, Set.indicator_of_mem hh, Set.indicator_of_mem (show _ ∈ (s : Set H) from h γ hh)]
          · simp [Set.indicator_of_notMem hh]
    _ ≤ ∑' y, G y := ENNReal.tsum_comp_le_tsum_of_injective hi G
    _ = s.card := by
        rw [tsum_eq_sum (s := s) fun y hy => by simp [G, hy]]
        simp [G, Finset.sum_congr rfl fun y (hy : y ∈ s) => Set.indicator_of_mem (show y ∈ (s : Set H) from hy) (fun _ => (1 : ℝ≥0∞))]

open Classical in
theorem bound {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (Γ : Subgroup H) (P : Set H) (a : H)
    (q l : ℝ) (hq : 1 ≤ q) (hl : 0 < l) (b : H → ℝ) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    (binv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, b (γ * x) = b x)
    (uniq : ∀ γ ∈ Γ, ∀ x, 0 < b x → 0 < b (γ * x) → γ ∈ P)
    (O' : Set H) (hO' : IsCompact O') (C1 : ℝ) (hb : ∀ n : ℕ, ∀ o ∈ O', |b (a ^ n * o) - n * l| ≤ C1)
    (c : ℕ) (hc : ∀ n : ℕ, ∃ s : Finset H, (s.card : ℝ) ≤ c * q ^ n ∧
      ∀ γ ∈ Γ, γ ∈ P → (a ^ n)⁻¹ * γ * a ^ n ∈ O' * O'⁻¹ → γ ∈ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g, ∑' n : ℕ, ENNReal.ofReal (q ^ n)⁻¹ *
      ∑' γ : Γ, {g | (a ^ n)⁻¹ * g ∈ O'}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) ≤ C := by
  have hq0 : 0 < q := by linarith
  set Qs := O' * O'⁻¹ with hQs
  have hQc : IsCompact Qs := hO'.mul hO'.inv
  have conj : ∀ (n : ℕ) (γ γ0 g : H), (a ^ n)⁻¹ * (γ * g) ∈ O' → (a ^ n)⁻¹ * (γ0 * g) ∈ O' →
      (a ^ n)⁻¹ * (γ * γ0⁻¹) * a ^ n ∈ Qs := fun n γ γ0 g h h0 => by
    have := Set.mul_mem_mul h (Set.inv_mem_inv.2 h0)
    convert this using 1
    group
  have hpos : ∀ (n : ℕ) (γ g : H), C1 < n * l → (a ^ n)⁻¹ * (γ * g) ∈ O' → 0 < b (γ * g) := fun n γ g h1 h => by
    have := hb n _ h
    rw [mul_inv_cancel_left, abs_le] at this
    linarith [this.1]
  obtain ⟨n0, hn0⟩ := exists_nat_gt (C1 / l)
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * C1 / l)
  rw [div_lt_iff₀ hl] at hn0 hL
  have hlarge : ∀ n : ℕ, n0 ≤ n → C1 < n * l := fun n h => hn0.trans_le (by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl.le)
  have hfin : ∀ n : ℕ, (((fun x => a ^ n * x * (a ^ n)⁻¹) '' Qs) ∩ Γ).Finite := fun n =>
    disc _ (hQc.image (by fun_prop))
  set B : ℝ≥0∞ := c + ∑ n ∈ Finset.range n0, ((hfin n).toFinset.card : ℝ≥0∞) with hB
  have hBt : B ≠ ⊤ := by
    rw [hB]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.sum_ne_top.2 fun n _ => ENNReal.natCast_ne_top _⟩
  set N : ℕ → H → ℝ≥0∞ := fun n g => ∑' γ : Γ, {g | (a ^ n)⁻¹ * g ∈ O'}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1 * g) with hN
  have hzero : ∀ n g, (¬ ∃ γ : Γ, (a ^ n)⁻¹ * (γ.1 * g) ∈ O') → N n g = 0 := fun n g h => by
    push_neg at h
    refine ENNReal.tsum_eq_zero.2 fun γ => Set.indicator_of_notMem (show γ.1 * g ∉ {g | (a ^ n)⁻¹ * g ∈ O'} from h γ) _
  have hA1 : ∀ n : ℕ, ENNReal.ofReal (q ^ n)⁻¹ ≤ 1 := fun n => by
    rw [ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq)
  have hterm : ∀ n g, ENNReal.ofReal (q ^ n)⁻¹ * N n g ≤ B := fun n g => by
    by_cases hne : ∃ γ : Γ, (a ^ n)⁻¹ * (γ.1 * g) ∈ O'
    · obtain ⟨γ0, h0⟩ := hne
      by_cases hn : n0 ≤ n
      · obtain ⟨s, hs, hm⟩ := hc n
        have h1 : N n g ≤ s.card := tsum_ind_le Γ _ g γ0.1 s fun γ hγ => by
          have hγ' : (a ^ n)⁻¹ * (γ.1 * g) ∈ O' := hγ
          refine hm _ (Γ.mul_mem γ.2 (Γ.inv_mem γ0.2)) (uniq _ (Γ.mul_mem γ.2 (Γ.inv_mem γ0.2)) (γ0.1 * g)
            (hpos n _ _ (hlarge n hn) h0) ?_) (conj n _ _ g hγ' h0)
          have := hpos n _ _ (hlarge n hn) hγ'
          simpa [mul_assoc] using this
        calc ENNReal.ofReal (q ^ n)⁻¹ * N n g ≤ ENNReal.ofReal (q ^ n)⁻¹ * ENNReal.ofReal (c * q ^ n) := by
              refine mul_le_mul' le_rfl (h1.trans ?_)
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hs
          _ = c := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              have : (q ^ n)⁻¹ * (c * q ^ n) = c := by field_simp
              rw [this, ENNReal.ofReal_natCast]
          _ ≤ B := le_self_add
      · have h1 : N n g ≤ (hfin n).toFinset.card := tsum_ind_le Γ _ g γ0.1 _ fun γ hγ => by
          refine (hfin n).mem_toFinset.2 ⟨⟨_, conj n _ _ g hγ h0, ?_⟩, Γ.mul_mem γ.2 (Γ.inv_mem γ0.2)⟩
          group
        calc _ ≤ 1 * N n g := mul_le_mul' (hA1 n) le_rfl
          _ ≤ (hfin n).toFinset.card := by rw [one_mul]; exact h1
          _ ≤ ∑ n ∈ Finset.range n0, ((hfin n).toFinset.card : ℝ≥0∞) :=
              Finset.single_le_sum (f := fun n => ((hfin n).toFinset.card : ℝ≥0∞)) (fun _ _ => zero_le)
                (Finset.mem_range.2 (not_le.1 hn))
          _ ≤ B := le_add_self
    · rw [hzero n g hne, mul_zero]; exact zero_le
  have hclose : ∀ n n1 g, n0 ≤ n → n0 ≤ n1 → (∃ γ : Γ, (a ^ n)⁻¹ * (γ.1 * g) ∈ O') →
      (∃ γ : Γ, (a ^ n1)⁻¹ * (γ.1 * g) ∈ O') → n ≤ n1 + L := fun n n1 g hn hn1 ⟨γ, h⟩ ⟨γ1, h1⟩ => by
    have p := hpos n _ _ (hlarge n hn) h
    have p1 := hpos n1 _ _ (hlarge n1 hn1) h1
    have hmem : γ1.1 * γ.1⁻¹ ∈ Γ := Γ.mul_mem γ1.2 (Γ.inv_mem γ.2)
    have e : γ1.1 * γ.1⁻¹ * (γ.1 * g) = γ1.1 * g := by group
    have hP := uniq _ hmem (γ.1 * g) p (by rw [e]; exact p1)
    have hbe : b (γ1.1 * g) = b (γ.1 * g) := by rw [← e, binv _ hmem hP]
    have b1 := hb n _ h
    have b2 := hb n1 _ h1
    rw [mul_inv_cancel_left] at b1 b2
    rw [abs_le] at b1 b2
    by_contra hlt
    push_neg at hlt
    have : ((n1 : ℝ) + L + 1) ≤ n := by exact_mod_cast hlt
    nlinarith [b1.1, b1.2, b2.1, b2.2]
  refine ⟨(n0 + (2 * L + 1) : ℕ) * B, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hBt, fun g => ?_⟩
  set Sg : Set ℕ := {n | n0 ≤ n ∧ ∃ γ : Γ, (a ^ n)⁻¹ * (γ.1 * g) ∈ O'} with hSg
  let fs : Finset ℕ := Finset.range n0 ∪ (if h : Sg.Nonempty then Finset.Icc (h.some - L) (h.some + L) else ∅)
  have hcard : fs.card ≤ n0 + (2 * L + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range]
    refine Nat.add_le_add_left ?_ _
    split_ifs with h
    · rw [Nat.card_Icc]; omega
    · simp
  have hsupp : ∀ n ∉ fs, ENNReal.ofReal (q ^ n)⁻¹ * N n g = 0 := fun n hn => by
    by_cases hne : ∃ γ : Γ, (a ^ n)⁻¹ * (γ.1 * g) ∈ O'
    · exfalso
      refine hn (Finset.mem_union.2 ?_)
      by_cases h0 : n < n0
      · exact Or.inl (Finset.mem_range.2 h0)
      · have hS : Sg.Nonempty := ⟨n, not_lt.1 h0, hne⟩
        refine Or.inr ?_
        rw [dif_pos hS, Finset.mem_Icc]
        have m := hS.some_mem
        have c1 := hclose n _ g (not_lt.1 h0) m.1 hne m.2
        have c2 := hclose _ n g m.1 (not_lt.1 h0) m.2 hne
        omega
    · rw [hzero n g hne, mul_zero]
  rw [tsum_eq_sum hsupp]
  calc ∑ n ∈ fs, ENNReal.ofReal (q ^ n)⁻¹ * N n g ≤ ∑ n ∈ fs, B := Finset.sum_le_sum fun n _ => hterm n g
    _ = fs.card * B := by simp
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard) le_rfl
end TranslateSummability
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Filter Topology SimpleTraceFormula
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TranslateSummability
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H]
theorem contract (a : H) (V Y : Set H) (hV : ∀ x ∈ V, a⁻¹ * x * a ∈ V) (m : ℕ) (hY : ∀ y ∈ Y, a * y = y * a)
    (n : ℕ) (w x y : H) (hx : x ∈ V) (hy : y ∈ Y) (hw : w = a ^ m * x * (a ^ m)⁻¹ * y) :
    (a ^ n)⁻¹ * w * a ^ n ∈ ((fun x => a ^ m * x * (a ^ m)⁻¹) '' V) * Y := by
  have hV' : ∀ k : ℕ, ∀ x ∈ V, (a ^ k)⁻¹ * x * a ^ k ∈ V := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have := hV _ (ih x hx)
      convert this using 1
      rw [pow_succ]; group
  have c1 : y * a ^ n = a ^ n * y := (((show Commute a y from hY y hy).pow_left n).eq).symm
  have e : (a ^ n)⁻¹ * w * a ^ n = (a ^ m * ((a ^ n)⁻¹ * x * a ^ n) * (a ^ m)⁻¹) * y := by
    calc (a ^ n)⁻¹ * w * a ^ n = (a ^ n)⁻¹ * (a ^ m * x * (a ^ m)⁻¹) * (y * a ^ n) := by rw [hw]; group
      _ = (a ^ n)⁻¹ * (a ^ m * x * (a ^ m)⁻¹) * (a ^ n * y) := by rw [c1]
      _ = _ := by group
  rw [e]
  exact Set.mul_mem_mul ⟨_, hV' n x hx, rfl⟩ hy
theorem final_abs (μ : Measure H) [IsTwoSidedHaarMeasure μ] (Γ : Subgroup H) [Countable Γ] (D : Set H) (hD : IsFundamentalDomain Γ D μ)
    (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    (φ : H → ℂ) (hc : Continuous φ) (hinv : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (hL : MemLp φ 2 (μ.restrict D))
    (U : Subgroup H) (hUc : IsClosed (U : Set H)) (ν : Measure U) (F : Set U) (hF : ν F = 1) (hNF : NullMeasurableSet F ν)
    (hFc : ∃ Kc : Set U, IsCompact Kc ∧ F ⊆ Kc) (a : H) (V : Set H) (T1 : Finset H) (q : ℝ) (hq : 1 < q)
    (hT : (T1.card : ℝ) ≤ q) (hVc : IsCompact V) (hV : ∀ x ∈ V, ∃ t ∈ T1, ∃ y ∈ V, a * x * a⁻¹ = t * y)
    (hV2 : ∀ x ∈ V, a⁻¹ * x * a ∈ V) (hnorm : ∀ u ∈ U, a⁻¹ * u * a ∈ U) (P : Set H)
    (hd : ∀ Q : Set H, IsCompact Q → ∃ Qd : Set H, IsCompact Qd ∧ ∀ (n : ℕ), ∀ γ ∈ Γ, γ ∈ P → (a ^ n)⁻¹ * γ * a ^ n ∈ Q →
      ∃ t ∈ Γ, t ∈ Qd ∧ a * t = t * a ∧ γ * t⁻¹ ∈ U)
    (hU : ∀ R : Set H, IsCompact R → R ⊆ U → ∃ (m : ℕ) (Y : Set H), IsCompact Y ∧ (∀ y ∈ Y, a * y = y * a) ∧
      ∀ r ∈ R, ∃ x ∈ V, ∃ y ∈ Y, r = a ^ m * x * (a ^ m)⁻¹ * y)
    (b : H → ℝ) (binv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, b (γ * x) = b x)
    (uniq : ∀ γ ∈ Γ, ∀ x, 0 < b x → 0 < b (γ * x) → γ ∈ P)
    (hb : ∀ O' : Set H, IsCompact O' → ∃ C1 : ℝ, ∀ n : ℕ, ∀ o ∈ O', |b (a ^ n * o) - n * Real.log q| ≤ C1)
    (O : Set H) (hO : IsCompact O) :
    ∀ᵐ h ∂μ, h ∈ O → Summable fun n : ℕ => (q ^ n)⁻¹ * ‖∫ w in F, φ (w.1 * (a ^ n * h)) ∂ν‖ ^ 2 := by
  obtain ⟨Kc, hKc, hFK⟩ := hFc
  have hRc : IsCompact (Subtype.val '' Kc) := hKc.image continuous_subtype_val
  obtain ⟨m, Y, hYc, hYa, hRd⟩ := hU _ hRc (by rintro _ ⟨w, -, rfl⟩; exact w.2)
  have hK'c : IsCompact (((fun x => a ^ m * x * (a ^ m)⁻¹) '' V) * Y) :=
    (hVc.image (by fun_prop)).mul hYc
  have hK' : ∀ n : ℕ, ∀ w ∈ F, (a ^ n)⁻¹ * w.1 * a ^ n ∈ ((fun x => a ^ m * x * (a ^ m)⁻¹) '' V) * Y := fun n w hw => by
    obtain ⟨x, hx, y, hy, e⟩ := hRd _ ⟨w, hFK hw, rfl⟩
    exact contract a V Y hV2 m hYa n w.1 x y hx hy e
  set K' := ((fun x => a ^ m * x * (a ^ m)⁻¹) '' V) * Y
  have hOc : IsCompact (K' * O) := hK'c.mul hO
  obtain ⟨c, hc2⟩ := exists_const_finset_card_le_mul_pow Γ U P V a T1 hUc hVc hV disc hnorm hd hU _ (hOc.mul hOc.inv)
  obtain ⟨C1, hC1⟩ := hb _ hOc
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hcnt⟩ := bound Γ P a q (Real.log q) hq.le (Real.log_pos hq) b disc binv uniq _ hOc C1 hC1 c fun n => by
    obtain ⟨s, hs, h⟩ := hc2 n
    refine ⟨s, ?_, h⟩
    calc (s.card : ℝ) ≤ ((c * T1.card ^ n : ℕ) : ℝ) := by exact_mod_cast hs
      _ ≤ c * q ^ n := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT n) (by positivity)
  exact ae_summable μ Γ D hD φ hc hinv hL U ν F hF hNF a q K' O hK'c hK' hO C hC hq0 hcnt
end TranslateSummability
end LocallySymmetricDeRham
end
end
