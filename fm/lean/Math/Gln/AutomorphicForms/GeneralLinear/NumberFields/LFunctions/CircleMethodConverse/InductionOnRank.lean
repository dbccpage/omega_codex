import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E]

theorem s_circle (hc : St_chain E) (hm : St_major E) (hl : St_last E) (hr : St_rows E) (ho : St_one E) (hd : St_deep E) : St_circle E := by
  intro a v ha hv n hn θ hθ h0 hlt ht
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D, hD⟩ := ho n
  have hN : ∀ i ≤ n, Negligible v (D.rows a (n - i)) := by
    intro i
    induction i with
    | zero => exact fun _ => hl n D a θ v ha (by push_cast at hlt; linarith) (hm n D a ha θ hθ ht)
    | succ i ih =>
      intro hi
      refine hr n D a v ha _ (by omega) ?_
      rw [show n - (i + 1) + 1 = n - i by omega]
      exact ih (by omega)
  have hN := hN n le_rfl
  rw [Nat.sub_self] at hN
  set c := ∏ j ∈ Finset.range (n + 1), (pnorm v : ℂ) ^ j * a j v / (pnorm v : ℂ) ^ (n + 2) with hcdef
  have hq := Grand.Jacquet.pnorm_ne_zero v
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (h0 j (Finset.mem_range.1 hj))) (pow_ne_zero _ hq))
  have hW : Continuous (D.rows a 0) := (hc n D a ha).2.2.1 0
  set b := ‖D.rows a 0 1‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.2 (hD a ha))
  have hU : {g | |detPos g| < 1 / 2} ∩ (comp v ⁻¹' maximalCompact (n + 1) v ∩ {g | b < ‖D.rows a 0 g‖}) ∈ 𝓝 (1 : GA (n + 1) E) := by
    refine IsOpen.mem_nhds (.inter (isOpen_lt continuous_detPos.abs continuous_const)
      (.inter (Bounded.isOpen_maximalCompact.preimage continuous_comp) (isOpen_lt continuous_const hW.norm))) ⟨?_, ?_, ?_⟩
    · simp [Grand.Cusp.detPos_one]
    · simp
    · exact half_lt_self (norm_pos_iff.2 (hD a ha))
  obtain ⟨Ω, hΩ1, hΩU, hΩ⟩ := local_compact_nhds hU
  have hpos : 0 < (Measure.haar : Measure (GA (n + 1) E)).real Ω :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ hΩ1).ne' hΩ.measure_lt_top.ne
  set μ := (Measure.haar : Measure (GA (n + 1) E)).real Ω with hμ
  have h1 := hN Ω (fun g hg => mem_boundedDeterminantSet_iff.2 (hΩU hg).1.le) hΩ (‖c‖ / 2) (half_pos hc0)
  have h2 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k < b * μ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds (mul_pos hb hpos))
  obtain ⟨k, h1, h2⟩ := (h1.and h2).exists
  have h3 : ENNReal.ofReal (‖c‖ ^ k * b * μ) ≤ ∫⁻ g in Ω, ‖D.rows a 0 (deep v k * g)‖ₑ ∂.haar := by
    rw [ENNReal.ofReal_mul (by positivity), hμ, ofReal_measureReal hΩ.measure_lt_top.ne, ← setLIntegral_const]
    refine setLIntegral_mono' hΩ.measurableSet fun g hg => ?_
    rw [hd n D a v k g ha hv (hΩU hg).2.1, ← ofReal_norm, norm_mul, norm_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΩU hg).2.2.le (by positivity))
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h3.trans h1)
  rw [div_eq_mul_one_div, mul_pow, mul_assoc] at h4
  exact absurd (le_of_mul_le_mul_left h4 (pow_pos hc0 k)) h2.not_ge

theorem s_end (h11 : St_cont E) (h12 : St_line E) (h15 : St_cusp E) (h20 : St_levi E) (h21 : St_rest E) (h22 : St_tail E)
    (h30 : St_circle E) : St_end E := by
  intro a v ha hv n hn θ hθ h0 hlt H
  refine h30 a v ha hv n hn θ hθ h0 hlt ?_
  have : ∀ r, 1 ≤ r → r ≤ n → Tail a n θ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro h1 h2
      refine h22 a ha n hn θ hθ r h1 (h15 a ha n hn θ hθ r h1 (h12 a ha n hn θ hθ r h1 _ (h11 a ha n hn θ hθ r h1 _ (H r ⟨h1, h2⟩))))
        (h21 a ha n hn θ hθ r h1 fun i hi j hj e => h20 a ha n hn θ hθ i hi j hj (ih i (by omega) hi (by omega)) (ih j (by omega) hj (by omega)))
  exact this n hn le_rfl

theorem s_converse (hl : St_local E) (he : St_end E) : St_converse E := by
  rintro a n θ ha hn hθ hlt ⟨v, hv, h0⟩ H
  refine he a v ha hv n hn θ hθ h0 hlt fun r hr => H.mono ?_
  rintro k ⟨C, hC⟩
  refine ⟨C, fun α _ f hf h0 => ?_⟩
  obtain ⟨h, β, h1, h2, h3⟩ := hl r hr.1 α f hf h0
  choose g hg using h3
  exact ⟨β, g, hg, hC ⟨r, hr.1, f, h⟩ β hr.2 h1 h2⟩

end GeneralLinearForms.Arcs
