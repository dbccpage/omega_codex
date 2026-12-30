import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Pairs.Unfold
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergIntegrals (HasAllGauges)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ}

def tower (le : m ≤ n) (c : K) (Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n) (φ' : AdelicBoundedContinuous K m) (p : ℕ) (g : G K m) : ℂ := co c p (Φ (lastRow₄ g)) (up le g) * co (-c) p φ' g

theorem norm_co (c : K) (p : ℕ) (φ : AdelicBoundedContinuous K n) (g : G K n) : ‖co c p φ g‖ ≤ ‖φ‖ := by
  obtain ⟨L, h1, h2⟩ := (s_Rw_St_co1 K n c).clm p
  rw [← h2]
  exact ((L φ).norm_coe_le_norm g).trans ((L.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg _) h1))

theorem cont_co (c : K) (p : ℕ) (φ : AdelicBoundedContinuous K n) : Continuous (co c p φ) := by
  obtain ⟨L, -, h2⟩ := (s_Rw_St_co1 K n c).clm p
  rw [← h2]; exact (L φ).continuous

theorem half' (c : K) {φ' : AdelicBoundedContinuous K m} (h : IsInvariantRationalUnipotentFromRow m φ') : Half c fun p g => co c p φ' g := by
  simpa only [(reductionTheory_matrix_holds _ _).reductionTheoryField1.1] using s_Rw_St_half K m m le_rfl c (fun _ => φ') continuous_const fun _ => h

variable {le : m ≤ n} {Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n} {φ' : AdelicBoundedContinuous K m}
theorem tow (h : IsFamily Φ φ') (c : ℤˣ) : Tow (tower le (c.val : K) Φ φ') := by
  have a := fun c => s_Rw_St_half K m n le c Φ h.first.1 fun x => (h.first.2 x).1
  rcases Int.units_eq_one_or c with rfl | rfl
  · simp only [Units.val_one, Int.cast_one]
    exact s_Rw_St_towP K m _ _ (a 1) (half' (-1) h.second.1.1) fun p hp h0 g => s_Rw_St_co3 K m _ φ' h.second.1 p g h0 hp
  · have := s_Rw_St_towP K m _ _ (half' 1 h.second.1.1) (a (-1)) fun p hp h0 g => by
      have e : ∀ x : Fin p → Ad K, lastRow₄ (col p x * g) = lastRow₄ g := fun x => lastRow_unipotent_mul₄ (((reductionTheory_matrix_holds _ m).col p x x).1.1) g
      simp only [e, map_mul, ((reductionTheory_matrix_holds (Ad K) n).reductionTheoryField1.2 p m hp.le le).2 hp]
      exact s_Rw_St_co3 K n _ _ (h.first.2 _) p _ h0 (hp.trans_le le)
    convert this using 3 with p g
    simp [tower, mul_comm]

theorem partialMirabolic_top (γ : GL (Fin n) K) : IsUnipotentFromRow n γ := ((reductionTheory_matrix_holds K n).z0 γ).2.2.2.2.1
theorem up_rat (γ : GL (Fin m) K) : (up le (rat γ) : G K n) = rat (up le γ) := Proofs₂.PairIntegralUnequalRank.up_rat reductionTheory_matrix_holds le γ

theorem rel (hm : 0 < m) (h : IsFamily Φ φ') {c : K} (hc : c ≠ 0) : Rel m le_rfl (folded le c Φ φ') (tower le c Φ φ' (m - 1)) := by
  intro g hs
  have e : ∀ ξ : NonzeroVector K m, tower le c Φ φ' (m - 1) (rat (up le_rfl (rep ξ.1)) * g) = co c (m - 1) (Φ (ra ξ.1 ᵥ* g.val)) (rat (up le (rep ξ.1)) * up le g) * φ' g := fun ξ => by
    rw [tower, (s_Rw_St_co1 K m (-c)).top _ _ (by omega), h.second.1.1 _ _ (partialMirabolic_top _), (reductionTheory_matrix_holds K m).reductionTheoryField1.1, lastRow_mul₂, Proofs₂.FourierCoefficientInvariance₂.lastRow_rational reductionTheory_matrix_holds,
      (reduction_theory_aux_six K m m le_rfl hm).1 _ ξ.2, map_mul, up_rat]
  simp only [e] at hs ⊢
  unfold folded
  split_ifs with hmn
  · subst hmn
    have e' : ∀ ξ : NonzeroVector K m, co c (m - 1) (Φ (ra ξ.1 ᵥ* g.val)) (rat (up le (rep ξ.1)) * up le g) = Φ (ra ξ.1 ᵥ* g.val) (up le g) := fun ξ => by
      rw [(s_Rw_St_co1 K m c).top _ _ (by omega), (h.first.2 _).1 _ _ (partialMirabolic_top _)]
    simp only [e'] at hs ⊢
    rw [← tsum_mul_right]
    exact hs.of_norm.hasSum
  · have lt : m < n := lt_of_le_of_ne le hmn
    have e' : ∀ ξ : NonzeroVector K m, Φ (ra ξ.1 ᵥ* g.val) = Φ 0 := fun _ => (h.lt lt).1 _
    simp only [e'] at hs ⊢
    by_cases h0 : φ' g = 0
    · simp only [h0, mul_zero]; exact hasSum_zero
    · refine ((s_Rw_St_co4 K n c (Φ 0) hc (h.first.2 0)).1 m lt hm (up le g) ?_).mul_right _
      refine (hs.mul_right ‖φ' g‖⁻¹).congr fun ξ => ?_
      rw [norm_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), mul_one]

theorem folded_inv (h : IsFamily Φ φ') (c : K) : IsInvariantRationalUnipotentFromRow m (folded le c Φ φ') := by
  intro γ g hγ
  unfold folded
  rw [h.second.1.1 γ g hγ, map_mul, up_rat]
  congr 1
  split_ifs with hmn
  · rw [← (Proofs₂.ContinuationDualIntegral.eqv γ).tsum_eq fun ξ => Φ (ra ξ.1 ᵥ* g.val) (up le g)]
    refine tsum_congr fun ξ => ?_
    rw [(h.first.2 _).1 _ _ (partialMirabolic_top _), Units.val_mul, ← vecMul_vecMul, ← Proofs₂.ContinuationDualIntegral.ra_vecMul_eq_ra_vecMul_rat]
    rfl
  · exact (s_Rw_St_co2 K n c _ (h.first.2 0).1 m).1 _ _ ((((reductionTheory_matrix_holds K n).up m le γ).2.1 m le_rfl).2 hγ)

theorem folded_meas (hm : 0 < m) (h : IsFamily Φ φ') (c : K) : Measurable (folded le c Φ φ') := by
  have := Proofs₂.UnfoldingCount.nz_count (k := K) reductionTheory_matrix_holds reduction_theory_aux_six reduction_theory_quotient_measure (le_refl m) hm
  have cu : Continuous (up le : G K m → G K n) := (reduction_theory_aux_five K n m).2.1 le
  refine Measurable.mul ?_ φ'.continuous.measurable
  split_ifs
  · refine Measurable.tsum fun ξ => Continuous.measurable ?_
    exact (h.first.1.comp (continuous_const.matrix_vecMul Units.continuous_val)).eval cu
  · exact ((cont_co c m _).comp cu).measurable

theorem blockEmbedding_mem_boundedSet {C : ℝ} (hC : 1 ≤ C) {o : G K m} (ho : o ∈ BoundedEntriesSet₂ C) : up le o ∈ BoundedEntriesSet₂ C := by
  have hd : ∀ i j : Fin n, (if i = j then 1 else 0 : Ad K) ∈ box C := fun i j => by
    split_ifs
    · exact ⟨by rw [map_one, norm_one]; exact hC, fun v => by simp⟩
    · exact ⟨by simp; linarith, fun v => by simp⟩
  intro i j
  rw [Units.inv_eq_val_inv, ← map_inv, up_apply, up_apply]
  split_ifs with h1 h2
  · exact ho _ _
  · simpa [h2] using hd i j
  · simpa [h2] using hd i j

theorem auxGauge_nonneg (N : ℕ) (M : (Ad K)ˣ) (a : Ad K) : 0 ≤ gz N M a := Proofs₂.WhittakerSupportGauge.decayFunction_nonneg N M a

theorem gauge {c : K} (hc : c ≠ 0) {φ : AdelicBoundedContinuous K n} (h : IsInvariantRationalUnipotentFromRow n φ) (hs : IsSmoothVector₃ φ) (hl : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ) (C : ℝ) (N p : ℕ) : ∃ M B, 0 ≤ B ∧ ∀ y t o, Uni y → o ∈ BoundedEntriesSet₂ C →
    ‖co c p φ (y * dg t * o)‖ ≤ B * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, gz N M (rt t i).val := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨M₀, H⟩ := Proofs₂.TestFunctionGauge.norm_coefficient_le_prod_gauge s_RankinSelbergIntegrals_St_fmG n c D C hc hD
  obtain ⟨N', B, hB, H⟩ := H N
  obtain ⟨M, hM, hl⟩ := hl
  have := Proofs₂.TestFunctionGauge.smoothSeminorm_nonneg N' φ
  exact ⟨M₀ * M, _, by positivity, fun y t o hy ho => H φ M p y o t h hs hM.2.1 hl hy ho⟩

theorem common (M M' : (Ad K)ˣ) : ∃ M'', ∀ N a, gz N M a ≤ gz N M'' a ∧ gz N M' a ≤ gz N M'' a := by
  obtain ⟨j, hj, h⟩ := (adelic_analysis_basis_statement K).den (M * M'⁻¹).val
  have e := Proofs₂.TestFunctionGauge.natCastIdele_val (k := K) j hj
  refine ⟨Proofs₂.TestFunctionGauge.natCastIdele K j hj * M, fun N a => ⟨Proofs₂.LocalTestFunctionFourierTransform.decayFunction_le_mul_of_integral _ _ _ ?_ _, ?_⟩⟩
  · rw [e]; exact Proofs₂.TestFunctionGauge.integralAdele_natCast₂ (adelic_analysis_basis_statement K) j
  · have := Proofs₂.LocalTestFunctionFourierTransform.decayFunction_le_mul_of_integral N (Proofs₂.TestFunctionGauge.natCastIdele K j hj * (M * M'⁻¹)) M' (by rwa [Units.val_mul, e]) a
    rwa [mul_assoc, inv_mul_cancel_right] at this

theorem hasAllGauges_tower (hm : 0 < m) (h : IsFamily Φ φ') {c : K} (hc : c ≠ 0) : HasAllGauges (tower le c Φ φ') := by
  intro p hp N
  have hC : 1 ≤ cR K m := (reduction_theory_reduction_statement K m).1
  rcases le.lt_or_eq with lt | rfl
  · obtain ⟨h1, h2, h3⟩ := h.lt lt
    obtain ⟨M, B, hB, H⟩ := gauge hc (h.first.2 0).1 h2 h3 (cR K m) N p
    refine ⟨M, B * ‖φ'‖, fun y t o hy ho => ?_⟩
    have := H _ (fun i => if h : i.val < m then t ⟨i, h⟩ else 1) _ (uni_up le hy).1 (blockEmbedding_mem_boundedSet (le := le) hC ho)
    rw [← embed_diagonal_eq_diagonal_dite le, ← map_mul, ← map_mul] at this
    rw [tower, h1, norm_mul, mul_right_comm]
    refine mul_le_mul (this.trans (mul_le_mul_of_nonneg_left ?_ hB)) (norm_co _ _ _ _) (norm_nonneg _) (mul_nonneg hB (Finset.prod_nonneg fun _ _ => auxGauge_nonneg _ _ _))
    refine (Proofs₂.TestFunctionGauge.prod_pad le _ (fun i => p ≤ i ∧ i + 1 < n) (fun _ => auxGauge_nonneg _ _ _) fun _ => Proofs₂.TestFunctionGauge.gauge_gz_le_one _ _ _).trans_eq ?_
    refine Finset.prod_congr (Finset.filter_congr fun i _ => by omega) fun i _ => ?_
    have : i.val + 1 < n := by omega
    simp [rt, this]
  · obtain ⟨M, B, hB, H⟩ := gauge (neg_ne_zero.2 hc) h.second.1.1 h.second.2.1 h.second.2.2 (cR K m) N p
    obtain ⟨M', C, H'⟩ := h.eq rfl N
    obtain ⟨M'', hM⟩ := common M M'
    refine ⟨M'', |C| * cR K m ^ N * B, fun y t o hy ho => ?_⟩
    set l : Fin m := ⟨m - 1, by omega⟩ with hl
    have e1 : (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val < m) = insert l (Finset.univ.filter fun i : Fin m => p ≤ i.val ∧ i.val + 1 < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hl, Fin.ext_iff]; omega
    have e2 : rt t l = t l := by
      unfold rt; rw [dite_eq_right (by simp [hl]; omega), inv_one, mul_one]
    have e3 : ∑ j, o.val l j * o.inv j l = 1 := by rw [← Matrix.mul_apply, o.val_inv, one_apply_eq]
    have b1 := Proofs₂.ContinuationDualIntegral.prod_gauge_row_le_pow_mul_gauge (adelic_analysis_basis_statement K) N M' _ hC (t l).val _ _ (fun j => (ho j l).2) e3
    have b2 : ‖Φ (lastRow₄ (y * dg t * o))‖ ≤ |C| * cR K m ^ N * gz N M'' (t l).val := by
      refine (H' _).trans ?_
      rw [Proofs₂.TestFunctionGauge.lastRow_unipotent_mul_dg_mul hm y o t hy, mul_assoc]
      exact mul_le_mul (le_abs_self C) (b1.trans (mul_le_mul_of_nonneg_left (hM _ _).2 (by positivity))) (Finset.prod_nonneg fun _ _ => auxGauge_nonneg _ _ _) (abs_nonneg C)
    rw [tower, norm_mul, e1, Finset.prod_insert (by simp [hl]; omega), e2, mul_mul_mul_comm]
    refine mul_le_mul ((norm_co _ _ _ _).trans b2) ((H y t o hy ho).trans (mul_le_mul_of_nonneg_left ?_ hB)) (norm_nonneg _) ((norm_nonneg _).trans b2)
    exact Finset.prod_le_prod₀ (fun _ _ => auxGauge_nonneg _ _ _) fun _ _ => (hM _ _).1

end GeneralLinearForms.Pairs.Unfold
