import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TateAlgebraDivision.MonomialDivision
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {h k : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_tateAlgebra_division {f : MvPowerSeries (Fin h) ℂ_[p]} {B : ℝ} (hf : HasTateGaussNormLe p k f B) :
    ∃ (c : (Fin h → ZMod (p ^ k)) → ℂ_[p]) (g : Fin h → MvPowerSeries (Fin h) ℂ_[p]),
      (∀ a, ‖c a‖ ≤ (p : ℝ) ^ h * B) ∧ (∀ i, HasTateGaussNormLe p k (g i) ((p : ℝ) ^ h * B)) ∧
      f = ∑ a, c a • oneAddXMonomial p a + ∑ i, torsionSeries p k i * g i := by
  classical
  have hρ := rho_radius_pos p k
  have hB := nonneg_of_gaussNormLe p hf
  choose γ g hγ hg he using exists_monomial_division p (h := h) k
  set b : (Fin h →₀ ℕ) → ℝ := fun M => (p : ℝ) ^ h * (‖MvPowerSeries.coeff M f‖ * ∏ m, torsionPointRadius p k ^ M m) with hbd
  have hb : Tendsto b cofinite (𝓝 0) := by simpa using (wt_tendsto p hf.1).const_mul ((p : ℝ) ^ h)
  have hbB : ∀ M, b M ≤ (p : ℝ) ^ h * B := fun M => mul_le_mul_of_nonneg_left (norm_coeff_mul_radius_pow_le_of_nm p hf M) (by positivity)
  have h1 : ∀ a M, ‖MvPowerSeries.coeff M f * γ M a‖ ≤ b M := fun a M => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hγ M a) (norm_nonneg _)).trans_eq (by simp only [hbd]; ring)
  have h2 : ∀ i M, HasTateGaussNormLe p k (MvPowerSeries.coeff M f • g M i) (b M) := fun i M => by
    rw [MvPowerSeries.smul_eq_C_mul]
    exact gaussNormLe_mono p (gaussNormLe_mul p (gaussNormLe_C p _) (hg M i)) (le_of_eq (by simp only [hbd]; ring))
  have s1 : ∀ a, Summable fun M => MvPowerSeries.coeff M f * γ M a := fun a =>
    summable_of_norm_mul_le_of_tendsto_cofinite p one_pos (fun M => by rw [mul_one]; exact h1 a M) hb
  have s2 : ∀ i L, Summable fun M => MvPowerSeries.coeff L (MvPowerSeries.coeff M f • g M i) := fun i L =>
    summable_of_norm_mul_le_of_tendsto_cofinite p (by positivity) (fun M => norm_coeff_mul_radius_pow_le_of_nm p (h2 i M) L) hb
  refine ⟨fun a => ∑' M, MvPowerSeries.coeff M f * γ M a, fun i => coeffwiseTsum₃ p fun M => MvPowerSeries.coeff M f • g M i,
    fun a => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun M => (h1 a M).trans (hbB M),
    fun i => nm_seriesSum p (by positivity) (h2 i) hb hbB, ?_⟩
  ext L
  have A : HasSum (fun M => MvPowerSeries.coeff M f * MvPowerSeries.coeff L (MvPowerSeries.monomial M (1 : ℂ_[p])))
      (MvPowerSeries.coeff L f) := by
    have := hasSum_single (f := fun M => MvPowerSeries.coeff M f *
      MvPowerSeries.coeff L (MvPowerSeries.monomial M (1 : ℂ_[p]))) L fun M hM => by
        rw [MvPowerSeries.coeff_monomial_ne (Ne.symm hM), mul_zero]
    simpa using this
  refine A.unique ?_
  have A1 := hasSum_sum (s := Finset.univ) fun (a : Fin h → ZMod (p ^ k)) _ =>
    (s1 a).hasSum.mul_right (MvPowerSeries.coeff L (oneAddXMonomial p a))
  have A2 := hasSum_sum (s := Finset.univ) fun (i : Fin h) _ => hasSum_coeff_mul_seriesSum p (s2 i) (torsionSeries p k i) L
  convert A1.add A2 using 1
  · (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)
    skip
    simp only [map_add, map_sum, mul_add, Finset.mul_sum, mul_smul_comm, MvPowerSeries.coeff_smul, mul_assoc]
  · simp only [map_add, map_sum, MvPowerSeries.coeff_smul]

theorem eq_zero_of_groupRingEvalAtRoots_eq_zero (c : (Fin h → ZMod (p ^ k)) → ℂ_[p])
    (hc : ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → groupRingEvalAtRoots p c (fun m => 1 + z m) = 0) (b : Fin h → ZMod (p ^ k)) :
    c b = 0 := by
  classical
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  have hr : ∀ e : ℕ, (ω ^ e) ^ (p ^ k) = 1 := fun e => by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  set N : ℂ_[p] := ((p ^ k : ℕ) : ℂ_[p])
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 (pow_pos (Fact.out : p.Prime).pos k).ne'
  have h0 : ∑ t : Fin h → ZMod (p ^ k), (∏ m, ((ω ^ (b m).val) ^ (t m).val)⁻¹) *
      ∑ a, c a * ∏ m, (ω ^ (a m).val) ^ (t m).val = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have := hc (fun m => ω ^ (t m).val - 1) fun m => by rw [add_sub_cancel]; exact hr _
    simp only [groupRingEvalAtRoots, add_sub_cancel, ← pow_mul] at this
    simp only [← pow_mul, mul_comm _ (t _).val, this, mul_zero]
  have h1 : ∀ a : Fin h → ZMod (p ^ k), ∑ t : Fin h → ZMod (p ^ k), (∏ m, ((ω ^ (b m).val) ^ (t m).val)⁻¹) *
      (c a * ∏ m, (ω ^ (a m).val) ^ (t m).val) = c a * ∏ m, if b m = a m then N else 0 := by
    intro a
    simp only [mul_left_comm _ (c a), ← Finset.mul_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun m (t : ZMod (p ^ k)) => ((ω ^ (b m).val) ^ t.val)⁻¹ * (ω ^ (a m).val) ^ t.val)]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [sum_zmod_root_of_unity_orthogonality p k (hr _) (hr _)]
    refine if_congr ⟨fun e => ZMod.val_injective _ (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e),
      fun e => by rw [e]⟩ rfl rfl
  simp only [Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  simp only [h1] at h0
  rw [Finset.sum_eq_single b (fun a _ ha => by
    obtain ⟨m, hm⟩ := Function.ne_iff.1 ha
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (if_neg (Ne.symm hm)), mul_zero]) (by simp)] at h0
  simpa [hN] using h0

end
end AbsoluteGrothendieck.InnerNilpotentPart.TateAlgebraDivision
