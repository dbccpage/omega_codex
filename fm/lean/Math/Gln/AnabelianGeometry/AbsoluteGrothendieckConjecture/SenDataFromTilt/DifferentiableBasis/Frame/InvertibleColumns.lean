import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.IntegralMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_det_le_of_entries_le {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ_[p]) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h : ∀ i j, ‖M i j‖ ≤ r) : ‖M.det‖ ≤ r := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  have hprod : ∏ i, ‖M (σ i) i‖ ≤ r ^ d := by
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin d, r :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
      _ = r ^ d := by simp
  have hrd : r ^ d ≤ r := by
    calc r ^ d ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 hd
      _ = r := pow_one r
  calc ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ * ∏ i, ‖M (σ i) i‖ ≤ 1 * r :=
        mul_le_mul (IsUltrametricDist.norm_intCast_le_one _ _) (hprod.trans hrd)
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = r := one_mul r

theorem exists_rpow_neg_one_div_sixteen_lt_norm {d : ℕ} (hd : 0 < d) (Q : Finset (baseGaloisGroup p)) (b : Fin d → ℂ_[p]) {ep : ℝ}
    (hep1 : ep < 1 / 8)
    (hdet : (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖) :
    ∃ i0, (p : ℝ) ^ (-(1 / 16 : ℝ)) < ‖b i0‖ := by
  by_contra hcon
  push_neg at hcon
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set r : ℝ := (p : ℝ) ^ (-(1 / 16 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num)
  have hrr : r * r = (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [hr, ← Real.rpow_add hp0]; norm_num
  have hentry : ∀ i j, ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)) i j‖ ≤ r * r := by
    intro i j
    rw [Matrix.of_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun q _ => ?_)
    rw [norm_baseGaloisGroup_smul, norm_mul]
    exact mul_le_mul (hcon i) (hcon j) (norm_nonneg _) hr0
  have hrr1 : r * r ≤ 1 := by nlinarith
  have h1 := norm_det_le_of_entries_le hd _ (by positivity) hrr1 hentry
  have h2 : (p : ℝ) ^ (-ep) ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [← hrr]; exact hdet.trans h1
  have h3 : (p : ℝ) ^ (-(1 / 8 : ℝ)) < (p : ℝ) ^ (-ep) :=
    Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  linarith

theorem frame_eq_mul_add_tsum_sum {I : Type} {d : ℕ} (b : Fin d → ℂ_[p]) (F0 : I → I → ℂ_[p])
    (X : (Fin d × I) → (Fin d × I) → ℂ_[p]) (hF01 : ∀ i k, ‖F0 i k‖ ≤ 1) (hX : isNullColMatrix X)
    (hb : ∀ i, ‖b i‖ ≤ 1) (j : Fin d × I) (i : I) :
    decompletionFrameVec p b F0 X j i =
      b j.1 * F0 i j.2 + ∑' k', ∑ i', X (i', k') j * (b i' * F0 i k') := by
  classical
  unfold decompletionFrameVec
  set g : Fin d × I → ℂ_[p] := fun j' => X j' j * (b j'.1 * F0 i j'.2) with hg
  have hg0 : Tendsto g cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc := hX.2 j
    rw [tendsto_zero_iff_norm_tendsto_zero] at hc
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j' => ?_) hc
    rw [hg, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_mul]; exact mul_le_one₀ (hb _) (norm_nonneg _) (hF01 _ _)
  have hgs : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hg0
  have hone : Summable (fun j' : Fin d × I => infiniteIdentityMatrix j' j * (b j'.1 * F0 i j'.2)) :=
    summable_of_ne_finset_zero (s := {j}) (fun j' hj' => by
      simp only [Finset.mem_singleton] at hj'
      simp [infiniteIdentityMatrix, hj'])
  have hsplit : (∑' j' : Fin d × I, (infiniteIdentityMatrix j' j + X j' j) * (b j'.1 * F0 i j'.2)) =
      (∑' j' : Fin d × I, infiniteIdentityMatrix j' j * (b j'.1 * F0 i j'.2)) + ∑' j', g j' := by
    rw [← hone.tsum_add hgs]
    exact tsum_congr (fun j' => by rw [hg]; ring)
  rw [hsplit]
  congr 1
  · rw [tsum_eq_single j (fun j' hj' => by simp [infiniteIdentityMatrix, hj'])]
    simp [infiniteIdentityMatrix]
  ·
    let e : I × Fin d ≃ Fin d × I := Equiv.prodComm I (Fin d)
    have hs2 : Summable (fun q : I × Fin d => g (e q)) := (e.summable_iff).mpr hgs
    rw [← e.tsum_eq g]
    exact (hs2.hasSum.prod_fiberwise (fun k' => hasSum_fintype (fun i' => g (e (k', i'))))).tsum_eq.symm

theorem isMat_smul {I : Type} {A : I → I → ℂ_[p]} (hA : isNullColMatrix A) (c : ℂ_[p]) :
    isNullColMatrix (fun i k => c * A i k) := by
  obtain ⟨C, hC⟩ := hA.1
  refine ⟨⟨‖c‖ * C, fun i k => ?_⟩, fun k => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC i k) (norm_nonneg _)
  · have := (hA.2 k).const_mul c
    rwa [mul_zero] at this

theorem tsumMatrixMul_const_mul_const_mul {I : Type} (P R : I → I → ℂ_[p]) (c c' : ℂ_[p]) :
    tsumMatrixMul (fun i k => c * P i k) (fun i k => c' * R i k) =
      fun i k => (c * c') * tsumMatrixMul P R i k := by
  funext i k
  unfold tsumMatrixMul
  rw [← tsum_mul_left]
  exact tsum_congr (fun k' => by ring)

theorem frameColumnsInvertible_holds : frameColumnsInvertible p := by
  classical
  intro I _ d Q b ep F0 F0' X hd hF0 hF0' hFF' hF'F hF01 hF0'1 hX hXn hb hep0 hep1 hdet
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨i0, hi0⟩ := exists_rpow_neg_one_div_sixteen_lt_norm hd Q b hep1 hdet
  set c := b i0 with hc
  have hc0 : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hi0
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  set Ξ : I → I → ℂ_[p] := fun k' k => ∑ i', X (i', k') (i0, k) * b i' with hΞ
  have hXe : ∀ j j', ‖X j j'‖ ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) :=
    fun j j' => (norm_entry_le_matrixSupNorm hX j j').trans hXn
  have hΞe : ∀ k' k, ‖Ξ k' k‖ ≤ (p : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro k' k
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i' _ => ?_)
    rw [norm_mul]
    calc ‖X (i', k') (i0, k)‖ * ‖b i'‖ ≤ ‖X (i', k') (i0, k)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hb i') (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hXe _ _
  have hΞmat : isNullColMatrix Ξ := by
    refine ⟨⟨_, hΞe⟩, fun k => ?_⟩
    have hcol := hX.2 (i0, k)
    have : ∀ i' : Fin d, Tendsto (fun k' : I => X (i', k') (i0, k) * b i') cofinite (𝓝 0) := by
      intro i'
      have hinj : Function.Injective (fun k' : I => (i', k')) := fun a a' h => (Prod.ext_iff.mp h).2
      have h1 := hcol.comp hinj.tendsto_cofinite
      have := h1.mul_const (b i')
      rwa [zero_mul] at this
    have := tendsto_finset_sum (Finset.univ : Finset (Fin d)) (fun i' _ => this i')
    simpa [hΞ] using this
  set Ξ' : I → I → ℂ_[p] := fun k' k => c⁻¹ * Ξ k' k with hΞ'
  have hΞ'mat : isNullColMatrix Ξ' := isMat_smul hΞmat c⁻¹
  set A : I → I → ℂ_[p] := infiniteIdentityMatrix + Ξ' with hA
  have hBinomialToDualMatrix : isNullColMatrix A := isMat_add isMat_one hΞ'mat
  have hAsub : A - infiniteIdentityMatrix = Ξ' := by rw [hA]; abel
  have hsmall : ‖c‖⁻¹ * (p : ℝ) ^ (-(1 / 8 : ℝ)) < 1 := by
    have h1 : ‖c‖⁻¹ < ((p : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹ := inv_strictAnti₀ (by positivity) hi0
    have h2 : ((p : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹ * (p : ℝ) ^ (-(1 / 8 : ℝ)) = (p : ℝ) ^ (-(1 / 16 : ℝ)) := by
      rw [← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]; norm_num
    have h3 : (p : ℝ) ^ (-(1 / 16 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    calc ‖c‖⁻¹ * (p : ℝ) ^ (-(1 / 8 : ℝ)) < ((p : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹ * (p : ℝ) ^ (-(1 / 8 : ℝ)) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = _ := h2
      _ < 1 := h3
  have hAn : matrixSupNorm (A - infiniteIdentityMatrix) < 1 := by
    rw [hAsub]
    refine lt_of_le_of_lt (matrixSupNorm_le_of_forall_le (by positivity) (fun k' k => ?_)) hsmall
    rw [hΞ', norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (hΞe k' k) (by positivity)
  obtain ⟨A', hA'mat, hAA', hA'A, -, hA'1⟩ := exists_integral_inv_of_matrixSupNorm_sub_one_lt (p := p) hBinomialToDualMatrix hAn
  have hFeq : (fun i k => decompletionFrameVec p b F0 X (i0, k) i) =
      fun i k => c * tsumMatrixMul F0 A i k := by
    funext i k
    rw [frame_eq_mul_add_tsum_sum b F0 X hF01 hX hb (i0, k) i]
    have hsumΞ : Summable (fun k' => F0 i k' * Ξ' k' k) := by
      obtain ⟨C, -, hC⟩ := isNullColMatrix_exists_bound hF0
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hc := hΞ'mat.2 k
      rw [tendsto_zero_iff_norm_tendsto_zero] at hc
      have := hc.const_mul C
      rw [mul_zero] at this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k' => ?_) this
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC i k') (norm_nonneg _)
    have hsum1 : Summable (fun k' => F0 i k' * infiniteIdentityMatrix k' k) :=
      summable_of_ne_finset_zero (s := {k}) (fun k' hk' => by
        simp only [Finset.mem_singleton] at hk'; simp [infiniteIdentityMatrix, hk'])
    have hA_apply : tsumMatrixMul F0 A i k = F0 i k + ∑' k', F0 i k' * Ξ' k' k := by
      unfold tsumMatrixMul
      rw [hA]
      simp only [Pi.add_apply, mul_add]
      rw [hsum1.tsum_add hsumΞ, tsum_eq_single k (fun k' hk' => by simp [infiniteIdentityMatrix, hk'])]
      simp [infiniteIdentityMatrix]
    rw [hA_apply, mul_add, ← tsum_mul_left]
    congr 1
    refine tsum_congr (fun k' => ?_)
    show ∑ i', X (i', k') (i0, k) * (b i' * F0 i k') =
      c * (F0 i k' * (c⁻¹ * ∑ i', X (i', k') (i0, k) * b i'))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    field_simp
  set F' : I → I → ℂ_[p] := fun i k => c⁻¹ * tsumMatrixMul A' F0' i k with hF'def
  have hF0A : isNullColMatrix (tsumMatrixMul F0 A) := isMat_mul hF0 hBinomialToDualMatrix
  have hA'F0' : isNullColMatrix (tsumMatrixMul A' F0') := isMat_mul hA'mat hF0'
  have hprod1 : tsumMatrixMul (tsumMatrixMul F0 A) (tsumMatrixMul A' F0') = infiniteIdentityMatrix := by
    rw [tsumMatrixMul_assoc hF0 hBinomialToDualMatrix hA'F0', ← tsumMatrixMul_assoc hBinomialToDualMatrix hA'mat hF0', hAA',
      infiniteIdentityMatrix_tsumMatrixMul, hFF']
  have hprod2 : tsumMatrixMul (tsumMatrixMul A' F0') (tsumMatrixMul F0 A) = infiniteIdentityMatrix := by
    rw [tsumMatrixMul_assoc hA'mat hF0' hF0A, ← tsumMatrixMul_assoc hF0' hF0 hBinomialToDualMatrix, hF'F,
      infiniteIdentityMatrix_tsumMatrixMul, hA'A]
  refine ⟨i0, F', ?_, isMat_smul hA'F0' c⁻¹, ?_, ?_, ?_⟩
  · rw [hFeq]; exact isMat_smul hF0A c
  · rw [hFeq, hF'def, tsumMatrixMul_const_mul_const_mul, mul_inv_cancel₀ hcne]
    funext i k; rw [one_mul, hprod1]
  · rw [hFeq, hF'def, tsumMatrixMul_const_mul_const_mul, inv_mul_cancel₀ hcne]
    funext i k; rw [one_mul, hprod2]
  · refine matrixSupNorm_le_of_forall_le hp0.le (fun i k => ?_)
    rw [hF'def]
    simp only
    rw [norm_mul, norm_inv]
    have he : ‖tsumMatrixMul A' F0' i k‖ ≤ 1 := by
      have := norm_tsumMatrixMul_apply_le zero_le_one zero_le_one hA'1 hF0'1 i k
      rwa [one_mul] at this
    have hcinv : ‖c‖⁻¹ ≤ p := by
      have h1 : ‖c‖⁻¹ < ((p : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹ := inv_strictAnti₀ (by positivity) hi0
      have h2 : ((p : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹ ≤ p := by
        rw [← Real.rpow_neg hp0.le, neg_neg]
        calc (p : ℝ) ^ (1 / 16 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
          _ = p := Real.rpow_one _
      linarith
    calc ‖c‖⁻¹ * ‖tsumMatrixMul A' F0' i k‖ ≤ (p : ℝ) * 1 :=
          mul_le_mul hcinv he (norm_nonneg _) hp0.le
      _ = p := mul_one _

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
