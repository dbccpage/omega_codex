import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.TensorVanishing
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

theorem four_smul_quartic_commutator (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3) {l x : W0 R 3 → K}
    (hl : l ∈ lengthFiltration K R 1) (hx : x ∈ lengthFiltration K R 1) (h0 : aeval T (twiceWeightProjectorPoly K 0) x ∈ lengthFiltration K R 3) :
    (4 : K) • aeval T (quarticWeightPoly K) (seriesCommutator l x) =
      (-6 : K) • seriesCommutator (aeval T (twiceWeightProjectorPoly K 0) l) (aeval T (twiceWeightProjectorPoly K 1) x) := by
  have z1 : truncMul (aeval T (twiceWeightProjectorPoly K 1) l) (aeval T (twiceWeightProjectorPoly K 0) x) = 0 :=
    eq_zero_of_mem_lengthFiltration_four (lengthFiltration_mul (a := 1) (b := 3) (twiceWeightProjectorPoly_J hT 1 hl) h0)
  have z2 : truncMul (aeval T (twiceWeightProjectorPoly K 0) x) (aeval T (twiceWeightProjectorPoly K 1) l) = 0 :=
    eq_zero_of_mem_lengthFiltration_four (lengthFiltration_mul (a := 3) (b := 1) h0 (twiceWeightProjectorPoly_J hT 1 hl))
  rw [seriesCommutator, map_sub, smul_sub, quarticWeightPoly_mul hT hC hl hx, quarticWeightPoly_mul hT hC hx hl, z1, z2, seriesCommutator]
  module

theorem seriesCommutator_w3 {a b : W0 R 3 → K} (ha : a ∈ lengthFiltration K R 2) (hb : b ∈ lengthFiltration K R 1) (i j k : Fin R) :
    seriesCommutator a b (wordThreeLetters i j k) =
      a (wordTwoLetters i j) * b (wordOneLetter k) - b (wordOneLetter i) * a (wordTwoLetters j k) := by
  have a0 := (mem_J2.1 ha).1
  have a1 := (mem_J2.1 ha).2
  have b0 := mem_J1.1 hb
  rw [seriesCommutator, Pi.sub_apply, truncMul_apply_three_letters, truncMul_apply_three_letters, a0, b0]
  change _ + a (wordOneLetter i) * _ + a (wordTwoLetters i j) * b (wordOneLetter k) + _ -
    (_ + b (wordOneLetter i) * a (wordTwoLetters j k) + _ * a (wordOneLetter k) + _) = _
  rw [a1, a1]; ring

theorem rho1_w1 (hT : IsAugmentedDerivation T) {x : W0 R 3 → K} (h : x - T x ∈ lengthFiltration K R 2) (k : Fin R) :
    aeval T (twiceWeightProjectorPoly K 1) x (wordOneLetter k) = 2 * x (wordOneLetter k) := by
  have h1 : T x - (1 : K) • x ∈ lengthFiltration K R 2 := by
    rw [one_smul, ← neg_sub x (T x)]; exact Submodule.neg_mem _ h
  have h2 := aeval_sub_eval_smul_mem_of_invariant _ (fun _ h => seriesMatrixToLin_J hT 2 h) h1 (twiceWeightProjectorPoly K 1)
  have v : (twiceWeightProjectorPoly K 1).eval 1 = 2 := by simp [twiceWeightProjectorPoly]; norm_num
  rw [v] at h2
  have := (mem_J2.1 h2).2 k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
  exact this

section glob
variable {m : ℕ} (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T)
  (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3) {ξ l : Fin (m + 1) → W0 R 3 → K}
  (hl : ∀ c, l c ∈ lengthFiltration K R 1) (hx : ∀ c, ξ c ∈ lengthFiltration K R 1)
  (heq : ∀ c, T (ξ c) + truncMul (l c) (ξ c) - truncMul (ξ c) (l c) = ξ c) (hlast : l (Fin.last m) = 0)
  (hind : LinearIndependent K (fun (c : Fin m) (i : Fin R) => ξ c.castSucc (wordOneLetter i)))
  (hsum : ∀ i, ∑ c, ξ c (wordOneLetter i) = 0)
include hT hPP hC hl hx heq hlast hind

theorem sub_deriv_mem_lengthFiltration_two (c : Fin (m + 1)) : l c - T (l c) ∈ lengthFiltration K R 2 := by
  refine Fin.lastCases ?_ (fun c => ?_) c
  · rw [hlast]; simp
  · obtain ⟨j0, hj⟩ := Function.ne_iff.1 (hind.ne_zero c)
    exact sub_deriv_mem_length_two_of_ne_zero hT hPP hC (hl _) (hx _) (heq _) hj

include hsum

theorem sum_commutator_weightProjector_eq_zero : ∑ c, seriesCommutator (aeval T (twiceWeightProjectorPoly K 0) (l c)) (aeval T (twiceWeightProjectorPoly K 1) (ξ c)) = 0 := by
  have h2 : ∑ c, ξ c ∈ lengthFiltration K R 2 := by
    rw [mem_J2]
    refine ⟨?_, fun i => ?_⟩
    · rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun c _ => mem_J1.1 (hx c)
    · rw [Finset.sum_apply]; exact hsum i
  have h3 := aeval_quarticWeightPoly_eq_zero_of_mem_two hT hC h2
  rw [show (X - 1 : K[X]) = X - C 1 by rw [map_one], aeval_mul_apply_series, aeval_X_sub_C_apply, one_smul, map_sum,
    ← Finset.sum_sub_distrib, map_sum] at h3
  have h4 : ∀ c, aeval T (quarticWeightPoly K) (T (ξ c) - ξ c) = (6 / 4 : K) •
      seriesCommutator (aeval T (twiceWeightProjectorPoly K 0) (l c)) (aeval T (twiceWeightProjectorPoly K 1) (ξ c)) := by
    intro c
    have e := four_smul_quartic_commutator hT hC (hl c) (hx c) (aeval_weightProjectorPoly_zero_mem_lengthFiltration hT hPP hC (hl c) (hx c) (heq c))
    rw [← neg_sub (ξ c) (T (ξ c)), sub_deriv_eq_seriesCommutator hT hPP hC (hl c) (hx c) (heq c), map_neg]
    have e2 : aeval T (quarticWeightPoly K) (seriesCommutator (l c) (ξ c)) = (1 / 4 : K) • ((4 : K) •
        aeval T (quarticWeightPoly K) (seriesCommutator (l c) (ξ c))) := by
      rw [smul_smul]; norm_num
    rw [e2, e, smul_smul, ← neg_smul]; norm_num
  simp only [h4, ← Finset.smul_sum] at h3
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

theorem weightProjector_zero_mem_lengthFiltration_three (c : Fin (m + 1)) : aeval T (twiceWeightProjectorPoly K 0) (l c) ∈ lengthFiltration K R 3 := by
  have ha : ∀ c, aeval T (twiceWeightProjectorPoly K 0) (l c) ∈ lengthFiltration K R 2 := fun c =>
    weightProjector_zero_mem_lengthFiltration_two hT (sub_deriv_mem_lengthFiltration_two hT hPP hC hl hx heq hlast hind c)
  have hxx : ∀ c, ξ c - T (ξ c) ∈ lengthFiltration K R 2 := fun c => sub_derivation_mem_lengthFiltration_two hT hPP hC (hl c) (hx c) (heq c)
  have key := matrices_eq_zero_of_tensor_commutator_sum (derivationLinearPart T) hPP
    (fun c => Matrix.of fun i j => aeval T (twiceWeightProjectorPoly K 0) (l c) (wordTwoLetters i j))
    (fun c i => ξ c (wordOneLetter i)) ?_ ?_ ?_ hind ?_
  · rw [mem_J3]
    refine ⟨(mem_J2.1 (ha c)).1, (mem_J2.1 (ha c)).2, fun i j => ?_⟩
    exact congrFun (congrFun (key c) i) j
  · intro c
    have h1 := twiceWeightProjectorPoly_wt hC 0 (l c)
    ext i j
    have h2 := (mem_J3.1 h1).2.2 i j
    simp only [Fin.val_zero, Nat.cast_zero, zero_smul, sub_zero] at h2
    rw [seriesMatrixToLin_w2 hT (ha c)] at h2
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply, ← h2]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp [Matrix.transpose_apply, mul_comm]
  · intro c
    funext i
    have := (mem_J2.1 (hxx c)).2 i
    rw [Pi.sub_apply, sub_eq_zero, seriesMatrixToLin_w1 hT (hx c)] at this
    exact this.symm
  · ext i j
    simp [hlast]
  · intro i j k
    have h5 := congrFun (sum_commutator_weightProjector_eq_zero hT hPP hC hl hx heq hlast hind hsum) (wordThreeLetters i j k)
    rw [Finset.sum_apply] at h5
    simp only [seriesCommutator_w3 (ha _) (twiceWeightProjectorPoly_J hT 1 (hx _)), rho1_w1 hT (hxx _)] at h5
    have e : ∑ c, ((Matrix.of fun i j => aeval T (twiceWeightProjectorPoly K 0) (l c) (wordTwoLetters i j)) i j *
        ξ c (wordOneLetter k) - ξ c (wordOneLetter i) *
        (Matrix.of fun i j => aeval T (twiceWeightProjectorPoly K 0) (l c) (wordTwoLetters i j)) j k) = (1 / 2 : K) *
        ∑ c, (aeval T (twiceWeightProjectorPoly K 0) (l c) (wordTwoLetters i j) * (2 * ξ c (wordOneLetter k)) -
          2 * ξ c (wordOneLetter i) * aeval T (twiceWeightProjectorPoly K 0) (l c) (wordTwoLetters j k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by simp only [Matrix.of_apply]; ring
    rw [e, h5]; simp

end glob

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
