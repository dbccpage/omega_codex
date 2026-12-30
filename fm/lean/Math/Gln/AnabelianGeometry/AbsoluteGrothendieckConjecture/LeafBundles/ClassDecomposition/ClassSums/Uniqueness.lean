import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.PolynomialDensity

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Polynomial AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {V : Type*} [AddCommGroup V] [Module K V]

def isUltrametricNormFun (ν : V → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧ (∀ x y, ν (x + y) ≤ max (ν x) (ν y)) ∧
    (∀ (a : K) x, ν (a • x) ≤ ‖a‖ * ν x) ∧ (∀ x, ν x = 0 → x = 0)

def vectorGrowthLe (ν : V → ℝ) (T : Module.End K V) (c : K) (μ : ℝ) (w : V) : Prop :=
  ∀ s : ℝ, μ < s → ∃ M : ℝ, ∀ k : ℕ,
    ν (((T - algebraMap K (Module.End K V) c) ^ k) w) ≤ M * s ^ k

variable {ν : V → ℝ}

theorem isUltrametricNormFun_map_zero (hν : isUltrametricNormFun (K := K) ν) : ν 0 = 0 := by
  have h := hν.2.2.1 (0 : K) (0 : V)
  rw [zero_smul, norm_zero, zero_mul] at h
  exact le_antisymm h (hν.1 0)

theorem isUltrametricNormFun_map_neg (hν : isUltrametricNormFun (K := K) ν) (x : V) : ν (-x) ≤ ν x := by
  have h := hν.2.2.1 (-1 : K) x
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at h

theorem isUltrametricNormFun_sum_le (hν : isUltrametricNormFun (K := K) ν) {ι : Type*} (t : Finset ι) (f : ι → V)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ t, ν (f i) ≤ B) : ν (∑ i ∈ t, f i) ≤ B := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, isUltrametricNormFun_map_zero hν]; exact hB
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hν.2.1 _ _).trans (max_le (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isUltrametricNormFun_aeval_le (hν : isUltrametricNormFun (K := K) ν) (T : Module.End K V) (c : K) {s M : ℝ}
    (hs : 0 ≤ s) (w : V)
    (hw : ∀ k : ℕ, ν (((T - algebraMap K (Module.End K V) c) ^ k) w) ≤ M * s ^ k) (P : K[X]) :
    ν (aeval T P w) ≤ M * discGaussNorm c s P := by
  have hM : 0 ≤ M := by
    have h0 := hw 0
    rw [pow_zero, pow_zero, mul_one, Module.End.one_apply] at h0
    exact (hν.1 w).trans h0
  set U := T - algebraMap K (Module.End K V) c with hU
  set Q := P.comp (X + Polynomial.C c) with hQ
  have hT : aeval T P = aeval U Q := by
    rw [hQ, aeval_comp]
    congr 1
    simp [hU]
  rw [hT, aeval_eq_sum_range, LinearMap.sum_apply]
  refine isUltrametricNormFun_sum_le hν _ _ (mul_nonneg hM (gaussNorm_nonneg _ _ hs)) fun i _ => ?_
  rw [LinearMap.smul_apply]
  have hg : ‖Q.coeff i‖ * s ^ i ≤ discGaussNorm c s P :=
    Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := s) (p := Q) hs i
  calc ν (Q.coeff i • (U ^ i) w) ≤ ‖Q.coeff i‖ * ν ((U ^ i) w) := hν.2.2.1 _ _
    _ ≤ ‖Q.coeff i‖ * (M * s ^ i) := mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)
    _ = M * (‖Q.coeff i‖ * s ^ i) := by ring
    _ ≤ M * discGaussNorm c s P := mul_le_mul_of_nonneg_left hg hM

theorem exists_lt_and_forall_lt_finset (D : Finset ℝ) {μ : ℝ} (h : ∀ d ∈ D, μ < d) :
    ∃ t : ℝ, μ < t ∧ ∀ d ∈ D, t < d := by
  rcases D.eq_empty_or_nonempty with hD | hD
  · exact ⟨μ + 1, by linarith, by simp [hD]⟩
  · refine ⟨(μ + D.min' hD) / 2, ?_, fun d hd => ?_⟩
    · have := h _ (D.min'_mem hD); linarith
    · have h1 := D.min'_le d hd
      have h2 := h _ (D.min'_mem hD)
      linarith

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
