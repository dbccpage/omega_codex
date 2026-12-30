import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MonomialSummand
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Complex MvPolynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics

theorem theta_decay_at_zero_of_monomials (hS : MonoSum) (hD : MonoDec) : ArtinGalois.Z.ThetaDecayAtZero := by
  unfold ArtinGalois.Z.ThetaDecayAtZero ArtinGalois.Z.AllJ
  intro J _ _ _ α hα C hC hCc M
  obtain ⟨Λ, hd, hz, n, x, P, hP⟩ := hα
  set K : Set (ℝ × (J → J → ℂ) × (J → J → J → ℂ)) := Set.Icc 0 1 ×ˢ C ×ˢ Metric.closedBall 0 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (hCc.prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z =>
      ∑ i, ∑ d ∈ (big (P i)).support, ‖eval (pt z.1 z.2.1 z.2.2) (coeff d (big (P i)))‖)
    (Continuous.continuousOn (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun d _ => (coeff_cont _).norm))
  have hc0 : ∀ i d, ∃ c : ℝ, d ≠ 0 → ∀ H ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖∑' y : Λ, ga d H r (x i + y)‖ ≤ c * r ^ M := fun i d => by
    by_cases h : d = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨c, hc⟩ := hD J Λ (x i) d h C hC hCc M
      exact ⟨c, fun _ => hc⟩
  choose c hc using hc0
  refine ⟨B * ∑ i, ∑ d ∈ (big (P i)).support, |c i d|, ?_⟩
  intro H hH A hA r r0 r1
  have hsum : ∀ i d, Summable fun y : Λ => ga d H r (x i + y) := fun i d =>
    hS J Λ (x i) d H (hC hH) r r0
  have pw : ∀ l : J → ℂ, α l (Matrix.of (r • H) *ᵥ star l) * cexp (-ArtinSoluble.Z.K.herm (Matrix.of (r • H)) l l) *
      (Matrix.of fun i => Matrix.of (A i) *ᵥ star l).det =
      ∑ i, ∑ d ∈ (big (P i)).support, eval (pt r H A) (coeff d (big (P i))) *
        (if l - x i ∈ Λ then ga d H r l else 0) := by
    intro l
    rw [hP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : l - x i ∈ Λ
    · simp only [h, if_true]
      rw [mul_right_comm, expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [ga]
      ring
    · simp [h]
  have key : ArtinGalois.Z.theta α (r • H) A = ∑ i, ∑ d ∈ (big (P i)).support,
      eval (pt r H A) (coeff d (big (P i))) * ∑' y : Λ, ga d H r (x i + y) := by
    unfold ArtinGalois.Z.theta
    rw [tsum_congr pw, Summable.tsum_finsetSum fun i _ => summable_sum fun d _ =>
      ((coset Λ (x i) _ (hsum i d)).1.mul_left _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun d _ => ((coset Λ (x i) _ (hsum i d)).1.mul_left _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tsum_mul_left, (coset Λ (x i) _ (hsum i d)).2]
  have hzK : (r, H, A) ∈ K := ⟨⟨r0.le, r1⟩, hH, by simpa using hA⟩
  have hBz := hB _ hzK
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ => norm_nonneg _)] at hBz
  have rM : 0 ≤ r ^ M := pow_nonneg r0.le M
  rw [key]
  refine (norm_sum_le _ _).trans ?_
  have step : ∀ i, ∀ d ∈ (big (P i)).support,
      ‖eval (pt r H A) (coeff d (big (P i))) * ∑' y : Λ, ga d H r (x i + y)‖ ≤
        ‖eval (pt r H A) (coeff d (big (P i)))‖ * (|c i d| * r ^ M) := by
    intro i d _
    rw [norm_mul]
    by_cases h : d = 0
    · subst h
      rw [coeff_zero_big, map_zero, norm_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left ((hc i d h H hH r r0 r1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) rM)) (norm_nonneg _)
  calc ∑ i, ‖∑ d ∈ (big (P i)).support, eval (pt r H A) (coeff d (big (P i))) *
        ∑' y : Λ, ga d H r (x i + y)‖
      ≤ ∑ i, ∑ d ∈ (big (P i)).support, ‖eval (pt r H A) (coeff d (big (P i)))‖ * (|c i d| * r ^ M) :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (step i))
    _ ≤ ∑ i, ∑ d ∈ (big (P i)).support, B * (|c i d| * r ^ M) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d hd => ?_
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) rM)
        refine le_trans ?_ hBz
        exact (Finset.single_le_sum (f := fun d => ‖eval (pt r H A) (coeff d (big (P i)))‖)
          (fun _ _ => norm_nonneg _) hd).trans (Finset.single_le_sum (f := fun i =>
            ∑ d ∈ (big (P i)).support, ‖eval (pt r H A) (coeff d (big (P i)))‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    _ = B * (∑ i, ∑ d ∈ (big (P i)).support, |c i d|) * r ^ M := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
        ring

end ArtinGaloisProofs.ThetaPoissonAsymptotics
