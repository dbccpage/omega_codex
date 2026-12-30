import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Tilt.SharpCongruences

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem tiltData_sharp_zero (TD : CyclotomicTiltData p Cb) : TD.sharp 0 = 0 := by
  have := TD.sharp_norm 0
  rw [norm_zero] at this
  exact norm_eq_zero.mp this

theorem norm_sharp_sum_sub_sum_sharp_le (TD : CyclotomicTiltData p Cb) {ι : Type} (s : Finset ι) (b : ι → Cb)
    (hb : ∀ k ∈ s, ‖b k‖ ≤ 1) :
    ‖TD.sharp (∑ k ∈ s, b k) - ∑ k ∈ s, TD.sharp (b k)‖ ≤ (p : ℝ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tiltData_sharp_zero TD]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hS : ‖∑ k ∈ s, b k‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have ha : ‖b a‖ ≤ 1 := hb a (Finset.mem_insert_self a s)
    have key := TD.sharp_add (b a) (∑ k ∈ s, b k) ha hS
    have ih' := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have e : TD.sharp (b a + ∑ k ∈ s, b k) - (TD.sharp (b a) + ∑ k ∈ s, TD.sharp (b k)) =
        (TD.sharp (b a + ∑ k ∈ s, b k) - TD.sharp (b a) - TD.sharp (∑ k ∈ s, b k)) +
        (TD.sharp (∑ k ∈ s, b k) - ∑ k ∈ s, TD.sharp (b k)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le key ih')

theorem sharpRoot_mul (TD : CyclotomicTiltData p Cb) (N : ℕ) (x y : Cb) :
    sharpRoot p TD N (x * y) = sharpRoot p TD N x * sharpRoot p TD N y := by
  simp [sharpRoot, map_mul]

theorem sharpRoot_norm_le_one (TD : CyclotomicTiltData p Cb) (N : ℕ) {x : Cb} (hx : ‖x‖ ≤ 1) :
    ‖sharpRoot p TD N x‖ ≤ 1 := by
  have hp0 := cast_prime_pos_real p
  rw [norm_sharpRoot_eq_rpow TD N x]; exact Real.rpow_le_one (norm_nonneg _) hx (by positivity)

theorem sharpRoot_close (TD : CyclotomicTiltData p Cb) (N : ℕ) {x y : Cb} (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ N))) :
    ‖sharpRoot p TD N x - sharpRoot p TD N y‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 := cast_prime_pos_real p
  unfold sharpRoot
  refine sharp_close1 TD ?_ ?_
  · rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hy (by positivity)
  · rw [← map_sub, norm_iterateFrobeniusEquiv_symm]
    calc ‖x - y‖ ^ (((p : ℝ) ^ N)⁻¹) ≤ ((p : ℝ) ^ (-((p : ℝ) ^ N))) ^ (((p : ℝ) ^ N)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) h (by positivity)
      _ = (p : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hp0.le, neg_mul, mul_inv_cancel₀ (by positivity), Real.rpow_neg_one]

theorem sharpRoot_tendsto (TD : CyclotomicTiltData p Cb) (N : ℕ) {ι : Type} {a : ι → Cb}
    (ha : Tendsto a cofinite (𝓝 0)) :
    Tendsto (fun k => sharpRoot p TD N (a k)) cofinite (𝓝 0) := by
  have hp0 := cast_prime_pos_real p
  have he : (0 : ℝ) < ((p : ℝ) ^ N)⁻¹ := by positivity
  rw [tendsto_zero_iff_norm_tendsto_zero] at ha ⊢
  have hn : ∀ k, ‖sharpRoot p TD N (a k)‖ = ‖a k‖ ^ (((p : ℝ) ^ N)⁻¹) :=
    fun k => norm_sharpRoot_eq_rpow TD N (a k)
  simp only [hn]
  have hc := (Real.continuousAt_rpow_const 0 (((p : ℝ) ^ N)⁻¹) (Or.inr he.le)).tendsto
  rw [Real.zero_rpow he.ne'] at hc
  exact hc.comp ha

theorem sharpRoot_tsum_congr_mod_p (TD : CyclotomicTiltData p Cb) : sharpRootTsumModP p TD := by
  intro N ι a ha1 ha0
  have hp0 := cast_prime_pos_real p
  have hsa : Summable a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ha0
  have hsb : Summable (fun k => sharpRoot p TD N (a k)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (sharpRoot_tendsto TD N ha0)
  set S := ∑' k, a k
  set T := ∑' k, sharpRoot p TD N (a k)
  have hS1 : ‖S‖ ≤ 1 := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one ha1
  have hε : (0 : ℝ) < (p : ℝ) ^ (-((p : ℝ) ^ N)) := by positivity
  have h1 := Metric.tendsto_nhds.mp hsa.hasSum _ hε
  have h2 := Metric.tendsto_nhds.mp hsb.hasSum _ (inv_pos.mpr hp0)
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  rw [dist_eq_norm] at hs1 hs2
  have hfin : sharpRoot p TD N (∑ k ∈ s, a k) = TD.sharp (∑ k ∈ s,
      (iterateFrobeniusEquiv Cb p N).symm (a k)) := by
    simp [sharpRoot, map_sum]
  have hA : ‖sharpRoot p TD N S - sharpRoot p TD N (∑ k ∈ s, a k)‖ ≤ (p : ℝ)⁻¹ := by
    refine sharpRoot_close TD N ?_ ?_
    · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun k _ => ha1 k)
    · rw [← norm_neg, neg_sub]; exact hs1.le
  have hB : ‖sharpRoot p TD N (∑ k ∈ s, a k) - ∑ k ∈ s, sharpRoot p TD N (a k)‖ ≤ (p : ℝ)⁻¹ := by
    rw [hfin]
    refine norm_sharp_sum_sub_sum_sharp_le TD s _ (fun k _ => ?_)
    have := norm_iterateFrobeniusEquiv_symm (p := p) N (a k)
    rw [this]; exact Real.rpow_le_one (norm_nonneg _) (ha1 k) (by positivity)
  have hC : ‖∑ k ∈ s, sharpRoot p TD N (a k) - T‖ ≤ (p : ℝ)⁻¹ := hs2.le
  have e : sharpRoot p TD N S - T =
      (sharpRoot p TD N S - sharpRoot p TD N (∑ k ∈ s, a k)) +
      ((sharpRoot p TD N (∑ k ∈ s, a k) - ∑ k ∈ s, sharpRoot p TD N (a k)) +
       (∑ k ∈ s, sharpRoot p TD N (a k) - T)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA ?_)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hB hC)

theorem sharpRoot_mul_matrix_congr_mod_p (TD : CyclotomicTiltData p Cb) : sharpRootMatrixMulModP p TD := by
  intro N I A B _hA hB hA1 hB1 i j
  have h0 : Tendsto (fun k => A i k * B k j) cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hBj := hB.2 j
    rw [tendsto_zero_iff_norm_tendsto_zero] at hBj
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hBj
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hA1 i k)
  have := sharpRoot_tsum_congr_mod_p TD N (fun k => A i k * B k j)
    (fun k => by rw [norm_mul]; exact mul_le_one₀ (hA1 i k) (norm_nonneg _) (hB1 k j)) h0
  simpa [tsumMatrixMul, sharpRoot_mul] using this

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
