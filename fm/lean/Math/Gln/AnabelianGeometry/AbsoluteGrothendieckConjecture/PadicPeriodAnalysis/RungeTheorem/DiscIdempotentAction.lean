import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.PolynomialDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem

open Polynomial Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → K} {μ : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace K X] {na : X →L[K] X} {C : ℝ}

theorem E_le_one (hμ : 0 < μ) {i j : ι} {E : K[X]} {ε : ℝ} (hε1 : ε ≤ 1)
    (h : discGaussNorm (γ j) μ (E - if i = j then 1 else 0) ≤ ε) : discGaussNorm (γ j) μ E ≤ 1 := by
  refine (discGaussNorm_le_of_sub hμ _ E _).trans (max_le (h.trans hε1) ?_)
  split_ifs
  · exact (discGaussNorm_one hμ _).le
  · rw [discGaussNorm_zero₂ hμ]; exact zero_le_one

theorem discGaussNorm_le_of_ne_index (hμ : 0 < μ) {i j : ι} (hij : i ≠ j) {E : K[X]} {ε : ℝ}
    (h : discGaussNorm (γ j) μ (E - if i = j then 1 else 0) ≤ ε) : discGaussNorm (γ j) μ E ≤ ε := by
  simpa [hij] using h

theorem E_on (hμ : 0 < μ) {i : ι} {E : K[X]} {ε : ℝ}
    (h : discGaussNorm (γ i) μ (E - if i = i then 1 else 0) ≤ ε) :
    discGaussNorm (γ i) μ (E - 1) ≤ ε := by
  simpa using h

section acts

variable (hμ : 0 < μ) (hC : 0 ≤ C)
  (hAct : ∀ (P : K[X]) (M : ℝ), 0 ≤ M → (∀ j, discGaussNorm (γ j) μ P ≤ M) → ‖aeval na P‖ ≤ C * M)
include hμ hC hAct

theorem tendsto_aeval_zero_of_gaussNorm (R : ℕ → K[X])
    (hR : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ j, discGaussNorm (γ j) μ (R k) ≤ ε) :
    Tendsto (fun k => aeval na (R k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hR (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_zero_right]
  calc ‖aeval na (R k)‖ ≤ C * (ε / (2 * (C + 1))) := hAct _ _ (by positivity) (hN k hk)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

variable {E : ι → ℕ → K[X]}
  (hE : ∀ i (ε : ℝ), 0 < ε → ∃ N, ∀ k ≥ N, ∀ j,
    discGaussNorm (γ j) μ (E i k - if i = j then 1 else 0) ≤ ε)
include hE

theorem cauchySeq_aeval_approx_idempotent (i : ι) : CauchySeq (fun k => aeval na (E i k)) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := hE i (ε / (2 * (C + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have hb : ∀ j, discGaussNorm (γ j) μ (E i n - E i N) ≤ ε / (2 * (C + 1)) := by
    intro j
    rw [show E i n - E i N = (E i n - if i = j then 1 else 0) - (E i N - if i = j then 1 else 0)
      by ring]
    exact (discGaussNorm_sub hμ _ _ _).trans (max_le (hN n hn j) (hN N le_rfl j))
  calc ‖aeval na (E i n - E i N)‖ ≤ C * (ε / (2 * (C + 1))) := hAct _ _ (by positivity) hb
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

variable [CompleteSpace X] {e : ι → X →L[K] X}
  (he : ∀ i, Tendsto (fun k => aeval na (E i k)) atTop (𝓝 (e i)))
include he

theorem discIdempotent_mul_aeval_comm (i : ι) (P : K[X]) : e i * aeval na P = aeval na P * e i := by
  have h1 : Tendsto (fun k => aeval na (E i k) * aeval na P) atTop (𝓝 (e i * aeval na P)) :=
    (he i).mul_const _
  have h2 : Tendsto (fun k => aeval na P * aeval na (E i k)) atTop (𝓝 (aeval na P * e i)) :=
    (he i).const_mul _
  have : (fun k => aeval na (E i k) * aeval na P) = fun k => aeval na P * aeval na (E i k) := by
    funext k; rw [← map_mul, ← map_mul, mul_comm]
  rw [this] at h1
  exact tendsto_nhds_unique h1 h2

theorem norm_discIdempotent_mul_aeval_le (j : ι) (P : K[X]) : ‖e j * aeval na P‖ ≤ C * discGaussNorm (γ j) μ P := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set η' := η / (C + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  set T : ℝ := 1 + ∑ l, discGaussNorm (γ l) μ P with hT
  have hT1 : ∀ l, discGaussNorm (γ l) μ P ≤ T := by
    intro l
    have := Finset.single_le_sum (f := fun l => discGaussNorm (γ l) μ P)
      (fun l _ => discGaussNorm_nonneg₃ hμ _ _) (Finset.mem_univ l)
    linarith
  have hT0 : 0 < T := by
    have : 0 ≤ ∑ l, discGaussNorm (γ l) μ P := Finset.sum_nonneg fun l _ => discGaussNorm_nonneg₃ hμ _ _
    linarith
  set ε := min 1 (η' / T) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := hE j ε hε0
  have hev : ∀ m ≥ N, ‖aeval na (E j m * P)‖ ≤ C * max (discGaussNorm (γ j) μ P) η' := by
    intro m hm
    refine hAct _ _ (le_max_of_le_right hη'0.le) fun l => ?_
    rw [discGaussNorm_mul₂ hμ]
    by_cases hl : j = l
    · subst hl
      have := E_le_one hμ (min_le_left _ _) (hN m hm j)
      calc discGaussNorm (γ j) μ (E j m) * discGaussNorm (γ j) μ P ≤ 1 * discGaussNorm (γ j) μ P :=
            mul_le_mul_of_nonneg_right this (discGaussNorm_nonneg₃ hμ _ _)
        _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
    · have h1 := discGaussNorm_le_of_ne_index hμ hl (hN m hm l)
      calc discGaussNorm (γ l) μ (E j m) * discGaussNorm (γ l) μ P ≤ (η' / T) * T :=
            mul_le_mul (h1.trans (min_le_right _ _)) (hT1 l) (discGaussNorm_nonneg₃ hμ _ _)
              (by positivity)
        _ = η' := div_mul_cancel₀ _ hT0.ne'
        _ ≤ _ := le_max_right _ _
  have hlim : Tendsto (fun m => aeval na (E j m * P)) atTop (𝓝 (e j * aeval na P)) := by
    simp only [map_mul]
    exact (he j).mul_const _
  have h1 : ‖e j * aeval na P‖ ≤ C * max (discGaussNorm (γ j) μ P) η' :=
    le_of_tendsto (hlim.norm) (eventually_atTop.2 ⟨N, hev⟩)
  calc ‖e j * aeval na P‖ ≤ C * max (discGaussNorm (γ j) μ P) η' := h1
    _ ≤ C * (discGaussNorm (γ j) μ P + η') := by
        gcongr
        exact max_le (le_add_of_nonneg_right hη'0.le) (le_add_of_nonneg_left (discGaussNorm_nonneg₃ hμ _ _))
    _ = C * discGaussNorm (γ j) μ P + C * η' := by ring
    _ ≤ C * discGaussNorm (γ j) μ P + η := by
        gcongr
        rw [hη', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem discIdempotent_mul_discIdempotent (i j : ι) : e i * e j = if i = j then e i else 0 := by
  set R : ℕ → K[X] := fun k => E i k * E j k - if i = j then E i k else 0 with hR
  have hR0 : Tendsto (fun k => aeval na (R k)) atTop (𝓝 0) := by
    refine tendsto_aeval_zero_of_gaussNorm hμ hC hAct R fun ε hε => ?_
    set ε' := min ε 1
    have hε' : 0 < ε' := lt_min hε one_pos
    obtain ⟨Ni, hNi⟩ := hE i ε' hε'
    obtain ⟨Nj, hNj⟩ := hE j ε' hε'
    refine ⟨max Ni Nj, fun k hk m => ?_⟩
    have hi := hNi k (le_of_max_le_left hk) m
    have hj := hNj k (le_of_max_le_right hk) m
    have hi1 := E_le_one hμ (min_le_right _ _) hi
    have hj1 := E_le_one hμ (min_le_right _ _) hj
    by_cases hij : i = j
    · subst hij
      simp only [hR, if_true]
      rw [show E i k * E i k - E i k = E i k * (E i k - 1) by ring, discGaussNorm_mul₂ hμ]
      by_cases him : i = m
      · subst him
        have := E_on hμ hi
        calc discGaussNorm (γ i) μ (E i k) * discGaussNorm (γ i) μ (E i k - 1) ≤ 1 * ε' :=
              mul_le_mul hi1 this (discGaussNorm_nonneg₃ hμ _ _) zero_le_one
          _ ≤ ε := by rw [one_mul]; exact min_le_left _ _
      · have h0 := discGaussNorm_le_of_ne_index hμ him hi
        have h2 : discGaussNorm (γ m) μ (E i k - 1) ≤ 1 :=
          (discGaussNorm_sub hμ _ _ _).trans (max_le hi1 (discGaussNorm_one hμ _).le)
        calc discGaussNorm (γ m) μ (E i k) * discGaussNorm (γ m) μ (E i k - 1) ≤ ε' * 1 :=
              mul_le_mul h0 h2 (discGaussNorm_nonneg₃ hμ _ _) hε'.le
          _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
    · simp only [hR, hij, if_false, sub_zero]
      rw [discGaussNorm_mul₂ hμ]
      by_cases him : i = m
      · subst him
        have h0 := discGaussNorm_le_of_ne_index hμ (Ne.symm hij) hj
        calc discGaussNorm (γ i) μ (E i k) * discGaussNorm (γ i) μ (E j k) ≤ 1 * ε' :=
              mul_le_mul hi1 h0 (discGaussNorm_nonneg₃ hμ _ _) zero_le_one
          _ ≤ ε := by rw [one_mul]; exact min_le_left _ _
      · have h0 := discGaussNorm_le_of_ne_index hμ him hi
        calc discGaussNorm (γ m) μ (E i k) * discGaussNorm (γ m) μ (E j k) ≤ ε' * 1 :=
              mul_le_mul h0 hj1 (discGaussNorm_nonneg₃ hμ _ _) hε'.le
          _ ≤ ε := by rw [mul_one]; exact min_le_left _ _
  have hlim : Tendsto (fun k => aeval na (R k)) atTop
      (𝓝 (e i * e j - if i = j then e i else 0)) := by
    have : (fun k => aeval na (R k)) =
        fun k => aeval na (E i k) * aeval na (E j k) - if i = j then aeval na (E i k) else 0 := by
      funext k
      simp only [hR, map_sub, map_mul]
      split_ifs <;> simp
    rw [this]
    refine ((he i).mul (he j)).sub ?_
    split_ifs
    · exact he i
    · exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim hR0)

theorem sum_discIdempotent_eq_one : ∑ i, e i = 1 := by
  set R : ℕ → K[X] := fun k => ∑ i, E i k - 1 with hR
  have hR0 : Tendsto (fun k => aeval na (R k)) atTop (𝓝 0) := by
    refine tendsto_aeval_zero_of_gaussNorm hμ hC hAct R fun ε hε => ?_
    choose N hN using fun i => hE i ε hε
    refine ⟨Finset.univ.sup N, fun k hk m => ?_⟩
    have : R k = ∑ i, (E i k - if i = m then 1 else 0) := by
      simp only [hR, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this]
    exact discGaussNorm_sum hμ _ _ _ hε.le fun i _ =>
      hN i k ((Finset.le_sup (Finset.mem_univ i)).trans hk) m
  have hlim : Tendsto (fun k => aeval na (R k)) atTop (𝓝 (∑ i, e i - 1)) := by
    have : (fun k => aeval na (R k)) = fun k => ∑ i, aeval na (E i k) - 1 := by
      funext k; simp [hR, map_sum]
    rw [this]
    exact (tendsto_finset_sum _ fun i _ => he i).sub tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim hR0)

theorem discIdempotent_apply_mem_of_isClosed (Y : Submodule K X) (hY : IsClosed (Y : Set X))
    (hna : ∀ y ∈ Y, na y ∈ Y) (i : ι) (y : X) (hy : y ∈ Y) : e i y ∈ Y := by
  have hpoly : ∀ (P : K[X]) (y : X), y ∈ Y → aeval na P y ∈ Y := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      intro y hy
      rw [map_add, ContinuousLinearMap.add_apply]
      exact Y.add_mem (hp y hy) (hq y hy)
    | monomial n a =>
      intro y hy
      rw [aeval_monomial, ContinuousLinearMap.mul_apply]
      have hpow : ∀ n (y : X), y ∈ Y → (na ^ n) y ∈ Y := by
        intro n
        induction n with
        | zero => intro y hy; simpa using hy
        | succ n ih =>
          intro y hy
          rw [pow_succ', ContinuousLinearMap.mul_apply]
          exact hna _ (ih y hy)
      have : (algebraMap K (X →L[K] X) a) ((na ^ n) y) = a • (na ^ n) y := by
        rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.one_apply]
      rw [this]
      exact Y.smul_mem a (hpow n y hy)
  have hlim : Tendsto (fun k => aeval na (E i k) y) atTop (𝓝 (e i y)) :=
    ((continuous_id.clm_apply continuous_const).tendsto (e i)).comp (he i)
  exact hY.mem_of_tendsto hlim (Eventually.of_forall fun k => hpoly _ y hy)

end acts

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem
