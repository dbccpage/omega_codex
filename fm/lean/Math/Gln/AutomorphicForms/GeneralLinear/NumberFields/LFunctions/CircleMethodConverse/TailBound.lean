import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspidalBound

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace TailEstimate
open Spectral EigenvectorTotality ActionOperators CuspThetaTotality

theorem small_mono {θ : ℝ} {P Q : (ℕ → Mat r r E) → ℝ → ℝ → Prop} {C : ℝ} (hC : 0 < C) (hP : IsSmall n θ P)
    (h : ∀ ξ x ε, 0 < ε → P ξ x ε → Q ξ x (C * ε)) : IsSmall n θ Q := by
  obtain ⟨B, hB⟩ := hP
  refine ⟨B, fun σ hσ => ?_⟩
  obtain ⟨D, hD, hP⟩ := hB σ hσ
  refine ⟨C * D, by positivity, fun ξ x => ?_⟩
  have hQ : 0 < hts ξ n := zero_lt_one.trans_le (one_le_heights ξ n)
  convert h ξ x _ (by positivity) (hP ξ x) using 1
  ring

theorem small_forall {θ : ℝ} {ι : Type} (s : Finset ι) {P : ι → (ℕ → Mat r r E) → ℝ → ℝ → Prop}
    (hm : ∀ i ξ x ε ε', 0 < ε → ε ≤ ε' → P i ξ x ε → P i ξ x ε') (hP : ∀ i ∈ s, IsSmall n θ (P i)) :
    IsSmall n θ fun ξ x ε => ∀ i ∈ s, P i ξ x ε := by
  choose! B hB using hP
  refine ⟨∑ i ∈ s, |B i|, fun σ hσ => ?_⟩
  choose! D hD hP using fun i hi => hB i hi σ hσ
  have h0 : 0 ≤ ∑ i ∈ s, D i := Finset.sum_nonneg fun i hi => (hD i hi).le
  refine ⟨∑ i ∈ s, D i + 1, by positivity, fun ξ x i hi => ?_⟩
  have hQ := one_le_heights ξ n
  have hDi := hD i hi
  refine hm i ξ x _ _ (by positivity) ?_ (hP i hi ξ x)
  have h1 : D i ≤ ∑ i ∈ s, D i + 1 := by linarith [Finset.single_le_sum (fun i hi => (hD i hi).le) hi]
  have h2 : B i ≤ ∑ i ∈ s, |B i| := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) hi)
  gcongr

theorem small_top {a : ℕ → Place E → ℂ} {θ : ℝ} {M : Submodule ℂ (L2 r E)} [M.HasOrthogonalProjection]
    (h1 : SmallOn a n θ r M) (h2 : SmallOn a n θ r Mᗮ) : SmallOn a n θ r ⊤ := by
  intro φ R hφ hR
  have := small_forall (n := n) (θ := θ) ({M, Mᗮ} : Finset (Submodule ℂ (L2 r E))) (P := fun N ξ x ε => ∀ j, ∀ w ∈ N,
      ‖wtL j (((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod (wtL (j + x) w))‖ ≤ ε * ‖w‖)
    (fun N ξ x ε ε' _ h H j w hw => (H j w hw).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨h1 φ R hφ hR, h2 φ R hφ hR⟩)
  refine small_mono two_pos this fun ξ x ε hε H j w _ => ?_
  have e1 := H M (by simp) j _ (M.starProjection_apply_mem w)
  have e2 := H Mᗮ (by simp) j _ (Mᗮ.starProjection_apply_mem w)
  have n1 := mul_le_mul_of_nonneg_left (M.norm_starProjection_apply_le w) hε.le
  have n2 := mul_le_mul_of_nonneg_left (Mᗮ.norm_starProjection_apply_le w) hε.le
  conv_lhs => rw [← M.starProjection_add_starProjection_orthogonal w, map_add, map_add, map_add]
  refine (norm_add_le _ _).trans ?_
  linarith

def clamp (s : ℝ) : ℝ := max 0 (min s 1)

theorem tent_eq_clamp_sub_clamp (s : ℝ) : tentFunction₈ 1 s = clamp (s + 1) - clamp s := by
  change max (1 - |s|) 0 = _
  unfold clamp
  rcases abs_cases s with h | h <;> simp only [max_def, min_def] <;> split_ifs <;> linarith [h.1, h.2]

def weightWindowSum (j : ℝ) (N : ℕ) (g : GA r E) : ℂ := (clamp (detPos g - j + N + 1) - clamp (detPos g - j - N + 1) : ℝ)

theorem roof_succ_eq_add_wt (j : ℝ) (N : ℕ) (g : GA r E) : weightWindowSum j (N + 1) g = weightWindowSum j N g + (wt (j + N) g + wt (j + -(N + 1)) g) := by
  simp only [weightWindowSum, wt, tent_eq_clamp_sub_clamp]
  norm_cast
  push_cast
  ring_nf

theorem norm_roof_le_one (j : ℝ) (N : ℕ) (g : GA r E) : ‖weightWindowSum j N g‖ ≤ 1 := by
  have h : ∀ s, 0 ≤ clamp s ∧ clamp s ≤ 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  rw [weightWindowSum, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(h (detPos g - j + N + 1)).1, (h (detPos g - j + N + 1)).2, (h (detPos g - j - N + 1)).1,
    (h (detPos g - j - N + 1)).2]

theorem continuous_weightWindowSum (j : ℝ) (N : ℕ) : Continuous (weightWindowSum j N : GA r E → ℂ) := by
  have := continuous_detPos (n := r) (E := E)
  unfold weightWindowSum clamp
  fun_prop

theorem eventually_weightWindowSum_eq_one (j : ℝ) (g : GA r E) : ∀ᶠ N in atTop, weightWindowSum j N g = 1 := by
  obtain ⟨M, hM⟩ := exists_nat_ge (|detPos g - j| + 1)
  filter_upwards [eventually_ge_atTop M] with N hN
  have : (M : ℝ) ≤ N := Nat.cast_le.2 hN
  have h1 := le_abs_self (detPos g - j)
  have h2 := neg_abs_le (detPos g - j)
  rw [weightWindowSum, clamp, clamp, min_eq_right (by linarith), min_eq_left (by linarith), max_eq_right zero_le_one, max_eq_left (by linarith)]
  simp

theorem tendsto_act_roof_mul {k f : GA r E → ℂ} (hk : Integrable k .haar) (hf : Bc f) (j : ℝ) (g : GA r E) :
    Tendsto (fun N => act k (weightWindowSum j N * f) g) atTop (𝓝 (act k f g)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖k x * f (g * x)‖)
    (fun N => (int_mul hk (mul_compatibility (continuous_weightWindowSum j N) (norm_roof_le_one j N) hf) g).1) (int_mul hk hf g).norm
    (fun N => .of_forall fun x => ?_) (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_weightWindowSum_eq_one j (g * x)).mono fun N h => by simp [h]))
  rw [Pi.mul_apply, mul_left_comm, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_roof_le_one j N _)

theorem exists_piece {f : GA r E → ℂ} {W : L2 r E} {σ j : ℝ} (hσ : 0 ≤ σ) (hW : Rep W fun g => Real.exp (-σ * |detPos g - j|) * f g)
    (x : ℝ) : ∃ w, Rep (wtL (j + x) w) (wt (j + x) * f) ∧ ‖w‖ ≤ Real.exp (σ * (|x| + 1)) * ‖W‖ := by
  have hb : ∀ t : ℝ, ‖Real.exp (σ * min |t - j| (|x| + 1))‖ ≤ Real.exp (σ * (|x| + 1)) := fun t => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact min_le_right _ _
  let χ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Real.exp (σ * min |t - j| (|x| + 1))) (by fun_prop) _ hb
  refine ⟨weight χ W, (rep_weightOperator (hW.weight χ) _).congr fun g => ?_, norm_le_of_rep (hW.weight χ) hW (Real.exp_pos _).le fun g => ?_⟩
  · simp only [Pi.mul_apply]
    by_cases h0 : wt (j + x) g = 0
    · simp [h0]
    have h1 := wt_ne h0
    have h2 : |detPos g - j| ≤ |x| + 1 := by
      have := abs_add_le (detPos g - (j + x)) x
      rw [show detPos g - (j + x) + x = detPos g - j by ring] at this
      linarith
    simp only [χ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, min_eq_left h2]
    rw [← mul_assoc (Real.exp _ : ℂ), ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem exp_le (N : ℕ) : Real.exp (-(N : ℝ)) ≤ (1 / 2) ^ N := by
  rw [← mul_neg_one, Real.exp_nat_mul]
  gcongr
  rw [Real.exp_neg, one_div]
  gcongr
  linarith [Real.add_one_le_exp 1]

theorem exists_rep_weightWindowSum_mul_norm_le {f : GA r E → ℂ} {W : L2 r E} {σ j K : ℝ} (hσ : 0 ≤ σ) (hW : Rep W fun g => Real.exp (-σ * |detPos g - j|) * f g)
    (hK : 0 ≤ K) {A : Op r E} (hA : ∀ x w, ‖A (wtL (j + x) w)‖ ≤ K * Real.exp (-(σ + 1) * |x|) * ‖w‖) (N : ℕ) :
    ∃ u, Rep u (weightWindowSum j N * f) ∧ ‖A u‖ ≤ 2 * K * Real.exp σ * ‖W‖ * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i := by
  have key : ∀ (x : ℝ) (N : ℕ), N ≤ |x| → ∃ u, Rep u (wt (j + x) * f) ∧ ‖A u‖ ≤ K * Real.exp σ * ‖W‖ * (1 / 2) ^ N := by
    intro x N hN
    obtain ⟨w, h1, h2⟩ := exists_piece hσ hW x
    refine ⟨_, h1, (hA x w).trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)⟩
    have e : Real.exp (-(σ + 1) * |x|) * Real.exp (σ * (|x| + 1)) = Real.exp σ * Real.exp (-|x|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-|x|) ≤ (1 / 2) ^ N := (Real.exp_le_exp.2 (by linarith)).trans (exp_le N)
    calc _ = K * Real.exp σ * ‖W‖ * Real.exp (-|x|) := by linear_combination K * ‖W‖ * e
      _ ≤ _ := by gcongr
  induction N with
  | zero => exact ⟨0, EigenvectorTotality.rep_zero.congr fun g => by simp [weightWindowSum], by simp⟩
  | succ N ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨u1, hu1, h1⟩ := key N N (le_abs_self _)
    obtain ⟨u2, hu2, h2⟩ := key (-(N + 1)) N (by linarith [neg_abs_le (-((N : ℝ) + 1))])
    refine ⟨u + (u1 + u2), (hu.add (hu1.add hu2)).congr fun g => by simp only [Pi.mul_apply, roof_succ_eq_add_wt]; ring, ?_⟩
    rw [map_add, map_add, Finset.sum_range_succ]
    linarith [norm_add_le (A u) (A u1 + A u2), norm_add_le (A u1) (A u2)]

theorem tail_of_top (hk : St_ker E) {a : ℕ → Place E → ℂ} (ha : Bdd a) (hn : 1 ≤ n) (hr : 1 ≤ r) {θ : ℝ}
    (H : SmallOn a n θ r ⊤) : Tail a n θ r := by
  intro φ R hφ hR
  obtain ⟨C, hC⟩ := hk r hr n hn φ R hφ hR
  obtain ⟨B, hB⟩ := H φ R hφ hR
  refine ⟨θ + B, fun σ hσ => ?_⟩
  obtain ⟨D, hD, H⟩ := hB (σ + 1) (by linarith)
  refine ⟨4 * D * Real.exp σ, fun ξ j f hf => ?_⟩
  have hQ : 0 < hts ξ n := zero_lt_one.trans_le (one_le_heights ξ n)
  obtain ⟨hi, k, hk, he⟩ := hC a ξ ha
  have he' : ∀ f, Bc f → ops a φ R ξ n f = act k f := fun f hf => by simpa [power] using he f hf 0 le_rfl
  by_cases ht : n2 (fun g => Real.exp (-σ * |detPos g - j|) * f g) = ⊤
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  obtain ⟨W, hW⟩ := exists_rep (φ := fun g => Real.exp (-σ * |detPos g - j|) * f g) (memLp_iff.2 (lt_top_iff_ne_top.2 ht))
    fun γ g => by rw [detPos_mul, detPos_global, zero_add, hf.2]
  have hb := fun N => mul_compatibility (continuous_weightWindowSum j N) (norm_roof_le_one j N) hf.1
  rw [he' f hf.1, n2]
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun N : ℕ => wt j * act k (weightWindowSum j N * f)) (.of_forall fun N => ?_)
    (fun N => (boundedContinuous_wt j (isBoundedContinuous_act (good_int hk) (hb N))).1.aestronglyMeasurable) (boundedContinuous_wt j (isBoundedContinuous_act (good_int hk) hf.1)).1.aestronglyMeasurable
    (.of_forall fun g => (tendsto_act_roof_mul (good_int hk) hf.1 j g).const_mul _)
  obtain ⟨u, hu, h⟩ := exists_rep_weightWindowSum_mul_norm_le hσ hW (K := D * hts ξ n ^ (θ * (σ + 1) + B)) (by positivity)
    (A := wtL j * ((List.range n).map fun i => convolutionOperatorL2 (ker (a i) φ R (ξ i))).prod) (fun x w => by rw [mul_apply_eq_comp]; exact H ξ x j w trivial) N
  rw [mul_apply_eq_comp] at h
  have r1 := rep_weightOperator (rep_ops (fun i => good_int (hi i)) n _ _ (hb N) hu) j
  rw [he' _ (hb N)] at r1
  refine r1.enorm.trans_le ?_
  rw [n2, hW.enorm, ← ofReal_norm W, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h.trans ((mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)).trans (le_of_eq ?_)))
  rw [show θ * (σ + 1) + B = θ * σ + (θ + B) by ring]
  ring

end TailEstimate

theorem s_tail (hk : St_ker E) : St_tail E := fun _ ha _ hn _ _ _ hr h1 h2 =>
  TailEstimate.tail_of_top hk ha hn hr (TailEstimate.small_top h1 h2)

end GeneralLinearForms.Arcs
