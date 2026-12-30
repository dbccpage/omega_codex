import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.FibreAtInfinity
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Topology.Instances.Matrix

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Filter Topology Finset Matrix Function
open Complex (normSq)
open scoped ContDiff

local notation "θ" => Real.smoothTransition

variable {n : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {x y : Point n} {R : ℝ}

structure Bounds (R : ℝ) (x : Point n) : Prop where
  two : 2 ≤ R
  norm : ‖x‖ ≤ R
  det : detAt x ≠ 0
  inv (i k) : ‖(of x.1)⁻¹ i k‖ ≤ R
  p : R⁻¹ ≤ ‖x.2.1‖
  α : Real.exp (-R) ≤ ‖x.2.2‖

theorem Bounds.mono (h : Bounds R x) {T} (l : R ≤ T) : Bounds T x :=
  ⟨h.1.trans l, h.2.trans l, h.3, fun i k => (h.4 i k).trans l, (inv_anti₀ (by linarith [h.1]) l).trans h.5, le_trans (by gcongr) h.6⟩

theorem exists_pow {f : ℝ → ℝ} (h : f.HasTemperateGrowth) : ∃ C : ℕ, ∀ R ≥ 2, f R ≤ R ^ C := by
  obtain ⟨k, C, p, l⟩ := h.norm_iteratedFDeriv_le_uniform 0
  obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨j + 2 * k, fun R r => (le_abs_self _).trans ((norm_iteratedFDeriv_zero.ge.trans (l 0 le_rfl R)).trans ?_)⟩
  rw [pow_add, pow_mul, Real.norm_of_nonneg (by linarith)]
  gcongr ?_ * ?_ ^ k
  · exact lt.le.trans (by gcongr)
  · nlinarith

theorem temperate_step : HasTemperateGrowth θ := by
  have s : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  refine .of_fderiv (k := 0) (C := 1) (HasCompactSupport.hasTemperateGrowth (.intro (isCompact_Icc (a := 0) (b := 1)) fun x m => ?_)
    (contDiff_infty_iff_fderiv.1 s).2) (fun _ => diff s) fun x => by simpa [abs_of_nonneg (Real.smoothTransition.nonneg x)] using Real.smoothTransition.le_one x
  obtain ⟨c, e⟩ : ∃ c, θ =ᶠ[𝓝 x] fun _ => c := by
    rcases not_and_or.1 m with h | h <;> rw [not_le] at h
    exacts [⟨0, (eventually_le_nhds h).mono fun _ => Real.smoothTransition.zero_of_nonpos⟩, ⟨1, (eventually_ge_nhds h).mono fun _ => Real.smoothTransition.one_of_one_le⟩]
  simp [e.fderiv_eq]

theorem pos_of_step {t} (h : θ t ≠ 0) : 0 < t := not_le.1 (mt Real.smoothTransition.zero_of_nonpos h)

def Two (f : E → V) (x : E) (c : ℝ) : Prop := ∀ i ≤ 2, ‖iteratedFDeriv ℝ i f x‖ ≤ c

theorem Two.congr {f g : E → V} {x c} (h : Two f x c) (e : g =ᶠ[𝓝 x] f) : Two g x c := fun i l => (e.iteratedFDeriv ℝ i).self_of_nhds ▸ h i l

theorem exists_two {f : V × E → ℝ} (h : f.HasTemperateGrowth) :
    ∃ k : ℕ, ∃ C ≥ 0, ∀ p x B, ‖p‖ ≤ B → ‖x‖ ≤ B → Two (fun x => f (p, x)) x (C * (1 + B) ^ k) := by
  obtain ⟨k, C, c, l⟩ := h.norm_iteratedFDeriv_le_uniform 2
  refine ⟨k, C, c, fun p x B a b i m => ?_⟩
  rw [show (fun x => f (p, x)) = (fun z => f ((p, 0) + z)) ∘ ContinuousLinearMap.inr ℝ V E by ext; simp,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ (f := fun z => f ((p, 0) + z)) (h.1.comp (by fun_prop)) _ (mod_cast le_top), iteratedFDeriv_comp_add_left]
  grw [ContinuousMultilinearMap.norm_compContinuousLinearMap_le, l i m, ContinuousLinearMap.norm_inr_le_one]
  simp only [prod_const_one, mul_one]
  gcongr; simp [a, b]

def sqLen (v : Fin n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem sqLen_nonneg (v : Fin n → ℂ) : 0 ≤ sqLen v := by unfold sqLen; positivity

theorem le_sqLen (v : Fin n → ℂ) : ‖v‖ ^ 2 ≤ sqLen v := (Real.le_sqrt (norm_nonneg v) (sqLen_nonneg v)).1 <|
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le (single_le_sum (f := (‖v ·‖ ^ 2)) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem sqLen_le {v : Fin n → ℂ} (h : ‖v‖ ≤ R) : sqLen v ≤ n * R ^ 2 := by grw [sqLen, norm_le_pi_norm v, h]; simp

def sqG (x : Point n) : ℝ := ∑ i, sqLen (x.1 i)
def sqU (x : Point n) : ℝ := sqLen x.2.1 * sqLen x.2.2

theorem sqU_nonneg (x : Point n) : 0 ≤ sqU x := mul_nonneg (sqLen_nonneg _) (sqLen_nonneg _)

theorem le_sqU (x : Point n) : (‖x.2.1‖ * ‖x.2.2‖) ^ 2 ≤ sqU x := mul_pow ‖x.2.1‖ _ 2 ▸ mul_le_mul (le_sqLen _) (le_sqLen _) (sq_nonneg _) (sqLen_nonneg _)

theorem le_sqG (x : Point n) (i) : ‖x.1 i‖ ≤ 1 + sqG x := by
  have : sqLen (x.1 i) ≤ sqG x := single_le_sum (f := fun i => sqLen (x.1 i)) (fun _ _ => sqLen_nonneg _) (mem_univ i)
  nlinarith [le_sqLen (x.1 i)]

theorem sqU_rescale (c d) (x : Point n) : sqU (rescale c d x) = ‖c * d‖ ^ 2 * sqU x := by simp [sqU, sqLen, rescale, mul_pow, ← mul_sum]; ring

theorem translate_rescale (γ c d) (x : Point n) : translate γ (rescale c d x) = rescale c d (translate γ x) := by simp only [translate, rescale, smul_vecMul]

def bump (p : (Fin n → Fin n → ℂ) × ℝ × ℝ × ℝ) (x : Point n) : ℝ :=
  θ (2 - p.2.1 * sqG (translate (of p.1) x) - p.2.2.1 * sqU (translate (of p.1) x)) * θ (p.2.2.2 * sqU (translate (of p.1) x) - 1)

theorem temperate_prod {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → V × W} (h : f.HasTemperateGrowth) :
    (fun z => (f z).1).HasTemperateGrowth ∧ (fun z => (f z).2).HasTemperateGrowth :=
  ⟨(ContinuousLinearMap.fst ℝ V W).hasTemperateGrowth.comp h, (ContinuousLinearMap.snd ℝ V W).hasTemperateGrowth.comp h⟩

theorem temperate_sq {γ : E → Fin n → Fin n → ℂ} {x : E → Point n} (g : γ.HasTemperateGrowth) (f : x.HasTemperateGrowth) :
    (fun z => sqG (translate (of (γ z)) (x z))).HasTemperateGrowth ∧ (fun z => sqU (translate (of (γ z)) (x z))).HasTemperateGrowth := by
  have a {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : E → Fin n → V} (h : v.HasTemperateGrowth) (i) : (v · i).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (φ := fun _ => V) i).hasTemperateGrowth.comp h
  have s {v : E → Fin n → ℂ} (h : ∀ i, (v · i).HasTemperateGrowth) : (fun z => sqLen (v z)).HasTemperateGrowth :=
    .sum fun i _ => (hasTemperateGrowth_norm_sq ℂ).comp (h i)
  have m {v : E → Fin n → ℂ} (h : v.HasTemperateGrowth) : (fun z => sqLen (v z ᵥ* of (γ z))).HasTemperateGrowth := s fun k => by
    simp only [vecMul, dotProduct, of_apply]; exact .sum fun j _ => (a h j).fun_mul (a (a g j) k)
  obtain ⟨p, u⟩ := temperate_prod f
  obtain ⟨q, r⟩ := temperate_prod u
  simp only [sqG, sqU, translate]
  exact ⟨.sum fun i _ => m (a p i), (s (a q)).fun_mul (m r)⟩

theorem continuous_sq (γ : Matrix (Fin n) (Fin n) ℂ) : (Continuous fun x => sqG (translate γ x)) ∧ Continuous fun x => sqU (translate γ x) :=
  (temperate_sq (.const (of.symm γ)) .id).imp (·.1.continuous) (·.1.continuous)

theorem temperate_bump : (uncurry (bump (n := n))).HasTemperateGrowth := by
  obtain ⟨p, x⟩ := temperate_prod (HasTemperateGrowth.id' (E := ((Fin n → Fin n → ℂ) × ℝ × ℝ × ℝ) × Point n))
  obtain ⟨γ, q⟩ := temperate_prod p
  obtain ⟨a, r⟩ := temperate_prod q
  obtain ⟨a', b⟩ := temperate_prod r
  obtain ⟨g, u⟩ := temperate_sq γ x
  exact ((temperate_step.comp (((HasTemperateGrowth.const 2).fun_sub (a.fun_mul g)).fun_sub (a'.fun_mul u))).fun_mul
    (temperate_step.comp ((b.fun_mul u).fun_sub (.const 1))) :)

theorem bump_rescale (γ a a' b c d) (x : Point n) : bump (γ, a, a', b) (rescale c d x) = bump (γ, a, a' * ‖c * d‖ ^ 2, b * ‖c * d‖ ^ 2) x := by
  simp only [bump, translate_rescale, sqU_rescale, mul_assoc]; rfl

theorem norm_dot {v w : Fin n → ℂ} {a b} (p : ∀ i, ‖v i‖ ≤ a) (q : ∀ i, ‖w i‖ ≤ b) : ‖v ⬝ᵥ w‖ ≤ n * (a * b) := by
  simpa using! norm_sum_le_of_le univ fun i _ => norm_mul_le_of_le (p i) (q i)

structure IsCutoff (Γ : Subgroup (SpecialLinearGroup (Fin n) ℂ)) (C : ℕ) (T : ℝ) (χ : Point n → ℝ) : Prop where
  phase_invariant : IsUnitScalingInvariant χ
  invariant : ∀ γ ∈ Γ, ∀ x, χ (translate γ.1 x) = χ x
  smooth : ∀ x, detAt x ≠ 0 → ContDiffAt ℝ ∞ χ x ∧ (x.2.1 = 0 ∨ x.2.2 = 0 → χ =ᶠ[𝓝 x] 0)
  one : ∀ x, Bounds T x → χ =ᶠ[𝓝 x] 1
  support : ∃ a, ∃ b > 0, ∀ x, χ x ≠ 0 → ∃ γ ∈ Γ, sqG (translate γ.1 x) + sqU (translate γ.1 x) ≤ a ∧ b ≤ sqU (translate γ.1 x)
  two : ∀ R ≥ T, ∀ x, Bounds R x → Two (χ ∘ rescale 1 ‖x.2.2‖) (rescale 1 (‖x.2.2‖ : ℂ)⁻¹ x) (R ^ C)

set_option maxHeartbeats 800000 in
theorem exists_cutoff {Γ : Subgroup (SpecialLinearGroup (Fin n) ℂ)}
    (count : ∃ N : ℕ, ∀ B ≥ (2 : ℝ), ∃ s : Finset Γ, #s ≤ B ^ N ∧ ∀ γ : Γ, (∀ i k, ‖γ.1.1 i k‖ ≤ B) → γ ∈ s) : ∃ C, ∀ T ≥ 2, ∃ χ, IsCutoff Γ C T χ := by
  obtain ⟨N, count⟩ := count
  obtain ⟨k, C, hC, term⟩ := exists_two (temperate_bump (n := n))
  obtain ⟨j, D, hD, outer⟩ := temperate_step.norm_iteratedFDeriv_le_uniform 2
  let A (T : ℝ) : ℝ := n * (n * T ^ 2) + n * T ^ 2 * (n * T ^ 2) + 1
  let B (R : ℝ) : ℝ := n * ((R + 1) * (1 + 2 * A R)) + 2
  let Λ (R : ℝ) : ℝ := 3 * (R * (n * (n.factorial * B R ^ n))) ^ 2
  let S (R : ℝ) : ℝ := B R ^ N * (C * (1 + (B R + R ^ 2 + Λ R)) ^ k) + 1
  obtain ⟨e, pow⟩ := exists_pow (f := fun R => 2 * (D * (1 + S R) ^ j) * S R ^ 2) (by simp only [S, Λ, B, A]; fun_prop)
  refine ⟨e, fun T t => ?_⟩
  have a : 1 ≤ A T := le_add_of_nonneg_left (by positivity)
  let b := 3 / (T⁻¹ * Real.exp (-T)) ^ 2
  let φ (γ : Γ) := bump (of.symm γ.1.1, (A T)⁻¹, (A T)⁻¹, b)
  have sm (p) : ContDiff ℝ ∞ (bump (n := n) p) := temperate_bump.1.comp (contDiff_const.prodMk contDiff_id)
  have supp {γ x} (h : φ γ x ≠ 0) : sqG (translate γ.1.1 x) + sqU (translate γ.1.1 x) ≤ 2 * A T ∧ b⁻¹ ≤ sqU (translate γ.1.1 x) := by
    have p := pos_of_step (left_ne_zero_of_mul h); have q := pos_of_step (right_ne_zero_of_mul h)
    simp only [Equiv.apply_symm_apply] at p q
    exact ⟨(inv_mul_le_iff₀' (by positivity)).1 (by linarith), (inv_le_iff_one_le_mul₀' (by positivity)).2 (by linarith)⟩
  have fin {x : Point n} {R} (l : T ≤ R) (ne : detAt x ≠ 0) (inv : ∀ i k, ‖(of x.1)⁻¹ i k‖ ≤ R) :
      ∃ s : Finset Γ, #s ≤ B R ^ N ∧ (∀ γ ∈ s, ∀ i k, ‖γ.1.1 i k‖ ≤ B R) ∧ ∀ᶠ y in 𝓝 x, support (φ · y) ⊆ s := by
    classical
    have : 0 ≤ R := by linarith
    obtain ⟨s, card, mem⟩ := count (B R) (le_add_of_nonneg_left (by positivity))
    have c : ContinuousAt (fun y : Point n => (of y.1)⁻¹) x :=
      (continuousAt_matrix_inv (of x.1) (Ring.inverse_eq_inv' (G₀ := ℂ) ▸ continuousAt_inv₀ ne)).comp (f := fun y : Point n => of y.1) continuousAt_fst
    refine ⟨{γ ∈ s | ∀ i k, ‖γ.1.1 i k‖ ≤ B R}, le_trans (mod_cast card_filter_le ..) card, fun _ m => (mem_filter.1 m).2, ?_⟩
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k =>
      (continuousAt_pi.1 (continuousAt_pi.1 c i) k).norm.tendsto.eventually_le_const ((inv i k).trans_lt (lt_add_one R)),
      Newton.contDiff_detAt.continuous.continuousAt.eventually_ne ne] with y le det γ ne
    have r (i k) : ‖γ.1.1 i k‖ ≤ B R := by
      have : A T ≤ A R := by simp only [A]; gcongr
      rw [← nonsing_inv_mul_cancel_left (of y.1) γ.1.1 det.isUnit]
      exact (norm_dot (le i) (b := 1 + 2 * A R) fun j => ((norm_le_pi_norm _ k).trans (le_sqG (translate γ.1.1 y) j)).trans
        (by linarith [(supp ne).1, sqU_nonneg (translate γ.1.1 y)])).trans (le_add_of_nonneg_right zero_le_two)
    exact mem_filter.2 ⟨mem γ r, r⟩
  have eq {x s} (h : ∀ᶠ y in 𝓝 x, support (φ · y) ⊆ (s : Finset Γ)) : (fun y => θ (∑ᶠ γ, φ γ y)) =ᶠ[𝓝 x] fun y => θ (∑ γ ∈ s, φ γ y) :=
    h.mono fun _ h => congrArg _ (finsum_eq_sum_of_support_subset _ h)
  refine ⟨fun y => θ (∑ᶠ γ, φ γ y), fun c d e x => by simp only [φ, bump_rescale, e, one_pow, mul_one], fun γ m x => congrArg _ ?_, fun x ne => ?_,
    fun x h => ?_, ⟨2 * A T, b⁻¹, by positivity, fun x ne => ?_⟩, fun R l x h => ?_⟩
  · rw [← finsum_comp_equiv (.mulLeft (⟨γ, m⟩ : Γ)) (f := (φ · x))]; simp [φ, bump, translate]
  · obtain ⟨R, l, inv⟩ := ((eventually_ge_atTop T).and (eventually_all.2 fun i => eventually_all.2 fun k => eventually_ge_atTop ‖(of x.1)⁻¹ i k‖)).exists
    obtain ⟨s, -, -, h⟩ := fin l ne inv
    refine ⟨(temperate_step.1.comp (.sum fun _ _ => sm _)).contDiffAt.congr_of_eventuallyEq (eq h), fun z => (eq h).trans ?_⟩
    filter_upwards [s.eventually_all.2 fun γ _ => ((continuous_sq γ.1.1).2.tendsto x).eventually_lt_const (u := b⁻¹)
      (lt_of_eq_of_lt (b := 0) (by rcases z with z | z <;> simp [sqU, translate, z, sqLen]) (by positivity))] with y lt
    rw [sum_eq_zero fun γ m => not_not.1 fun ne => (lt γ m).not_ge (supp ne).2]; simp
  · obtain ⟨s, -, -, sub⟩ := fin le_rfl h.det h.inv
    have r := h.norm
    simp only [norm_prod_le_iff] at r
    have u : sqG x + sqU x < A T := (add_le_add (by simpa using! sum_le_sum (s := univ) fun i _ => sqLen_le ((norm_le_pi_norm _ i).trans r.1))
      (mul_le_mul (sqLen_le r.2.1) (sqLen_le r.2.2) (sqLen_nonneg _) (by positivity))).trans_lt (lt_add_one _)
    have v : 2 < b * sqU x := by
      have : 0 ≤ b := by positivity
      grw [← le_sqU, ← h.p, ← h.α, div_mul_cancel₀ _ (by positivity)]; norm_num
    obtain ⟨c, d⟩ : Continuous (sqG (n := n)) ∧ Continuous (sqU (n := n)) := by simpa [translate] using continuous_sq (n := n) 1
    filter_upwards [sub, ((c.add d).tendsto x).eventually_le_const u, ((d.tendsto x).const_mul b).eventually_const_le v] with y sub u v
    refine Real.smoothTransition.one_of_one_le (le_trans (le_of_eq ?_) (single_le_finsum 1 (s.finite_toSet.subset sub) fun _ =>
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)))
    have : (A T)⁻¹ * (sqG y + sqU y) ≤ 1 := inv_mul_le_one_of_le₀ u (by positivity)
    simp only [φ, bump, Equiv.apply_symm_apply, show translate (1 : Γ).1.1 y = y by simp [translate]]
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · obtain ⟨γ, ne⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero (pos_of_step ne).ne')
    exact ⟨γ, γ.2, supp ne⟩
  obtain ⟨s, card, size, sub⟩ := fin l h.det h.inv
  have two := h.two
  have pos : 0 < ‖x.2.2‖ := (Real.exp_pos _).trans_le h.α
  have r := h.norm
  simp only [norm_prod_le_iff] at r
  set z := rescale 1 (‖x.2.2‖ : ℂ)⁻¹ x
  have unit : ‖z.2.2‖ = 1 := by simp [z, rescale, norm_smul, pos.ne']
  have hB : 2 ≤ B R := le_add_of_nonneg_left (by positivity)
  have hΛ : 0 ≤ Λ R := by positivity
  have each (γ) (m : γ ∈ s) : Two (fun y => φ γ (rescale 1 ‖x.2.2‖ y)) z (C * (1 + (B R + R ^ 2 + Λ R)) ^ k) := by
    have i : ‖(A T)⁻¹‖ ≤ 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ a
    refine (term (of.symm γ.1.1, (A T)⁻¹, (A T)⁻¹ * ‖x.2.2‖ ^ 2, min (b * ‖x.2.2‖ ^ 2) (Λ R)) z _ ?_ ?_).congr ?_
    · simp only [norm_prod_le_iff]
      refine ⟨((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => (pi_norm_le_iff_of_nonneg (by linarith)).2 (size γ m i)).trans (by nlinarith), by nlinarith, ?_, ?_⟩
      · grw [norm_mul, i, norm_pow, norm_norm, r.2.2]; linarith
      · grw [Real.norm_of_nonneg (by positivity), min_le_right]; nlinarith
    · refine le_trans (b := R) ?_ (by nlinarith)
      simp only [norm_prod_le_iff, unit]
      exact ⟨r.1, by simpa [z, rescale] using r.2.1, by linarith⟩
    simp only [φ, bump_rescale, one_mul, Complex.norm_real, norm_norm, uncurry]
    rcases le_total (b * ‖x.2.2‖ ^ 2) (Λ R) with le | le
    · rw [min_eq_left le]
    have p : 1 ≤ R * ‖z.2.1‖ := by simpa [z, rescale] using (inv_le_iff_one_le_mul₀' (by positivity)).1 h.p
    have q : 1 ≤ n * (‖z.2.2 ᵥ* γ.1.1‖ * (n.factorial * B R ^ n)) := by
      refine unit.ge.trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
      rw [show z.2.2 k = ((z.2.2 ᵥ* γ.1.1) ᵥ* γ.1.1.adjugate) k by simp [mul_adjugate]]
      refine norm_dot (norm_le_pi_norm _) fun i => ?_
      rw [adjugate_apply]
      refine (det_le (A := γ.1.1.updateRow k (Pi.single i 1)) (abv := IsAbsoluteValue.toAbsoluteValue norm) (x := B R) fun a b => ?_).trans (by simp)
      show ‖γ.1.1.updateRow k (Pi.single i 1) a b‖ ≤ _
      rw [updateRow_apply, Pi.single_apply]
      split_ifs <;> first | exact size γ m a b | (simp only [norm_one, norm_zero]; linarith)
    have big : 2 < Λ R * sqU (translate γ.1.1 z) := by
      grw [← le_sqU]
      simp only [Λ, translate]
      linarith [one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le p q)]
    filter_upwards [(((continuous_sq γ.1.1).2.tendsto z).const_mul _).eventually_const_le big] with y big
    simp only [bump, min_eq_right le, Equiv.apply_symm_apply]
    rw [Real.smoothTransition.one_of_one_le (x := _ - 1) (by nlinarith [sqU_nonneg (translate γ.1.1 y)]),
      Real.smoothTransition.one_of_one_le (x := _ - 1) (by linarith)]
  have sm (γ) : ContDiff ℝ ∞ fun y => φ γ (rescale 1 ‖x.2.2‖ y) := by simp only [φ, bump_rescale]; exact sm _
  have sum : Two (fun y => ∑ γ ∈ s, φ γ (rescale 1 ‖x.2.2‖ y)) z (S R) := fun i l => by
    rw [iteratedFDeriv_sum fun γ _ => (sm γ).of_le (mod_cast le_top), Finset.sum_apply]
    grw [norm_sum_le_of_le s fun γ m => each γ m i l, sum_const, nsmul_eq_mul, card]
    exact (lt_add_one _).le
  have hS : 1 ≤ S R := le_add_of_nonneg_left (by positivity)
  refine Two.congr (f := θ ∘ fun y => ∑ γ ∈ s, φ γ (rescale 1 ‖x.2.2‖ y)) (fun i l => ?_) ((eq sub).comp_tendsto
    (Continuous.tendsto' (by unfold rescale; fun_prop) z x (by simp [z, rescale, smul_smul, -Complex.coe_smul, pos.ne'])))
  refine (norm_iteratedFDeriv_comp_le temperate_step.1 (.sum fun γ _ => sm γ) (mod_cast le_top) z (C := D * (1 + S R) ^ j) (D := S R)
    (fun i m => (outer i (m.trans l) _).trans (by gcongr; simpa using sum 0 (by simp))) fun i p m =>
      (sum i (m.trans l)).trans (le_self_pow₀ hS (by omega))).trans (le_trans ?_ (pow R two))
  gcongr ?_ * _ * S R ^ ?_
  exact_mod_cast Nat.factorial_le l

end FormsAsCovers.Infinity.Norm
