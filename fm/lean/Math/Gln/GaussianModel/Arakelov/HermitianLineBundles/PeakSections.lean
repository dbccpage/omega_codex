import Gln.GaussianModel.Arakelov.HermitianLineBundles.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace Arakelov
open MvPolynomial Filter Finset Real Topology ComplexConjugate

namespace Analysis
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {T : Set F} {A B A' B' : ℝ} {f : E → F} {g : F → G}

def Tame (S : Set E) (A B : ℝ) (f : E → F) : Prop :=
  ∀ x ∈ S, ∃ l : E →L[ℝ] F, ‖l‖ ≤ A ∧ ∀ v ∈ S, ‖f v - f x‖ ≤ A * ‖v - x‖ ∧ ‖f v - f x - l (v - x)‖ ≤ B * ‖v - x‖ ^ 2

theorem Tame.mono (h : Tame S A B f) (a : A ≤ A') (b : B ≤ B') : Tame S A' B' f := by unfold Tame at *; grw [← a, ← b]; exact h

theorem Tame.comp (k : Tame T A' B' g) (h : Tame S A B f) (m : S.MapsTo f T) (pos : 0 ≤ B') : Tame S (A' * A) (B' * A ^ 2 + A' * B) (g ∘ f) := fun x i => by
  obtain ⟨l, a, h⟩ := h x i
  obtain ⟨l', b, k⟩ := k _ (m i)
  have := (norm_nonneg _).trans b
  refine ⟨l'.comp l, by grw [l'.opNorm_comp_le, b, a], fun v j => ⟨(k _ (m j)).1.trans (by grw [(h v j).1, mul_assoc]), ?_⟩⟩
  rw [show _ - l'.comp l (v - x) = g (f v) - g (f x) - l' (f v - f x) + l' (f v - f x - l (v - x)) by simp]
  grw [norm_add_le, (k _ (m j)).2, l'.le_opNorm, b, (h v j).1, (h v j).2]; exact le_of_eq (by ring)

theorem Tame.smul (h : Tame S A B f) (c : ℝ) : Tame S (|c| * A) (|c| * B) (c • f) := fun x i => (h x i).imp' (c • ·) fun l ⟨a, h⟩ =>
  ⟨by grw [norm_smul, a]; rfl, fun v j => by simp only [Pi.smul_apply, smul_apply, ← smul_sub, norm_smul]; grw [(h v j).1, (h v j).2]; simp [mul_assoc]⟩

theorem tame_of_convex (c : Convex ℝ S) (d : ∀ x ∈ S, DifferentiableAt ℝ f x) (a : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ A) (pos : 0 ≤ B)
    (b : ∀ x ∈ S, ∀ v ∈ S, ‖fderiv ℝ f v - fderiv ℝ f x‖ ≤ B * ‖v - x‖) {x v} (i : x ∈ S) (j : v ∈ S) :
    ‖f v - f x‖ ≤ A * ‖v - x‖ ∧ ‖f v - f x - fderiv ℝ f x (v - x)‖ ≤ B * ‖v - x‖ ^ 2 :=
  ⟨c.norm_image_sub_le_of_norm_fderiv_le d a i j, ((c.inter (convex_closedBall x ‖v - x‖)).norm_image_sub_le_of_norm_fderiv_le' (C := B * ‖v - x‖) (fun y m => d y m.1)
    (fun y m => by grw [b x i y m.1, mem_closedBall_iff_norm.1 m.2]) ⟨i, by simp⟩ ⟨j, by simp [dist_eq_norm]⟩).trans_eq (by ring)⟩

theorem eventually_tame (c : IsCompact S) (h : ∀ x ∈ S, ContDiffAt ℝ 2 f x) : ∀ᶠ A in atTop, Tame S A A f := by
  let P (A : ℝ) (p : E × E) := ‖fderiv ℝ f p.1‖ ≤ A ∧ ‖f p.2 - f p.1‖ ≤ A * ‖p.2 - p.1‖ ∧ ‖f p.2 - f p.1 - fderiv ℝ f p.1 (p.2 - p.1)‖ ≤ A * ‖p.2 - p.1‖ ^ 2
  suffices ∀ᶠ A in atTop, ∀ p ∈ S ×ˢ S, P A p from this.mono fun A h x i => ⟨_, (h (x, x) ⟨i, i⟩).1, fun v j => (h (x, v) ⟨i, j⟩).2⟩
  refine eventually_prod_principal_iff.1 (Eventually.filter_mono (prod_mono_right _ principal_le_nhdsSet) (p := fun q : ℝ × _ => P q.1 q.2)
    ((c.prod c).mem_prod_nhdsSet_of_forall fun ⟨x, v⟩ ⟨i, j⟩ => ?_))
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) x := (h x i).fderiv_right le_rfl
  have le {g : E × E → ℝ} (h : ContinuousAt g (x, v)) : ∀ᶠ q : ℝ × _ in atTop ×ˢ 𝓝 (x, v), g q.2 ≤ q.1 :=
    ((eventually_ge_atTop _).prod_mk (h.eventually_le_const (lt_add_one _))).mono fun _ h => h.2.trans h.1
  have cd : ContinuousAt (fun p : E × E => fderiv ℝ f p.1) (x, v) := d.continuousAt.fst'
  obtain rfl | n := eq_or_ne v x
  · obtain ⟨K, U, m, lip⟩ := d.exists_lipschitzOnWith
    obtain ⟨r, p, k⟩ := Metric.eventually_nhds_iff_ball.1 (((h v i).eventually (by simp)).and ((d.continuousAt.norm.eventually_le_const (lt_add_one _)).and m))
    filter_upwards [((eventually_ge_atTop (K : ℝ)).and (eventually_ge_atTop (‖fderiv ℝ f v‖ + 1))).prod_mk (prod_mem_nhds (Metric.ball_mem_nhds v p) (Metric.ball_mem_nhds v p))]
      with q ⟨⟨a, b⟩, i, j⟩
    exact ⟨(k _ i).2.1.trans b, tame_of_convex (convex_ball v r) (fun x i => (k x i).1.differentiableAt (by simp)) (fun x i => (k x i).2.1.trans b) (K.2.trans a)
      (fun x i y j => by grw [← a]; exact lip.norm_sub_le (k y j).2.2 (k x i).2.2) i j⟩
  have a : ContinuousAt (fun p : E × E => f p.2 - f p.1) (x, v) := (h v j).continuousAt.snd'.sub (h x i).continuousAt.fst'
  have b : ContinuousAt (fun p : E × E => p.2 - p.1) (x, v) := by fun_prop
  have p := norm_sub_pos_iff.2 n
  filter_upwards [le cd.norm, le (a.norm.div₀ b.norm p.ne'), le ((a.sub (cd.clm_apply b)).norm.div₀ (b.norm.pow 2) (pow_pos p 2).ne'),
    (b.norm.eventually_const_lt p).prod_inr _] with q a b c p using ⟨a, (div_le_iff₀ p).1 b, (div_le_iff₀ (pow_pos p 2)).1 c⟩

end Analysis

namespace Locus
open Analysis
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D : MetrisedLineBundle σ ι} {f : (σ → ℂ) → ℝ}

theorem positive_of_peaks (nonneg : 0 ≤ D.1) (c : Continuous fun v : Y.sphere => D.2 v) (h : ∀ x : Y.sphere, ∃ f, Y.Sec D f ∧ exp (D.2 x) ≤ ‖Y.ev x f‖) : Y.Positive D := by
  refine ⟨nonneg, fun ε p => ?_⟩
  choose f sec peak using h
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover (fun x => {v | exp (D.2 v.1 - ε) < ‖Y.ev v (f x)‖}) (fun _ => isOpen_lt (by fun_prop) (by fun_prop))
    fun x _ => Set.mem_iUnion.2 ⟨x, lt_of_lt_of_le (by simpa) (peak x)⟩
  exact ⟨1, one_pos, s, inferInstance, (f ·), IsBase.mono (D := D) (e := ε)
    ⟨fun _ => sec _, fun v => let ⟨x, m, l⟩ := Set.mem_iUnion₂.1 (@h v trivial); ⟨⟨x, m⟩, le_of_lt l⟩⟩ (by simp)⟩

variable (Y) in
def Invariant (f : (σ → ℂ) → ℝ) : Prop := ∀ v ∈ Y.sphere, ∀ t : ι → ℂ, (∀ i, ‖t i‖ = 1) → f (t ∘ Y.block * v) = f v

theorem turn_mem {v} (h : v ∈ Y.sphere) {t : ι → ℂ} (k : ∀ i, ‖t i‖ = 1) : t ∘ Y.block * v ∈ Y.sphere :=
  ⟨Y.smul_mem h.1 fun i e => by simpa [e] using k i, by simp [square_mul, k, h.2]⟩

variable (Y) in
def linear (y : σ → ℂ) (i : ι) : A := ∑ s with Y.block s = i, y s • Y.reduce (X s)

theorem linear_mem (y i) : Y.linear y i ∈ Y.deg (Pi.single i 1) := sum_mem fun s m => Submodule.smul_mem _ _ ((mem_filter.1 m).2 ▸ X_mem s)

theorem ev_linear (v y i) : Y.ev v (Y.linear y i) = ∑ s with Y.block s = i, y s * v.1 s := by simp [linear]

theorem positive_of_tame (inv : Y.Invariant f) (h : Tame Y.sphere 1 1 f) : Y.Positive (fun _ => 3, f) := by
  classical
  refine positive_of_peaks (fun _ => by simp) (LipschitzWith.mk_one fun v x : Y.sphere => (h x x.2).elim fun _ h => by
    simpa [Subtype.dist_eq, dist_eq_norm] using (h.2 v v.2).1).continuous fun x => ?_
  obtain ⟨l, norm, h⟩ := h x x.2
  obtain ⟨g, hg⟩ : ∃ g : σ → ℂ, ∀ v, l v = ∑ s, (g s * v s).re := ⟨fun s => ⟨l (Pi.single s 1), -l (Pi.single s .I)⟩, fun v => by
    nth_rw 1 [← univ_sum_single v]; rw [map_sum]; congr! with s
    rw [show (Pi.single s (v s) : σ → ℂ) = (v s).re • (Pi.single s 1 : σ → ℂ) + (v s).im • (Pi.single s .I : σ → ℂ) by ext t; by_cases t = s <;> simp [*]]; simp [mul_comm]⟩
  let M i := 3 - ∑ s with Y.block s = i, (g s * x.1 s).re
  have two i : 2 ≤ M i := by
    have := (le_abs_self _).trans (l.le_of_opNorm_le_of_le norm (x := fun s => if Y.block s = i then x.1 s else 0)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by split_ifs <;> simp [norm_le_one]))
    simp only [hg, mul_ite, apply_ite Complex.re, mul_zero, Complex.zero_re, ← sum_filter] at this
    simp only [M]; linarith
  let y s := g s + M (Y.block s) * conj (x.1 s)
  have re (v : Y.sphere) i : (Y.ev v (Y.linear y i)).re = 3 + ∑ s with Y.block s = i, (g s * (v.1 - x.1) s).re - M i / 2 * Y.square (v.1 - x.1) i := by
    have : (Y.ev v (Y.linear y i)).re = ∑ s with Y.block s = i, (g s * x.1 s).re + ∑ s with Y.block s = i, (g s * (v.1 - x.1) s).re +
        M i / 2 * (Y.square v i + Y.square x i - Y.square (v.1 - x.1) i) := by
      simp only [ev_linear, Complex.re_sum, square, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun s m => by simp [y, (mem_filter.1 m).2, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this, v.2.2, x.2.2]; simp only [M]; ring
  have val v : ‖Y.ev v ((exp (f x) : ℂ) • ∏ i, ((3⁻¹ : ℂ) • Y.linear y i) ^ 3)‖ = exp (f x) * ∏ i, (3⁻¹ * ‖Y.ev v (Y.linear y i)‖) ^ 3 := by simp
  refine ⟨_, ⟨Submodule.smul_mem _ _ ?_, fun v => (val v).trans_le ?_⟩, le_of_le_of_eq ?_ (val x).symm⟩
  · convert SetLike.prod_pow_mem_graded Y.deg _ _ (F := univ) (fun _ => 3) fun i _ => Submodule.smul_mem _ (3⁻¹ : ℂ) (linear_mem y i) using 2
    ext; simp [← mul_sum]
  · choose t one e using fun i => Complex.exists_norm_eq_mul_self (Y.ev v (Y.linear y i))
    let w : Y.sphere := ⟨_, turn_mem v.2 one⟩
    have le i : (3⁻¹ * ‖Y.ev v (Y.linear y i)‖) ^ 3 ≤ exp (∑ s with Y.block s = i, (g s * (w.1 - x.1) s).re - Y.square (w.1 - x.1) i) := by
      have k := re w i
      rw [show Y.ev w (Y.linear y i) = ‖Y.ev v (Y.linear y i)‖ by
        rw [e, ev_linear, ev_linear, mul_sum]; exact sum_congr rfl (by simp +contextual [w, mul_left_comm]), Complex.ofReal_re] at k
      grw [show 3⁻¹ * ‖Y.ev v (Y.linear y i)‖ ≤ exp (3⁻¹ * ‖Y.ev v (Y.linear y i)‖ - 1) by grw [← add_one_le_exp]; simp, ← exp_nat_mul, exp_le_exp, Nat.cast_ofNat]
      nlinarith [two i, Y.square_nonneg (w.1 - x.1) i]
    have sq : ‖w.1 - x.1‖ ^ 2 ≤ ∑ s, ‖(w.1 - x.1) s‖ ^ 2 := (le_sqrt (norm_nonneg _) (by positivity)).1 <| (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun s =>
      le_sqrt_of_sq_le (single_le_sum (f := (‖(w.1 - x.1) ·‖ ^ 2)) (by simp [sq_nonneg]) (mem_univ s))
    grw [le, ← exp_sum, ← exp_add, exp_le_exp]
    simp only [sum_sub_distrib, square, sum_fiberwise, ← hg]
    linarith [(abs_le.1 (h w w.2).2).1, show f w = f v from inv v v.2 t one]
  · grw [← Complex.re_le_norm]
    all_goals simp [re, square]

theorem Positive.unit : Y.Positive .unit :=
  ((positive_of_tame (f := 0) (Y := Y) (by simp [Invariant]) fun _ _ => ⟨0, by simp [sq_nonneg]⟩).smul (t := 3⁻¹) (by simp)).cast

end Locus
end Arakelov
