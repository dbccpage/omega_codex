import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Support
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.ProjectedExtension

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Matrix Topology Metric
open Capelli (Mat Weights leftDer)
open Thom (Bdd Bdd₀)
open scoped MatrixGroups ContDiff

variable {n N : ℕ} {ht : Mat n → ℝ}

def invertibles (n : ℕ) : Set (Mat n) := {g | (Matrix.of g).det ≠ 0}

def times (h g : Mat n) : Mat n := fun i k => ∑ j, h i j * g j k

lemma of_times (h g : Mat n) : Matrix.of (times h g) = .of h * .of g := rfl

structure IsModerate (N : ℕ) (ht : Mat n → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ ht g
  le : ∃ C : ℝ, ∀ h ∈ invertibles n, ∀ g ∈ invertibles n, ht (times h g) ≤ C * (1 + ‖h‖ + ‖(Matrix.of h).det‖⁻¹) ^ N * ht g

lemma isModerate_one : IsModerate 0 fun _ : Mat n => 1 := ⟨fun _ => zero_le_one, 1, by simp⟩

namespace IsModerate

variable (m : IsModerate N ht)
include m

lemma compact {L : Set (Mat n)} (c : IsCompact L) (s : L ⊆ invertibles n) :
    ∃ C ≥ 0, ∀ h ∈ L, ∀ g ∈ invertibles n, ht (times h g) ≤ C * ht g := by
  obtain ⟨C, l⟩ := m.le
  have d : Continuous fun h : Mat n => (Matrix.of h).det := continuous_id.matrix_det
  obtain ⟨D, d⟩ := c.bddAbove_image (f := fun h : Mat n => C * (1 + ‖h‖ + ‖(Matrix.of h).det‖⁻¹) ^ N)
    (continuousOn_const.mul (.pow (.add (by fun_prop) (d.norm.continuousOn.inv₀ fun h k => norm_ne_zero_iff.2 (s k))) N))
  exact ⟨|D|, abs_nonneg _, fun h k g i => (l h (s k) g i).trans
    (mul_le_mul_of_nonneg_right ((d ⟨h, k, rfl⟩).trans (le_abs_self D)) (m.nonneg g))⟩

theorem isWeight : IsWeight N fun x : Point n => ht x.1 := by
  obtain ⟨C, l⟩ := m.le
  refine ⟨fun x => m.nonneg _, fun _ => ⟨|C| * (3 + 2 * n) ^ N, fun v x hx _ => ?_⟩⟩
  let h : Mat n := fun i j => (1 + nil v x.2.1) i j
  have e : (shift v x).1 = times h x.1 := shift_g v x
  have d : (Matrix.of h).det = 1 := (mul_eq_right₀ hx.2).1 (by
    conv_rhs => rw [← detAt_shift v x, detAt, e, of_times, det_mul]
    rfl)
  have b : ‖h‖ ≤ 1 + 2 * n * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      norm_add_le_of_le (by rw [Matrix.one_apply]; split_ifs <;> simp) (norm_mul_proj x.2.1 v .inl i j)
  have := m.nonneg x.1
  rw [e, mul_assoc |C|, ← mul_pow]
  refine (l h (by simp [invertibles, d]) _ hx.2).trans ?_
  gcongr
  · exact le_abs_self C
  · simp only [d, norm_one, inv_one]; nlinarith [norm_nonneg v, n.cast_nonneg (α := ℝ)]

theorem locally {x : Point n} (hx : x ∈ dom n) : ∃ C, ∀ᶠ y : Point n in 𝓝 x, ht y.1 ≤ C := by
  let q (y : Point n) : Mat n := times y.1 fun i j => (Matrix.of x.1)⁻¹ i j
  have e (y) : Matrix.of (q y) = .of y.1 * (Matrix.of x.1)⁻¹ := rfl
  obtain ⟨L, l, s, c⟩ := local_compact_nhds (Capelli.isOpen_det.mem_nhds (x := q x) (by simp [e, mul_inv hx]))
  obtain ⟨C, _, c⟩ := m.compact c s
  refine ⟨C * ht x.1, ?_⟩
  filter_upwards [(show Continuous q by unfold q times; fun_prop).continuousAt l] with y k
  convert c _ k _ hx.2
  exact Matrix.of.injective (by rw [of_times, e, mul_assoc, inv_mul hx, mul_one])

theorem bounded [NeZero n] {ι : Type} {W : ι → Forms n} {r} (s : ∀ i, W i ∈ within n r) {B} (o : B ∈ ops n)
    (b : Thom.Bdd₀ (dom n) (fun a : ι × SL(n, ℂ) => ht fun i j => a.2 i j) fun a => ⇑(B (right a.2 (W a.1)))) (M : ℝ) :
    ∃ C : ℝ, ∀ i, ∀ x ∈ dom n, size x ≤ M → ‖B (W i) x ∅‖ ≤ C * ht x.1 := by
  have c (E : Type) [NormedAddCommGroup E] [ProperSpace E] : ∃ K : Set E, IsCompact K ∧ 0 ∉ K ∧
      ∀ z ≠ 0, ‖z‖ ≤ M → ‖z‖⁻¹ ≤ M → z ∈ K :=
    ⟨closedBall 0 M ∩ {z | 1 ≤ M * ‖z‖}, (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop)),
      by simp, fun z h a b => ⟨by simpa, (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h)).1 b⟩⟩
  obtain ⟨K₁, c₁, z₁, m₁⟩ := c ℂ; obtain ⟨K₂, c₂, z₂, m₂⟩ := c (Fin n → ℂ)
  let g (d : ℂ) : Mat n := fun i j => diagonal (fun i : Fin n => if i = 0 then d else 1) i j
  have og (d) : Matrix.of (g d) = diagonal fun i : Fin n => if i = 0 then d else 1 := rfl
  have dg (d) : (Matrix.of (g d)).det = d := by simp [og]
  have cg : Continuous g := Continuous.matrix_diagonal (continuous_pi fun i => by split_ifs <;> fun_prop)
  let f (z : ℂ × (Fin n → ℂ) × (Fin n → ℂ)) : Point n := (g z.1, z.2.1, fun k => ∑ j, z.2.2 j * g z.1 j k)
  obtain ⟨C, p, c⟩ := b.le (f '' K₁ ×ˢ K₂ ×ˢ closedBall 0 (M * (|r| * (1 + M))))
    ((c₁.prod (c₂.prod (isCompact_closedBall _ _))).image (by fun_prop)) (by
      rintro _ ⟨z, h, rfl⟩; exact ⟨ne_of_mem_of_not_mem h.2.1 z₂, (dg _).trans_ne (ne_of_mem_of_not_mem h.1 z₁)⟩)
  obtain ⟨D, q, d⟩ := m.compact (L := (fun d => g d⁻¹) '' K₁)
    (c₁.image_of_continuousOn (cg.comp_continuousOn (continuousOn_id.inv₀ fun _ h => ne_of_mem_of_not_mem h z₁)))
    (by rintro _ ⟨z, h, rfl⟩; exact (dg _).trans_ne (inv_ne_zero (ne_of_mem_of_not_mem h z₁)))
  refine ⟨C * D, fun i x hx l => ?_⟩
  have := m.nonneg x.1
  rcases lt_or_ge (r * (1 + ‖yAt x‖)) (rho x) with h | h
  · rw [diffOps_within (ops_le o) _ (s i) x hx h]; simp only [Pi.zero_apply, norm_zero]; positivity
  have n₁ := norm_nonneg x.2.1; have n₂ := norm_nonneg (detAt x); have n₃ := norm_nonneg (yAt x)
  have n₄ := inv_nonneg.2 n₁; have n₅ := inv_nonneg.2 n₂
  unfold size at l
  have k₁ := m₁ _ hx.2 (by linarith) (by linarith)
  have k₃ : ‖fun j => βC j x‖ ≤ M * (|r| * (1 + M)) := by
    have M0 : 0 ≤ M := by linarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have : ‖βC j x • x.2.1‖ ≤ rho x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
      simpa [mul_comm] using norm_le_pi_norm (fun a : Fin n × Fin n => x.2.1 a.1 * βC a.2 x) (a, j)
    rw [norm_smul, ← le_inv_mul_iff₀' (norm_pos_iff.2 hx.1)] at this
    refine this.trans (mul_le_mul (by linarith) (h.trans ?_) (norm_nonneg _) M0)
    gcongr; exacts [le_abs_self r, by linarith]
  let γ : SL(n, ℂ) := ⟨.of (g (detAt x)⁻¹) * .of x.1, by rw [det_mul, dg]; exact inv_mul_cancel₀ hx.2⟩
  have e : Matrix.of (g (detAt x)) * γ.1 = .of x.1 := by
    simp only [γ, ← mul_assoc, og, diagonal_mul_diagonal]; simp +contextual [hx.2]
  have t : rightAt γ (f (detAt x, x.2.1, fun j => βC j x)) = x := Prod.ext e (Prod.ext rfl (by
    show (fun j => βC j x) ᵥ* Matrix.of (g (detAt x)) ᵥ* γ.1 = _
    rw [vecMul_vecMul, e]; exact funext (sum_βC_mul hx)))
  have := c (i, γ) _ ⟨(detAt x, x.2.1, fun j => βC j x), ⟨k₁, m₂ _ hx.1 (by linarith) (by linarith), mem_closedBall_zero_iff.2 k₃⟩, rfl⟩
  simp only [abs_of_nonneg (m.nonneg _)] at this
  rw [← Module.End.mul_apply, ← (right_ops γ o).eq, Module.End.mul_apply] at this
  have u := (norm_le_pi_norm _ ∅).trans this
  rw [right_empty, t] at u
  rw [mul_assoc]; exact u.trans (mul_le_mul_of_nonneg_left (d _ ⟨_, k₁, rfl⟩ x.1 hx.2) p)

theorem tame [NeZero n] {ι : Type} {W : ι → Forms n} {r} (s : ∀ i, W i ∈ within n r)
    (b : Bdd (dom n) (fun a : ι × SL(n, ℂ) => ht fun i j => a.2 i j) fun a => ⇑(right a.2 (W a.1))) :
    W ∈ tame (fun x : Point n => ht x.1) ι :=
  fun _ o => m.bounded s o (Capelli.bdd_local (ops_le_local o) b).base

end IsModerate

def BoundedBy (ht : Mat n → ℝ) (f : Weights n) : Prop := ∀ l : List (Bool × Fin n × Fin n),
  ∃ C : ℝ, ∀ g ∈ invertibles n, ‖(l.map fun a => leftDer a.1 a.2.1 a.2.2).prod f g‖ ≤ C * ht g

theorem BoundedBy.bdd {f : Weights n} (b : BoundedBy ht f) (m : IsModerate N ht) :
    Bdd (invertibles n) (fun γ : SL(n, ℂ) => ht fun i j => γ i j) fun γ g => f (times g fun i j => γ i j) := by
  have mem {g : Mat n} (h : g ∈ invertibles n) (γ : SL(n, ℂ)) : (times g fun i j => γ i j) ∈ invertibles n := by
    show (Matrix.of g * γ.1).det ≠ 0; simpa [invertibles] using h
  have sm (γ : Mat n) : ContDiff ℝ ∞ fun g => times g γ := by unfold times; fun_prop
  have base {f : Weights n} (b : BoundedBy ht f) :
      Bdd₀ (invertibles n) (fun γ : SL(n, ℂ) => ht fun i j => γ i j) fun γ g => f (times g fun i j => γ i j) := by
    refine ⟨Capelli.isOpen_det, fun γ g h => ContDiffAt.comp (g := f) g (f.smooth (mem h γ)) (sm _).contDiffAt, fun L c s => ?_⟩
    obtain ⟨C, l⟩ := b []; obtain ⟨D, p, d⟩ := m.compact c s
    refine ⟨|C| * D, by positivity, fun γ g h => (l _ (mem (s h) γ)).trans ?_⟩
    rw [abs_of_nonneg (m.nonneg _), mul_assoc]
    exact mul_le_mul (le_abs_self C) (d g h _ (γ.2.trans_ne one_ne_zero)) (m.nonneg _) (abs_nonneg _)
  intro k
  induction k generalizing f with
  | zero => exact base b
  | succ k i =>
    refine ⟨base b, fun v => ?_⟩
    let c (a : Fin n × Fin n) (g : Mat n) : ℂ := ∑ l, v a.1 l * (Matrix.of g)⁻¹ l a.2
    have s (e a) (g) (h : g ∈ invertibles n) : ContDiffAt ℝ ∞ (fun g => tw e (c a g)) g :=
      (contDiff_tw e).contDiffAt.comp g (.sum fun l _ => contDiffAt_const.mul (ContDiffAt.comp (g := invEntryCoef l a.2)
        (f := fun g : Mat n => ((g, 1, 0) : Point n)) g ((invEntryCoef l a.2).smooth _ ⟨fun z => one_ne_zero (congrFun z l), h⟩) (by fun_prop)))
    refine (Thom.BoundedUpToOrder.sum Capelli.isOpen_det univ fun (a : Bool × Fin n × Fin n) _ => .bilin (.mul ℝ ℂ)
      (Bdd.const Capelli.isOpen_det (s a.1 a.2) k) (i (f := leftDer a.1 a.2.1 a.2.2 f) fun l => by simpa using b (l ++ [a]))).congr
      fun γ g h => ?_
    have u := mem h γ
    beta_reduce
    generalize (fun i j => γ i j) = y at u ⊢
    have d := f.diff u
    have e : times v y = ∑ a, c a g • Capelli.leftField a.1 a.2 (times g y) := by
      have : Matrix.of v * .of y = Matrix.of v * (Matrix.of g)⁻¹ * .of (times g y) := by
        rw [of_times, mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h)]
      ext a l
      refine congr($this a l).trans ?_
      simp [Fintype.sum_prod_type, Capelli.leftField, Matrix.mul_apply, c]
    rw [fderiv_line (F := fun g => f (times g y)) (v := v) (w := times v y) (d.comp g ((sm y).differentiable (by simp) g)) d fun t => by
      congr 1; ext; simp [times, add_mul, sum_add_distrib, mul_sum, mul_assoc], fderiv_eq_wirtinger_add, e, Fintype.sum_prod_type (α₁ := Bool)]
    simp [wirtinger_sum_right, wirtinger_smul_right, Capelli.leftDer_apply u, add_comm]

theorem extend_within {W : Forms n} {r} (w : W ∈ within n r) {b : ℂ} (z : b ≠ 0) : Capelli.extend b W ∈ within n (|r| + 1) := by
  refine fun x hx h => Capelli.extend_support hx (w _ (Capelli.retract_mem hx z) ?_)
  have u (i) : ‖(len x.2.1 : ℂ)⁻¹ * x.2.1 i‖ ≤ 1 := by
    have l := (len_pos hx.1).le
    simpa [abs_of_nonneg l] using inv_mul_le_one_of_le₀ (norm_le_len x.2.1 i) l
  have : rho x ≤ rho (Capelli.retract b x) + ‖yAt x‖ := by
    refine (norm_le_insert' _ _).trans (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_))
    refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_mul_le_of_le (le_refl ‖yAt x‖)
      (norm_mul_le_of_le (u a.1) ((Complex.norm_conj _).trans_le (u a.2)))).trans (by simp))
    simp only [Pi.sub_apply, Capelli.βC_retract hx z, Capelli.qC_apply, map_mul, map_inv₀, Complex.conj_ofReal,
      show (Capelli.retract b x).2.1 = x.2.1 from rfl]
    ring
  rw [Capelli.yAt_retract hx z, norm_zero]
  nlinarith [le_abs_self r, mul_nonneg (abs_nonneg r) (norm_nonneg (yAt x))]

end FormsAsCovers.Infinity.Newton
