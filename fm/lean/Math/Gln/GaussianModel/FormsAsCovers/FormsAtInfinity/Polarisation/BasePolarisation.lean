import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.LocalConvexDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology
open FormsAsCovers.Infinity.Unit (slideMap periodMap)
open Norm (Size by₁)
open scoped ComplexConjugate Matrix RealInnerProductSpace

variable {n : ℕ} {x : Point n} {P : Type} [Divisors P]

def slopeY (x : Point n) : Period n → ℂ := Sum.elim (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) ((Matrix.of x.1)⁻¹ *ᵥ x.2.1)

def dy (x : Point n) : Bool → Idx n → ℂ
  | false => Sum.elim (slopeY x) 0
  | true => Sum.elim 0 fun a => conj (slopeY x a)

theorem yAt_eq_inv (x : Point n) : x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1 = yAt x := by simp [yAt, Matrix.inv_def, Matrix.smul_mulVec, detAt, div_eq_inv_mul]

theorem yAt_eq_inv' (x : Point n) : x.2.2 ᵥ* (Matrix.of x.1)⁻¹ ⬝ᵥ x.2.1 = yAt x := by rw [← Matrix.dotProduct_mulVec, yAt_eq_inv]

theorem isCovector_slopeY_dy (i e) : IsCovector x i (slopeY x) e (dy x e) := by
  have : euler x ⬝ᵥ slopeY x = 0 := by rw [euler, slopeY, sumElim_dotProduct_sumElim, neg_dotProduct, yAt_eq_inv, dotProduct_comm, yAt_eq_inv', add_neg_cancel]
  refine ⟨Norm.mem_horizontal.2 fun s => ?_, fun s j _ => by cases e <;> cases s <;> rfl⟩
  cases e <;> cases s
  exacts [this, by simp [dy, Newton.idx], by simp [dy, Newton.idx], by simpa [dy, Newton.idx, Newton.tw, dotProduct] using congrArg conj this]

theorem deriv_det_y (ne : detAt x ≠ 0) (a b : Vec n × Vec n) :
    HasLineDerivAt ℝ detAt (detAt x * slopeY x ⬝ᵥ Sum.elim b.1 b.2) x (periodMap n a + slideMap x b) ∧
    HasLineDerivAt ℝ yAt (slopeY x ⬝ᵥ Sum.elim a.1 a.2 - yAt x * slopeY x ⬝ᵥ Sum.elim b.1 b.2) x (periodMap n a + slideMap x b) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Matrix.vecMulVec b.1 x.2.2 + .vecMulVec x.2.1 b.2 := ⟨_, rfl⟩
  let X (s : ℝ) := x + s • (periodMap n a + slideMap x b)
  have g (s : ℝ) : Matrix.of (X s).1 = .of x.1 + (s : ℂ) • δ := by ext; simp [X, hδ, Unit.periodMap_apply, Unit.slideMap_apply, Matrix.vecMulVec_apply]
  have X0 : X 0 = x := by simp [X]
  have cX : Tendsto X (𝓝 0) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ X0
  have key {f : Point n → ℂ} {k : ℝ → ℂ} {c} (t : Tendsto k (𝓝 0) (𝓝 c)) (e : ∀ᶠ s in 𝓝 0, f (X s) = f x + s * k s) :
      HasLineDerivAt ℝ f c x (periodMap n a + slideMap x b) := hasLineDerivAt_iff_tendsto_slope_zero.2 <| (t.mono_left nhdsWithin_le_nhds).congr' <|
    eventually_nhdsWithin_iff.2 <| e.mono fun s e (z : s ≠ 0) => (eq_inv_smul_iff₀ z).2 (eq_sub_of_add_eq' e.symm)
  simp only [slopeY, sumElim_dotProduct_sumElim]
  constructor
  · refine key (k := fun s => detAt x * (((Matrix.of x.1)⁻¹ * δ).trace + (Matrix.det (1 + (.X : Polynomial ℂ) • ((Matrix.of x.1)⁻¹ * δ).map Polynomial.C)).divX.divX.eval ↑s * s))
      (Continuous.tendsto' (by fun_prop) _ _ ?_) (.of_forall fun s => ?_)
    · simp only [hδ, mul_add (_⁻¹), Matrix.trace_add, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm _ x.2.2, Matrix.dotProduct_mulVec]; simp
    rw [detAt, g, show Matrix.of x.1 + (s : ℂ) • δ = .of x.1 * (1 + (s : ℂ) • ((Matrix.of x.1)⁻¹ * δ)) by
      rw [mul_add, mul_one, Matrix.mul_smul, Matrix.mul_nonsing_inv_cancel_left (.of x.1) _ ne.isUnit], Matrix.det_mul, Matrix.det_one_add_smul, detAt]; ring
  have cπ : Tendsto (fun s => (Matrix.of (X s).1)⁻¹ *ᵥ (X s).2.1) (𝓝 0) (𝓝 ((Matrix.of x.1)⁻¹ *ᵥ x.2.1)) := by
    simp only [Matrix.inv_def, Matrix.smul_mulVec, Ring.inverse_eq_inv]
    exact ((continuous_det.continuousAt.inv₀ ne).smul ((Continuous.matrix_adjugate (A := fun x : Point n => .of x.1) continuous_fst).matrix_mulVec
      continuous_snd.fst).continuousAt).tendsto.comp cX
  refine key ((Continuous.tendsto' (f := fun v => x.2.2 ᵥ* (Matrix.of x.1)⁻¹ ⬝ᵥ (a.1 - δ *ᵥ v) + v ⬝ᵥ a.2) (by fun_prop) _ _ ?_).comp cπ)
    ((cX.eventually (continuous_det.continuousAt.eventually_ne ne)).mono fun s z => ?_)
  · simp only [hδ, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, yAt_eq_inv, yAt_eq_inv', smul_eq_mul,
      dotProduct_comm b.2]; ring
  have e : .of (X s).1 *ᵥ (Matrix.of (X s).1)⁻¹ *ᵥ (X s).2.1 = x.2.1 + (s : ℂ) • a.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (.of (X s).1) z.isUnit]; simp [X, Unit.periodMap_apply, Unit.slideMap_apply]
  rw [← yAt_eq_inv (X s), Function.comp, show (X s).2.2 = x.2.2 + (s : ℂ) • a.2 by simp [X, Unit.periodMap_apply, Unit.slideMap_apply]]
  generalize (Matrix.of (X s).1)⁻¹ *ᵥ (X s).2.1 = v at e
  have e := congrArg (x.2.2 ᵥ* (Matrix.of x.1)⁻¹ ⬝ᵥ ·) e
  simp only [g, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, yAt_eq_inv', smul_eq_mul,
    Matrix.dotProduct_mulVec _ (.of x.1), Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul (.of x.1) ne.isUnit, Matrix.vecMul_one, dotProduct_comm v] at e ⊢
  linear_combination e

def ratio (x : Point n) : ℝ := (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2))⁻¹

theorem contDiffAt_ratio (ne : detAt x ≠ 0) : ContDiffAt ℝ 2 ratio x := by
  have det {A : Point n → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, ContDiff ℝ 2 (A · i j)) : ContDiff ℝ 2 fun x => (A x).det := by
    simp only [Matrix.det_apply']; exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => h ..)
  have d : ContDiffAt ℝ 2 detAt x := (det fun _ _ => by simp only [Matrix.of_apply]; fun_prop).contDiffAt
  have adj (i j) : ContDiff ℝ 2 fun x : Point n => (Matrix.of x.1).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    exact det fun _ _ => by simp only [Matrix.updateRow_apply, Matrix.of_apply]; split_ifs <;> fun_prop
  have top : ContDiff ℝ 2 fun x : Point n => ∑ i, x.2.2 i * ∑ j, (Matrix.of x.1).adjugate i j * x.2.1 j :=
    .sum fun i _ => .mul (by fun_prop) (.sum fun j _ => (adj i j).mul (by fun_prop))
  have y : ContDiffAt ℝ 2 yAt x := top.contDiffAt.mul (d.inv ne)
  exact ((d.norm_sq ℝ).mul (contDiffAt_const.add (y.norm_sq ℝ))).inv (by positivity)

theorem fderiv_ratio (ne : detAt x ≠ 0) (a b : Vec n × Vec n) : fderiv ℝ ratio x (periodMap n a + slideMap x b) =
    -(⟪(1 : ℂ), slopeY x ⬝ᵥ Sum.elim b.1 b.2⟫ + ⟪yAt x, slopeY x ⬝ᵥ Sum.elim a.1 a.2⟫) / (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2) ^ 2 / 2) := by
  obtain ⟨d, y⟩ := deriv_det_y ne a b
  rw [(((contDiffAt_ratio ne).differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt _).unique
    (((HasDerivAt.norm_sq d).fun_mul ((HasDerivAt.norm_sq y).const_add 1)).fun_inv (by simp only [zero_smul, add_zero]; positivity))]
  have (u v : ℂ) : ⟪u, u * v⟫ = ‖u‖ ^ 2 * ⟪(1 : ℂ), v⟫ := by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [zero_smul, add_zero, inner_sub_right, this]; field_simp; ring

theorem Labels.eventually_base [NeZero n] (L : Labels n P) : ∃ y₀ > 0, ∃ C : ℕ, ∀ᶠ H in large P, ∀ K ≥ 2, ∀ x : Point n, x.2.1 ≠ 0 → x.2.2 ≠ 0 → detAt x ≠ 0 →
    ‖yAt x‖ ≤ y₀ → ‖detAt x‖⁻¹ ≤ K → ‖detAt x‖ ≤ K → ∀ e, Size (L.covectors H x) 1 (by₁ (dy x e) exteriorUnit) (K ^ C) := by
  obtain ⟨y₀, y0, flat⟩ := L.eventually_flat
  obtain ⟨u, unit, eu⟩ := L.mirror
  obtain ⟨S, su⟩ := (IsConvex.of_unit unit).exists_size
  obtain ⟨A, A0, square⟩ := L.exists_square
  have S0 := su.nonneg
  choose G cG sG eG using fun k : ℕ => square (S := S + 2 * (k + 2) ^ 2) (μ := 2 * (k + 2) ^ 2) (.of_unit unit) (.of_unit (neg_mem unit))
    (su.mono (le_add_of_nonneg_right (by positivity))) (su.neg.mono (le_add_of_nonneg_right (by positivity))) (by positivity) (by linarith)
  obtain ⟨C, hC⟩ := pol fun K => 4 * Fintype.card _root_.Unit * (K ^ 2 * (1 + y₀ ^ 2) ^ 2 * (2 * ((K + 3) ^ 2 * (A * (S + 2 * (K + 3) ^ 2) + 1)) * (2 * (K + 3))))
  refine ⟨y₀, y0, C, ?_⟩
  filter_upwards [flat, eventually_convex, eventually_weights cG (fun k => (sG k).mono (le_add_of_nonneg_right zero_le_one)) (fun _ => by positivity)
    (fun _ => by positivity) summable_squares] with H flat cH above K K2 x hp hα det small lo up e
  obtain ⟨k, k₁, k₂⟩ : ∃ k : ℕ, K ≤ k + 2 ∧ k + 2 ≤ K + 3 := ⟨⌈K⌉₊, by linarith [Nat.le_ceil K], by linarith [Nat.ceil_lt_add_one (a := K) (by linarith)]⟩
  obtain ⟨i, ne⟩ := Function.ne_iff.1 hp
  have ph : IsUnitScalingInvariant (ratio (n := n)) := fun c d e y => by
    simp only [ratio, ← yAt_eq_inv, rescale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, norm_smul, mul_comm d c, e, one_mul]; rfl
  have lt : |ratio x| < 2 * (k + 2) ^ 2 := lt_of_le_of_lt (b := (k + 2 : ℝ) ^ 2)
    (by grw [ratio, abs_of_nonneg (by positivity), ← k₁, ← lo, inv_pow]; gcongr; exact le_mul_of_one_le_right (sq_nonneg _) (by simp))
    (lt_mul_of_one_lt_left (by positivity) one_lt_two)
  have sq : L.Squares (G k) x (2 * (k + 2)) ratio := ⟨ph, contDiffAt_ratio det, 1, one_ne_zero, _, eventually_saturate (exists_uAt hp hα).choose_spec
    (((contDiffAt_ratio det).continuousAt.abs.eventually_le_const lt).and (continuous_det.continuousAt.eventually_ne det)), fun _ => (eG k _ lt.le).imp fun v q =>
      ⟨q.1, fun p y on m => by
        obtain ⟨c, d, one, l, z⟩ := m y rfl
        have : u p = L.z p * ratio y := eu _ p y on.choose_spec.1 z
        rw [q.2 p 0 (ratio y) on.pos (ph c d one y ▸ l) (by simp [this]) (by simp [this])]; field_simp⟩⟩
  refine size_mono ((flat x hp hα det small).size_of (ι := _root_.Unit) (B := ‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2) ^ 2) hα (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (le_add_of_nonneg_left (by positivity))) (by positivity) cH (above k) (fun _ => sq) ne
    (fun a b M _ _ _ l => ?_) (isCovector_slopeY_dy i e)) (le_trans (by gcongr) (hC K K2))
  have lin (c : ℂ) (a : Vec n × Vec n) : slopeY x ⬝ᵥ Sum.elim (c • a).1 (c • a).2 = c * slopeY x ⬝ᵥ Sum.elim a.1 a.2 := by simp [slopeY, mul_add]
  have := quaternion_le (A := 1) (Θ := yAt x) (x := -(slopeY x ⬝ᵥ Sum.elim a.1 a.2)) (w := slopeY x ⬝ᵥ Sum.elim b.1 b.2)
    (e := M * (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2) ^ 2 / 2)) fun c one => by
      have := (l () (conj c) (by simpa)).symm.imp (neg_le_abs _).trans (neg_le_abs _).trans
      simpa only [fderiv_ratio det, smul_neg, ← neg_smul, lin, neg_div, neg_neg, Complex.conj_conj, neg_mul, mul_neg,
        div_le_iff₀ (show 0 < ‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2) ^ 2 / 2 by positivity)] using this
  rw [norm_one, norm_neg] at this; linarith

end FormsAsCovers.Infinity.Polar
