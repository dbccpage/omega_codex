import Gln.GaussianModel.AllRanks.Ample.Cells
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.GaussianLaws
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry MeasureTheory Matrix Real
open BallForms (gauss)
open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n : ℕ} {ι X : Type} {R ε : ι → ℝ} {T : ι → Set X}

theorem norm_exp_sub_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) : ‖b.exp - a.exp - (b - a) * a.exp‖ ≤ ‖b - a‖ ^ 2 := by
  have D := convex_halfSpace_re_le 0
  have lip {x : ℂ} (h : x.re ≤ 0) := D.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (fun x _ => (Complex.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x m => by simpa [Complex.norm_exp] using m) ha h
  convert (D.inter (convex_closedBall a ‖b - a‖)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ‖b - a‖)
    (fun x _ => ((Complex.hasDerivAt_exp x).fun_sub (hasDerivAt_mul_const a.exp)).hasDerivWithinAt)
    (fun x m => (lip m.1).trans (by simpa using mem_closedBall_iff_norm.1 m.2)) ⟨ha, by simp⟩ ⟨hb, mem_closedBall_iff_norm.2 le_rfl⟩ using 1
  exacts [congrArg _ (by ring), sq _]

theorem integrable_bracket : Integrable fun ξ : Euc (Fin n) => ((1 + ‖ξ‖) ^ (n + 1))⁻¹ :=
  (integrable_one_add_norm (r := (n + 1 : ℕ)) (by simp)).congr (.of_forall fun ξ => by beta_reduce; rw [rpow_neg (by positivity), rpow_natCast])

theorem integral_schwartz (g : 𝓢(Euc (Fin n), ℂ)) {f : Euc (Fin n) → ℂ} (hf : Continuous f) {K : ℝ} (K0 : 0 ≤ K) (l : ∀ ξ, ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ 4) :
    (Integrable fun ξ => (f ξ * g ξ).re) ∧ |∫ ξ, (f ξ * g ξ).re| ≤ K * (Schwartz.size (n + 5) g * ∫ ξ : Euc (Fin n), ((1 + ‖ξ‖) ^ (n + 1))⁻¹) := by
  have i := (integrable_bracket (n := n)).const_mul (K * Schwartz.size (n + 5) g)
  have b (ξ) : ‖(f ξ * g ξ).re‖ ≤ K * Schwartz.size (n + 5) g * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
    grw [le_mul_inv_iff₀ (by positivity), norm_eq_abs, Complex.abs_re_le_norm, norm_mul, l, ← (Schwartz.size_le_iff (f := g) (k := n + 5)).1 le_rfl 0 (by simp) ξ, norm_iteratedFDeriv_zero]
    generalize 1 + ‖ξ‖ = x; apply le_of_eq; ring
  exact ⟨i.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall b), (norm_integral_le_of_norm_le i (.of_forall b)).trans_eq (by rw [integral_const_mul, mul_assoc])⟩

theorem Alg.Mem.laplace {A : Alg R ε T} {J : Type} [Fintype J] [Nonempty J] {m : J → ι → X → ℝ} (hm : ∀ j, A.Mem (m j)) {w : J → Euc (Fin n) → ℂ}
    (cont : ∀ j, Continuous (w j)) {K : ℝ} (hw : ∀ j ξ, ‖w j ξ‖ ≤ K * (1 + ‖ξ‖) ^ 2) {g : ι → 𝓢(Euc (Fin n), ℂ)}
    (hg : Bounded R fun i => Schwartz.size (n + 5) (g i)) (neg : ∀ i, ∀ x ∈ T i, ∀ ξ, (∑ j, m j i x * w j ξ).re ≤ 0) :
    A.Mem fun i x => ∫ ξ, ((∑ j, m j i x * w j ξ).exp * g i ξ).re := by
  refine A.mild (m := fun i j => m j i) (.const _) (select hm) ((((AuxOrderCondition.le (hg.mul (.const (∫ ξ : Euc (Fin n), ((1 + ‖ξ‖) ^ (n + 1))⁻¹)))).and (.le (.const K))).and
    (.le (.const (Fintype.card J : ℝ)))).poly (fun M => M ^ 4) fun i M M1 ⟨⟨hg, hK⟩, hJ⟩ M' l x hx => ?_)
  replace hw (j ξ) : ‖w j ξ‖ ≤ M * (1 + ‖ξ‖) ^ 2 := by grw [hw, hK]
  have e {x} (h : x ∈ T i) (ξ) : ‖(∑ j, m j i x * w j ξ).exp‖ ≤ 1 := by rw [Complex.norm_exp]; exact exp_le_one_iff.2 (neg i x h ξ)
  have I {x} (h : x ∈ T i) := integral_schwartz (g i) (f := fun ξ => (∑ j, m j i x * w j ξ).exp) (by fun_prop) zero_le_one fun ξ =>
    (e h ξ).trans (by rw [one_mul]; exact one_le_pow₀ (by simp))
  have I' (j) := integral_schwartz (g i) (f := fun ξ => w j ξ * (∑ j, m j i x * w j ξ).exp) (K := M) (by fun_prop) (by linarith) fun ξ => by
    grw [norm_mul, e hx, hw, mul_one]; gcongr <;> simp
  refine ⟨by grw [(I hx).2, hg, ← l, one_mul]; exact le_self_pow₀ M1 (by simp), _, fun j => (I' j).2.trans (by grw [hg, ← l, ← _root_.sq]; exact pow_le_pow_right₀ M1 (by simp)), fun y hy => ?_⟩
  have := (integral_schwartz (g i) (by fun_prop) (K := M ^ 3 * ∑ j, (m j i y - m j i x) ^ 2) (by positivity) fun ξ =>
    (norm_exp_sub_le (neg i x hx ξ) (neg i y hy ξ)).trans <| by
      simp only [← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub]
      grw [norm_sum_le]; simp only [norm_mul]
      grw [Finset.sum_mul_sq_le_sq_mul_sq, (le_abs_self _).trans (abs_sum_le (f := fun j => ‖w j ξ‖ ^ 2) (a := (M * (1 + ‖ξ‖) ^ 2) ^ 2) hJ (by positivity) fun j => by grw [abs_pow, abs_norm, hw])]
      simp only [Complex.norm_real, norm_eq_abs, sq_abs]; linarith).2
  have ε0 := A.ε_nonneg i
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans (by grw [hg, ← l, ← ε0]; linarith))
  have S := integrable_finsetSum .univ fun j _ => (I' j).1.mul_const (m j i y - m j i x)
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ => (I' j).1.mul_const _, ← integral_sub' (I hy).1 (I hx).1, ← integral_sub ((I hy).1.sub (I hx).1) S]
  congr 1; ext ξ
  simp only [Pi.sub_apply, ← Complex.re_mul_ofReal, ← Complex.re_sum, ← Complex.sub_re]; congr 1
  rw [sub_mul, sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by push_cast; ring)

theorem integral_gauss_eq (φ : 𝓢(Euc (Fin n), ℂ)) (u : Euc (Fin n)) {q : Matrix (Fin n) (Fin n) ℝ} (h : q.PosSemidef) :
    ∫ v, (φ (u + v)).re ∂gauss q = ∫ ξ, (Complex.exp ((2 * π * ⟪ξ, u⟫ : ℝ) * Complex.I + (-π * (ξ ⬝ᵥ q *ᵥ ξ) : ℝ)) * 𝓕 φ ξ).re := by
  have inv (x) : φ x = ∫ ξ, Complex.exp ((2 * π * ⟪ξ, x⟫ : ℝ) * Complex.I) * 𝓕 φ ξ := by
    conv_lhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(Euc (Fin n), ℂ)) φ, SchwartzMap.fourierInv_coe, fourierInv_eq']
    rfl
  have I : Integrable (Function.uncurry fun v ξ => Complex.exp ((2 * π * ⟪ξ, u + v⟫ : ℝ) * Complex.I) * 𝓕 φ ξ) ((gauss q).prod volume) :=
    ((𝓕 φ).integrable.comp_snd (gauss q)).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have e (ξ : Euc (Fin n)) : ∫ v, Complex.exp ((2 * π * ⟪ξ, u + v⟫ : ℝ) * Complex.I) * 𝓕 φ ξ ∂gauss q =
      Complex.exp ((2 * π * ⟪ξ, u⟫ : ℝ) * Complex.I + (-π * (ξ ⬝ᵥ q *ᵥ ξ) : ℝ)) * 𝓕 φ ξ := by
    rw [integral_mul_const, Complex.exp_add, ← Complex.ofReal_exp, ← BallForms.charFun_gauss h, charFun_apply, ← integral_const_mul]
    simp only [← Complex.exp_add, inner_add_right, real_inner_smul_right, real_inner_comm ξ, mul_add, Complex.ofReal_add, add_mul]
  simp only [inv, ← e]
  exact (integral_re I.integral_prod_left).trans ((congrArg _ (integral_integral_swap I)).trans (integral_re I.integral_prod_right).symm)

def massOf (φ : Euc (Fin n) → ℝ) : Profile n := fun u b q => exp (-π * b) * ∫ v, φ (u + v) ∂gauss q

theorem smooth_massOf (hn : n ≠ 0) : ∃ l, ∀ {ι : Type} {R : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)}, (Bounded R fun i => Schwartz.size l (φ i)) → Smooth R fun i => massOf (φ i) := by
  let L : 𝓢(Euc (Fin n), ℝ) →L[ℝ] 𝓢(Euc (Fin n), ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM
  obtain ⟨l, C, -, H⟩ := Schwartz.exists_size_le (FourierTransform.fourierCLM ℝ 𝓢(Euc (Fin n), ℂ) ∘L L) (n + 5)
  refine ⟨l, fun {ι R φ} hφ X ε T A u b q a => ((a.quad.smul (.const (-π))).exp_nonpos fun i x m => by nlinarith [a.nonneg i x m, pi_pos]).mul ?_⟩
  have : NeZero n := ⟨hn⟩
  let m (j : Fin n ⊕ Fin n × Fin n) (i x) : ℝ := j.elim (u i x) fun p => q i x p.1 p.2
  let w (j : Fin n ⊕ Fin n × Fin n) (ξ : Euc (Fin n)) : ℂ := j.elim (fun k => (2 * π * ξ k : ℝ) * Complex.I) fun p => (-π * (ξ p.1 * ξ p.2) : ℝ)
  have e (i x ξ) : ∑ j, m j i x * w j ξ = (2 * π * ⟪ξ, u i x⟫ : ℝ) * Complex.I + (-π * (ξ ⬝ᵥ q i x *ᵥ ξ) : ℝ) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, m, w, Sum.elim_inl, Sum.elim_inr, inner_eq_dot, dotProduct, mulVec, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    push_cast; congr! 2 <;> [ring; exact Finset.sum_congr rfl fun _ _ => by ring]
  refine (Alg.Mem.laplace (m := m) (w := w) (K := 2 * π) (g := fun i => 𝓕 (L (φ i))) (Sum.rec a.addr fun _ => a.blur ..) (by rintro (k | k) <;> simp only [w, Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
    (fun j ξ => ?_) (((Bounded.const C).mul hφ).of_nonneg (fun _ => Schwartz.size_nonneg ..) fun i => H (φ i)) fun i x h ξ => ?_).congr fun i x h => ?_
  · have k (j) : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
    have := norm_nonneg ξ
    rcases j with j | j <;> simp [w, abs_of_pos pi_pos]
    · gcongr; nlinarith [k j]
    · gcongr ?_ * ?_ <;> [linarith [pi_pos]; (grw [k, k]; nlinarith)]
  · rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
    nlinarith [pi_pos, show 0 ≤ ξ ⬝ᵥ q i x *ᵥ ξ from Tube.quad_nonneg (a.psd i x h) ξ]
  · simp only [e]; exact (integral_gauss_eq (L (φ i)) _ (a.psd i x h)).symm

def Decay (k : ℕ) (ρ η : ℝ) (F : Profile n) : Prop :=
  ∀ u b q, 0 ≤ b → q.PosSemidef → ρ * (1 + √q.trace) ^ 4 ≤ b + ‖u‖ ^ 2 → (1 + (b + ‖u‖ ^ 2)) ^ k * |F u b q| ≤ η

theorem Decay.mono {k ρ η η'} {F : Profile n} (h : Decay k ρ η F) (l : η ≤ η') : Decay k ρ η' F := fun u b q x y z => (h u b q x y z).trans l

variable (n) in
theorem massOf_le (k : ℕ) : ∃ C > 0, ∀ (φ : 𝓢(Euc (Fin n), ℝ)) u b q, 0 ≤ b → q.PosSemidef →
    (1 + (b + ‖u‖ ^ 2)) ^ k * |massOf φ u b q| ≤ C * Schwartz.size (2 * k) φ * (1 + √q.trace) ^ (2 * k) := by
  obtain ⟨C, p, H⟩ := exists_moment n (2 * k)
  refine ⟨k.factorial * exp 1 * (2 ^ (2 * k - 1) * (1 + C)), by positivity, fun φ u b q b0 h => ?_⟩
  have s0 := Schwartz.size_nonneg (2 * k) φ
  have x : (1 + b) ^ k * exp (-π * b) ≤ k.factorial * exp 1 := by
    grw [(div_le_iff₀' (by positivity)).1 (pow_div_factorial_le_exp (1 + b) (by positivity) k), mul_assoc, ← exp_add]; gcongr; nlinarith [two_le_pi]
  have y : ‖∫ v, (1 + ‖u‖) ^ (2 * k) * φ (u + v) ∂gauss q‖ ≤ ∫ v, Schwartz.size (2 * k) φ * (2 ^ (2 * k - 1) * (1 ^ (2 * k) + ‖v‖ ^ (2 * k))) ∂gauss q :=
    norm_integral_le_of_norm_le ((((integrable_const _).add (integrable_norm_pow q _)).const_mul _).const_mul _) (.of_forall fun v => by
      have := norm_le_add_norm_add u v
      grw [← add_pow_le zero_le_one (norm_nonneg v), ← (Schwartz.size_le_iff (f := φ) (k := 2 * k)).1 le_rfl 0 (by simp) (u + v), norm_iteratedFDeriv_zero,
        norm_mul, norm_of_nonneg (by positivity), mul_right_comm, ← mul_pow]
      gcongr; nlinarith [norm_nonneg v, norm_nonneg (u + v)])
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add (integrable_const _) (integrable_norm_pow q _), norm_mul, norm_of_nonneg (by positivity)] at y
  calc _ ≤ ((1 + b) * (1 + ‖u‖) ^ 2) ^ k * |massOf φ u b q| := by gcongr; nlinarith [norm_nonneg u, mul_nonneg b0 (norm_nonneg u)]
    _ = (1 + b) ^ k * exp (-π * b) * ((1 + ‖u‖) ^ (2 * k) * ‖∫ v, φ (u + v) ∂gauss q‖) := by rw [massOf, abs_mul, abs_exp, mul_pow, pow_mul, mul_mul_mul_comm]; rfl
    _ ≤ k.factorial * exp 1 * (Schwartz.size (2 * k) φ * (2 ^ (2 * k - 1) * ((1 + √q.trace) ^ (2 * k) + C * (1 + √q.trace) ^ (2 * k)))) := by
      grw [x, y, H h, integral_const, probReal_univ, one_smul]; gcongr <;> simp
    _ = _ := by ring

variable (n) in
theorem decay_massOf (K : ℕ) : ∃ C > 0, ∀ k ≤ K, ∀ (φ : 𝓢(Euc (Fin n), ℝ)), ∀ ρ > 0, Decay k ρ (C * Schwartz.size (4 * K) φ / ρ ^ K) (massOf φ) := by
  obtain ⟨C, p, H⟩ := massOf_le n (K + K)
  rw [show 2 * (K + K) = 4 * K by ring] at H
  refine ⟨C, p, fun k l φ ρ p u b q b0 h far => (le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_right (le_trans ?_ (H φ u b q b0 h)) (by positivity))⟩
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_add]; gcongr
  exacts [le_add_of_nonneg_right (by positivity), by linarith]
end Grand.Ample.Inner
