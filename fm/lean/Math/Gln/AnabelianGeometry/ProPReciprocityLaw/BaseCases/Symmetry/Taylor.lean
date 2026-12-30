import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Series

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Filter PowerSeries Derivative
open ModularForm (E₄ E₆)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

variable {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q]) {f g : ℍ → ℂ} {w x y : ℂ_[q]} {c : ℂ}

theorem iterate_deriv_add (hf : MDiff f) (hg : MDiff g) (n : ℕ) :
    D^[n] (f + g) = D^[n] f + D^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, normalizedDerivOfComplex_add _ _ hf hg]
    exact ih (normalizedDerivOfComplex_mdifferentiable hf)
      (normalizedDerivOfComplex_mdifferentiable hg)

theorem iterate_deriv_smul (hf : MDiff f) (c : ℂ) (n : ℕ) : D^[n] (c • f) = c • D^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, normalizedDerivOfComplex_smul _ _ hf]
    exact ih (normalizedDerivOfComplex_mdifferentiable hf)

theorem iterate_deriv_const (c : ℂ) (n : ℕ) : D^[n + 1] (fun _ => c) = 0 := by
  rw [Function.iterate_succ_apply, normalizedDerivOfComplex_const]
  exact Function.iterate_fixed (normalizedDerivOfComplex_const 0) n

def taylorSeries (f : ℍ → ℂ) : ℂ_[q]⟦X⟧ :=
  PowerSeries.mk fun n => j (D^[n] f UpperHalfPlane.I) / n.factorial

theorem coeff_taylorSeries (f : ℍ → ℂ) (n : ℕ) :
    coeff n (taylorSeries j f) = j (D^[n] f UpperHalfPlane.I) / n.factorial := coeff_mk _ _

theorem taylorSum_eq (f : ℍ → ℂ) (w : ℂ_[q]) :
    taylorSum j f w = ∑' n, coeff n (taylorSeries j f) * w ^ n := by
  simp only [taylorSum, coeff_taylorSeries, mul_div_right_comm]

theorem derivative_taylorSeries (f : ℍ → ℂ) :
    derivative (taylorSeries j f) = taylorSeries j (D f) := by
  ext n
  have := Nat.cast_add_one_ne_zero (R := ℂ_[q]) n
  simp only [coeff_derivative, coeff_taylorSeries, Function.iterate_succ_apply, Nat.factorial_succ]
  push_cast
  field_simp

theorem taylorSeries_const (c : ℂ) : taylorSeries j (fun _ => c) = C (j c) := by
  ext (_ | n) <;> rw [coeff_taylorSeries]
  · simp
  · rw [iterate_deriv_const]; simp

theorem taylorSeries_add (hf : MDiff f) (hg : MDiff g) :
    taylorSeries j (f + g) = taylorSeries j f + taylorSeries j g := by
  ext n
  simp [coeff_taylorSeries, iterate_deriv_add hf hg, add_div]

theorem taylorSeries_mul (hf : MDiff f) (hg : MDiff g) :
    taylorSeries j (f * g) = taylorSeries j f * taylorSeries j g := by
  ext n
  induction n generalizing f g with
  | zero => simp [taylorSeries]
  | succ n ih =>
    have hf' := normalizedDerivOfComplex_mdifferentiable hf
    have hg' := normalizedDerivOfComplex_mdifferentiable hg
    apply mul_right_cancel₀ (Nat.cast_add_one_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, Derivation.leibniz]
    simp only [derivative_taylorSeries, smul_eq_mul]
    rw [normalizedDerivOfComplex_mul _ _ hf hg, taylorSeries_add j (hf'.mul hg) (hf.mul hg'), map_add,
      map_add, ih hf' hg, ih hf hg', add_comm, mul_comm (taylorSeries j g)]

theorem taylorSum_at_zero (f : ℍ → ℂ) : taylorSum j f 0 = j (f UpperHalfPlane.I) := by
  rw [taylorSum, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

theorem taylorSum_const (c : ℂ) (w : ℂ_[q]) : taylorSum j (fun _ => c) w = j c := by
  rw [taylorSum_eq, taylorSeries_const, tsum_eq_single 0 fun n hn => by simp [coeff_C, hn]]
  simp

theorem taylorSum_smul (hf : MDiff f) (c : ℂ) (w : ℂ_[q]) :
    taylorSum j (c • f) w = j c * taylorSum j f w := by
  simp only [taylorSum, iterate_deriv_smul hf, ← tsum_mul_left, Pi.smul_apply, smul_eq_mul, map_mul,
    mul_div_assoc, mul_assoc]

theorem iterate_deriv_mul_mem {R : Subring ℂ} {τ : ℍ} (hf : MDiff f) (hg : MDiff g) (n : ℕ)
    (h : ∀ m ≤ n, D^[m] f τ ∈ R) (h' : ∀ m ≤ n, D^[m] g τ ∈ R) : D^[n] (f * g) τ ∈ R := by
  induction n generalizing f g with
  | zero => exact mul_mem (h 0 le_rfl) (h' 0 le_rfl)
  | succ n ih =>
    have hf' := normalizedDerivOfComplex_mdifferentiable hf
    have hg' := normalizedDerivOfComplex_mdifferentiable hg
    rw [Function.iterate_succ_apply, normalizedDerivOfComplex_mul _ _ hf hg,
      iterate_deriv_add (hf'.mul hg) (hf.mul hg')]
    exact add_mem (ih hf' hg (fun m hm => h (m + 1) (by omega)) fun m hm => h' m (by omega))
      (ih hf hg' (fun m hm => h m (by omega)) fun m hm => h' (m + 1) (by omega))

theorem radius_pow_le_norm_factorial (hq : 3 ≤ q) {m n : ℕ} (h : n ≤ 2 * m + 2) :
    (q : ℝ)⁻¹ ^ m ≤ ‖(n.factorial : ℂ_[q])‖ := by
  rw [norm_natCast_eq, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, ← inv_pow]
  refine pow_le_pow_of_le_one radius_pos.le radius_lt_one.le ?_
  obtain rfl | hn := eq_or_ne n 0
  · simp
  · have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q hn
    have h2 := Nat.mul_le_mul_right (padicValNat q n.factorial) (show 2 ≤ q - 1 by omega)
    omega

structure HasIntegralTaylor (f : ℍ → ℂ) : Prop where
  mdifferentiable : MDiff f
  mem : ∀ n, D^[n] f UpperHalfPlane.I ∈ integersAt j

variable {j}

namespace HasIntegralTaylor

theorem const (hc : c ∈ integersAt j) : HasIntegralTaylor j fun _ => c :=
  ⟨mdifferentiable_const, fun | 0 => hc | n + 1 => by rw [iterate_deriv_const]; exact zero_mem _⟩

theorem deriv (hf : HasIntegralTaylor j f) : HasIntegralTaylor j (D f) :=
  ⟨normalizedDerivOfComplex_mdifferentiable hf.1, fun n => hf.2 (n + 1)⟩

theorem add (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) : HasIntegralTaylor j (f + g) :=
  ⟨hf.1.add hg.1, fun n => by rw [iterate_deriv_add hf.1 hg.1]; exact add_mem (hf.2 n) (hg.2 n)⟩

theorem mul (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) : HasIntegralTaylor j (f * g) :=
  ⟨hf.1.mul hg.1, fun n => iterate_deriv_mul_mem hf.1 hg.1 n (fun m _ => hf.2 m) fun m _ => hg.2 m⟩

theorem smul (hf : HasIntegralTaylor j f) (hc : c ∈ integersAt j) : HasIntegralTaylor j (c • f) :=
  (const hc).mul hf

theorem sub (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) :
    HasIntegralTaylor j (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (neg_mem (one_mem _)))

theorem pow (hf : HasIntegralTaylor j f) (n : ℕ) : HasIntegralTaylor j (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const (one_mem _)
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem norm_coeff_le (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) {m n : ℕ} (h : n ≤ 2 * m + 2) :
    ‖coeff n (taylorSeries j f)‖ * (q : ℝ)⁻¹ ^ m ≤ 1 := by
  rw [coeff_taylorSeries, norm_div, div_mul_eq_mul_div]
  exact div_le_one_of_le₀ ((mul_le_of_le_one_left (by positivity) (hf.2 n)).trans
    (radius_pow_le_norm_factorial hq h)) (norm_nonneg _)

theorem hasDiscSeries (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) :
    HasDiscSeries (taylorSeries j f) (taylorSum j f) := by
  refine (hasDiscSeries_of_tendsto ?_).congr fun w _ => (taylorSum_eq j f w).symm
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one radius_pos.le (radius_lt_one (q := q))).comp
      (Nat.tendsto_div_const_atTop two_ne_zero))
  rw [← pow_sub_mul_pow _ (Nat.div_le_self n 2), ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hf.norm_coeff_le hq (by omega))

theorem taylorSum_add (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) (hq : 3 ≤ q)
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : taylorSum j (f + g) w = taylorSum j f w + taylorSum j g w := by
  rw [taylorSum_eq, taylorSeries_add j hf.1 hg.1]
  exact ((hf.hasDiscSeries hq).add (hg.hasDiscSeries hq) w hw).tsum_eq

theorem taylorSum_sub (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) (hq : 3 ≤ q)
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : taylorSum j (f - g) w = taylorSum j f w - taylorSum j g w := by
  rw [eq_sub_iff_add_eq, ← (hf.sub hg).taylorSum_add hg hq hw, sub_add_cancel]

theorem taylorSum_mul (hf : HasIntegralTaylor j f) (hg : HasIntegralTaylor j g) (hq : 3 ≤ q)
    (hw : ‖w‖ ≤ (q : ℝ)⁻¹) : taylorSum j (f * g) w = taylorSum j f w * taylorSum j g w := by
  rw [taylorSum_eq, taylorSeries_mul j hf.1 hg.1]
  exact ((hf.hasDiscSeries hq).mul (hg.hasDiscSeries hq) w hw).tsum_eq

theorem hasDerivAt (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    HasDerivAt (taylorSum j f) (taylorSum j (D f) w) w :=
  (hf.hasDiscSeries hq).hasDerivAt (derivative_taylorSeries j f ▸ hf.deriv.hasDiscSeries hq) hw

theorem norm_le_one (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    ‖taylorSum j f w‖ ≤ 1 :=
  norm_le_of_hasSum (hf.hasDiscSeries hq w hw) fun n =>
    le_trans (by rw [norm_mul, norm_pow]; gcongr) (hf.norm_coeff_le hq (m := n) (n := n) (by omega))

theorem norm_remainder_le (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (hx : ‖x‖ ≤ (q : ℝ)⁻¹)
    (hy : ‖y‖ ≤ (q : ℝ)⁻¹) :
    ‖taylorSum j f x - taylorSum j f y - (x - y) * taylorSum j (D f) y‖ ≤ (q : ℝ)⁻¹ * ‖x - y‖ := by
  refine ((hf.hasDiscSeries hq).norm_remainder_le
    (derivative_taylorSeries j f ▸ hf.deriv.hasDiscSeries hq)
    (fun n => hf.norm_coeff_le hq (by omega)) hx hy).trans ?_
  rw [one_mul, sq]
  gcongr
  exact norm_sub_le_bound hx hy

theorem norm_sub_le (hf : HasIntegralTaylor j f) (hq : 3 ≤ q) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    ‖taylorSum j f w - j (f UpperHalfPlane.I)‖ ≤ ‖w‖ := by
  have h := (hf.norm_remainder_le hq hw norm_zero_le_radius).trans
    (mul_le_of_le_one_left (norm_nonneg _) radius_lt_one.le)
  rw [sub_zero, mul_comm] at h
  simpa only [sub_add_cancel, taylorSum_at_zero] using
    norm_add_le_bound h (norm_mul_le_bound (hf.deriv.norm_le_one hq norm_zero_le_radius) le_rfl)

end HasIntegralTaylor

theorem E₄_slash (γ : SL(2, ℤ)) : (E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = E₄ := E₄.slash_action_eq' _ ⟨γ, rfl⟩

theorem E₆_slash (γ : SL(2, ℤ)) : (E₆ : ℍ → ℂ) ∣[(6 : ℤ)] γ = E₆ := E₆.slash_action_eq' _ ⟨γ, rfl⟩

theorem E₆_at_I : E₆ UpperHalfPlane.I = 0 := by
  have h := (ModularForm.slash_action_eq'_iff _ _ _ _).mp
    (congrFun (E₆_slash ModularGroup.S) UpperHalfPlane.I)
  rw [show ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I by
    rw [modular_S_smul]; ext; simp [inv_neg]] at h
  simp [ModularGroup.S, zpow_ofNat, pow_succ] at h
  linear_combination h / 2

theorem three_le (hj : IsSupersingularPlace j) : 3 ≤ q := le_trans (by norm_num) hj.seven_le

theorem isCoefficientRing (hj : IsSupersingularPlace j) : IsCoefficientRing (integersAt j) :=
  isCoefficientRing_integersAt j (le_trans (by norm_num) hj.seven_le)

theorem hasIntegralTaylor (hF : FormFacts (integersAt j)) (hj : IsSupersingularPlace j) {k : ℤ}
    (hf : IsFormOver (integersAt j) k f) : HasIntegralTaylor j f :=
  ⟨hf.mdifferentiable, hF.derivative k f _ hf hj.two hj.four.le (by rw [E₆_at_I]; exact zero_mem _)⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
