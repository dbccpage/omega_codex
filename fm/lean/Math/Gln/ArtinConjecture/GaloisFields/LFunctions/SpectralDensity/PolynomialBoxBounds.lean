import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.LineShiftFourier
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm

variable {m : ℕ}

def PolynomiallyBoundedOnBox (lo hi : Fin m → ℝ) (f : (Fin m → ℂ) → ℂ) : Prop :=
  ∃ C N : ℝ, 0 ≤ N ∧ ∀ σ ∈ Icc lo hi, ∀ s : Fin m → ℝ, ‖f (ln σ s)‖ ≤ C * ∏ a, (1 + |s a|) ^ N

theorem one_le_prod_of_forall_mem_one_le {ι : Type} (u : Finset ι) (f : ι → ℝ) (hf : ∀ b ∈ u, 1 ≤ f b) : 1 ≤ ∏ b ∈ u, f b := by
  have := Finset.prod_le_prod₀ (s := u) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => zero_le_one) hf
  simpa using this

theorem single_le_prod_univ_of_one_le (f : Fin m → ℝ) (hf : ∀ b, 1 ≤ f b) (a : Fin m) : f a ≤ ∏ b, f b := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have h1 : 1 ≤ ∏ b ∈ Finset.univ.erase a, f b := one_le_prod_of_forall_mem_one_le _ _ fun b _ => hf b
  nlinarith [hf a]

theorem one_le_prod (s : Fin m → ℝ) (N : ℝ) (hN : 0 ≤ N) : 1 ≤ ∏ a, (1 + |s a|) ^ N :=
  one_le_prod_of_forall_mem_one_le _ _ fun a _ => Real.one_le_rpow (by linarith [abs_nonneg (s a)]) hN

theorem PolynomiallyBoundedOnBox.mul {lo hi : Fin m → ℝ} {f g : (Fin m → ℂ) → ℂ} (hf : PolynomiallyBoundedOnBox lo hi f) (hg : PolynomiallyBoundedOnBox lo hi g) :
    PolynomiallyBoundedOnBox lo hi fun v => f v * g v := by
  obtain ⟨C, N, hN, hC⟩ := hf
  obtain ⟨C', N', hN', hC'⟩ := hg
  refine ⟨C * C', N + N', by linarith, fun σ hσ s => ?_⟩
  have e : ∏ a, (1 + |s a|) ^ (N + N') = (∏ a, (1 + |s a|) ^ N) * ∏ a, (1 + |s a|) ^ N' := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => Real.rpow_add (by linarith [abs_nonneg (s a)]) _ _
  rw [norm_mul, e]
  have h1 := hC σ hσ s
  have h2 := hC' σ hσ s
  have p1 := one_le_prod s N hN
  have p2 := one_le_prod s N' hN'
  have c0 : 0 ≤ C := by nlinarith [norm_nonneg (f (ln σ s))]
  calc ‖f (ln σ s)‖ * ‖g (ln σ s)‖ ≤ (C * ∏ a, (1 + |s a|) ^ N) * (C' * ∏ a, (1 + |s a|) ^ N') :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem PolynomiallyBoundedOnBox.const {lo hi : Fin m → ℝ} (c : ℂ) : PolynomiallyBoundedOnBox lo hi fun _ => c :=
  ⟨‖c‖, 0, le_refl _, fun σ _ s => by simp⟩

theorem PolynomiallyBoundedOnBox.prod {lo hi : Fin m → ℝ} {ι : Type} (u : Finset ι) (f : ι → (Fin m → ℂ) → ℂ)
    (hf : ∀ i ∈ u, PolynomiallyBoundedOnBox lo hi (f i)) : PolynomiallyBoundedOnBox lo hi fun v => ∏ i ∈ u, f i v := by
  induction u using Finset.induction_on with
  | empty => simpa using PolynomiallyBoundedOnBox.const (lo := lo) (hi := hi) (1 : ℂ)
  | @insert i u hi' ih =>
    have h1 := hf i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have := h1.mul h2
    simpa [Finset.prod_insert hi'] using this

theorem PolynomiallyBoundedOnBox.congr {lo hi : Fin m → ℝ} {f g : (Fin m → ℂ) → ℂ} (hf : PolynomiallyBoundedOnBox lo hi f)
    (h : ∀ σ ∈ Icc lo hi, ∀ s, g (ln σ s) = f (ln σ s)) : PolynomiallyBoundedOnBox lo hi g := by
  obtain ⟨C, N, hN, hC⟩ := hf
  exact ⟨C, N, hN, fun σ hσ s => by rw [h σ hσ s]; exact hC σ hσ s⟩

def bx (lo hi : Fin m → ℝ) : ℝ := ∑ a, (|lo a| + |hi a|)

theorem zero_le_bx (lo hi : Fin m → ℝ) : 0 ≤ bx lo hi :=
  Finset.sum_nonneg fun a _ => by positivity

theorem abs_le_boxBound_of_mem_Icc {lo hi σ : Fin m → ℝ} (hσ : σ ∈ Icc lo hi) (a : Fin m) : |σ a| ≤ bx lo hi := by
  have h1 : |σ a| ≤ |lo a| + |hi a| := by
    have := hσ.1 a; have := hσ.2 a
    rw [abs_le]; constructor <;> cases abs_cases (lo a) <;> cases abs_cases (hi a) <;> linarith
  refine le_trans h1 ?_
  exact Finset.single_le_sum (f := fun a => |lo a| + |hi a|) (fun a _ => by positivity) (Finset.mem_univ a)

theorem one_add_norm_verticalLine_le {lo hi σ : Fin m → ℝ} (hσ : σ ∈ Icc lo hi) (s : Fin m → ℝ) (a : Fin m) :
    1 + ‖ln σ s a‖ ≤ (1 + bx lo hi) * (1 + |s a|) := by
  have h1 : ‖ln σ s a‖ ≤ |σ a| + |s a| := by
    unfold ln
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 := abs_le_boxBound_of_mem_Icc hσ a
  have h3 := zero_le_bx lo hi
  nlinarith [abs_nonneg (s a)]

theorem PolynomiallyBoundedOnBox.coord {lo hi : Fin m → ℝ} (a : Fin m) (h : ℂ → ℂ) (C N : ℝ) (hN : 0 ≤ N)
    (hh : ∀ σ ∈ Icc lo hi, ∀ s, ‖h (ln σ s a)‖ ≤ C * (1 + ‖ln σ s a‖) ^ N) : PolynomiallyBoundedOnBox lo hi fun v => h (v a) := by
  refine ⟨C * (1 + bx lo hi) ^ N, N, hN, fun σ hσ s => ?_⟩
  have h1 := hh σ hσ s
  have c0 : 0 ≤ C := by
    have : 0 < (1 + ‖ln σ s a‖) ^ N := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [norm_nonneg (h (ln σ s a))]
  have h2 : (1 + ‖ln σ s a‖) ^ N ≤ (1 + bx lo hi) ^ N * (1 + |s a|) ^ N := by
    rw [← Real.mul_rpow (by linarith [zero_le_bx lo hi]) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (one_add_norm_verticalLine_le hσ s a) hN
  have h3 : (1 + |s a|) ^ N ≤ ∏ b, (1 + |s b|) ^ N := by
    exact single_le_prod_univ_of_one_le (fun b => (1 + |s b|) ^ N)
      (fun b => Real.one_le_rpow (by linarith [abs_nonneg (s b)]) hN) a
  calc ‖h (ln σ s a)‖ ≤ C * (1 + ‖ln σ s a‖) ^ N := h1
    _ ≤ C * ((1 + bx lo hi) ^ N * ∏ b, (1 + |s b|) ^ N) := by
        refine mul_le_mul_of_nonneg_left (le_trans h2 ?_) c0
        exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by linarith [zero_le_bx lo hi]) _)
    _ = _ := by ring

theorem poly_gauss (N : ℝ) (hN : 0 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, (1 + |s|) ^ N * Real.exp (-s ^ 2) ≤ C * w1 s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N ≤ 2 * k := ⟨⌈N⌉₊, by have := Nat.le_ceil N; linarith [show (0:ℝ) ≤ ⌈N⌉₊ from by positivity]⟩
  refine ⟨2 ^ k * 2 ^ (k + 1) * (1 + (k + 1).factorial), by positivity, fun s => ?_⟩
  have hs1 : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  have e1 : (1 + |s|) ^ N ≤ (1 + |s|) ^ (2 * k : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 hk
  have e2 : (1 + |s|) ^ (2 * k : ℝ) = ((1 + |s|) ^ 2) ^ k := by
    rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
  have e3 : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - 1)]
  have e4 : ((1 + |s|) ^ 2) ^ k ≤ 2 ^ k * (1 + s ^ 2) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e3 k
  have e5 : (1 + s ^ 2) ^ (k + 1) ≤ 2 ^ (k + 1) * (1 + (k + 1).factorial) * Real.exp (s ^ 2) := by
    have y0 : 0 ≤ s ^ 2 := sq_nonneg s
    have f1 : (s ^ 2) ^ (k + 1) ≤ (k + 1).factorial * Real.exp (s ^ 2) := by
      have := Real.pow_div_factorial_le_exp (s ^ 2) y0 (k + 1)
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have f2 : (1 + s ^ 2) ^ (k + 1) ≤ 2 ^ (k + 1) * max 1 ((s ^ 2) ^ (k + 1)) := by
      rcases le_total (s ^ 2) 1 with h | h
      · have : (1 + s ^ 2) ^ (k + 1) ≤ 2 ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        exact le_trans this (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
      · have : (1 + s ^ 2) ^ (k + 1) ≤ (2 * s ^ 2) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at this
        exact le_trans this (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have ex1 : 1 ≤ Real.exp (s ^ 2) := Real.one_le_exp y0
    have f3 : max 1 ((s ^ 2) ^ (k + 1)) ≤ (1 + (k + 1).factorial) * Real.exp (s ^ 2) := by
      refine max_le ?_ ?_
      · nlinarith [show (0:ℝ) ≤ (k + 1).factorial from by positivity]
      · nlinarith
    calc (1 + s ^ 2) ^ (k + 1) ≤ 2 ^ (k + 1) * max 1 ((s ^ 2) ^ (k + 1)) := f2
      _ ≤ 2 ^ (k + 1) * ((1 + (k + 1).factorial) * Real.exp (s ^ 2)) :=
          mul_le_mul_of_nonneg_left f3 (by positivity)
      _ = _ := by ring
  have hw : w1 s * (1 + s ^ 2) = 1 := by unfold w1; field_simp
  have hE : Real.exp (-s ^ 2) * Real.exp (s ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hw0 : 0 < w1 s := by unfold w1; positivity
  have : (1 + |s|) ^ N ≤ 2 ^ k * (1 + s ^ 2) ^ k := le_trans e1 (e2 ▸ e4)
  have hk1 : (1 + s ^ 2) ^ k * (1 + s ^ 2) = (1 + s ^ 2) ^ (k + 1) := by ring
  calc (1 + |s|) ^ N * Real.exp (-s ^ 2) ≤ 2 ^ k * (1 + s ^ 2) ^ k * Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    _ = 2 ^ k * (1 + s ^ 2) ^ (k + 1) * Real.exp (-s ^ 2) * w1 s := by
        rw [← hk1]; have := hw; field_simp; unfold w1; field_simp
    _ ≤ 2 ^ k * (2 ^ (k + 1) * (1 + (k + 1).factorial) * Real.exp (s ^ 2)) * Real.exp (-s ^ 2) * w1 s := by
        gcongr
    _ = 2 ^ k * 2 ^ (k + 1) * (1 + (k + 1).factorial) * w1 s * (Real.exp (-s ^ 2) * Real.exp (s ^ 2)) := by ring
    _ = _ := by rw [hE]; ring

theorem PolynomiallyBoundedOnBox.gauss {lo hi : Fin m → ℝ} {f : (Fin m → ℂ) → ℂ} (hf : PolynomiallyBoundedOnBox lo hi f) :
    ∃ C, ∀ σ ∈ Icc lo hi, ∀ s, ‖exp (∑ a, (ln σ s a) ^ 2) * f (ln σ s)‖ ≤ C * wP s := by
  obtain ⟨C, N, hN, hC⟩ := hf
  obtain ⟨K, hK0, hK⟩ := poly_gauss N hN
  refine ⟨Real.exp (m * bx lo hi ^ 2) * |C| * K ^ m, fun σ hσ s => ?_⟩
  have hre : ∀ a, ((ln σ s a) ^ 2).re = σ a ^ 2 - s a ^ 2 := fun a => by
    simp [ln, sq, Complex.mul_re]
  have hnorm : ‖exp (∑ a, (ln σ s a) ^ 2)‖ = Real.exp (∑ a, σ a ^ 2) * ∏ a, Real.exp (-s a ^ 2) := by
    rw [Complex.norm_exp, Complex.re_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hre a]; ring
  have hσb : Real.exp (∑ a, σ a ^ 2) ≤ Real.exp (m * bx lo hi ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : ∀ a, σ a ^ 2 ≤ bx lo hi ^ 2 := fun a => by
      have := abs_le_boxBound_of_mem_Icc hσ a
      nlinarith [abs_nonneg (σ a), sq_abs (σ a), zero_le_bx lo hi]
    calc ∑ a, σ a ^ 2 ≤ ∑ _a : Fin m, bx lo hi ^ 2 := Finset.sum_le_sum fun a _ => this a
      _ = _ := by simp
  have hprod : (∏ a, (1 + |s a|) ^ N) * ∏ a, Real.exp (-s a ^ 2) ≤ K ^ m * wP s := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ a, ((1 + |s a|) ^ N * Real.exp (-s a ^ 2)) ≤ ∏ a, (K * w1 (s a)) :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hK (s a)
      _ = K ^ m * wP s := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [norm_mul, hnorm]
  have h1 := hC σ hσ s
  have h2 : ‖f (ln σ s)‖ ≤ |C| * ∏ a, (1 + |s a|) ^ N :=
    le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc Real.exp (∑ a, σ a ^ 2) * (∏ a, Real.exp (-s a ^ 2)) * ‖f (ln σ s)‖
      ≤ Real.exp (m * bx lo hi ^ 2) * (∏ a, Real.exp (-s a ^ 2)) * (|C| * ∏ a, (1 + |s a|) ^ N) := by
        gcongr
    _ = Real.exp (m * bx lo hi ^ 2) * |C| * ((∏ a, (1 + |s a|) ^ N) * ∏ a, Real.exp (-s a ^ 2)) := by ring
    _ ≤ Real.exp (m * bx lo hi ^ 2) * |C| * (K ^ m * wP s) := by gcongr
    _ = _ := by ring

end ArtinGaloisProofs.a12_s4
