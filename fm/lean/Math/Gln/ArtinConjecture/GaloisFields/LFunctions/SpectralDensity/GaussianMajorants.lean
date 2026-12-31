import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.GaussianRegulator
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.ConfigurationDensityBound
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4

theorem sqrt_le_lin (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε) : Real.sqrt x ≤ ε * x + 1 / (4 * ε) := by
  have h := sq_nonneg (2 * ε * Real.sqrt x - 1)
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have e : 4 * ε * (ε * x + 1 / (4 * ε)) = 4 * ε ^ 2 * x + 1 := by field_simp
  have h4 : 4 * ε * Real.sqrt x ≤ 4 * ε * (ε * x + 1 / (4 * ε)) := by rw [e]; nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem rpow32 (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

theorem poly_exp_mul_gaussian_le (δ M N : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, (1 + |s|) ^ N * Real.exp ((M + |s|) ^ (3 / 2 : ℝ)) * Real.exp (-δ * s ^ 2) ≤
      C * Real.exp (-(δ / 2) * s ^ 2) := by
  set ε := δ / 8
  set a := N + 2 / δ + δ * M / 4
  set K := δ * M ^ 2 / 4 + 2 * M / δ + a ^ 2 / δ
  refine ⟨Real.exp K, (Real.exp_pos _).le, fun s => ?_⟩
  set x := |s|
  have hx : 0 ≤ x := abs_nonneg s
  have hx2 : x ^ 2 = s ^ 2 := sq_abs s
  have h1 : (1 + x) ^ N ≤ Real.exp (N * x) := by
    rw [← Real.exp_log (by positivity : 0 < 1 + x), ← Real.exp_mul, mul_comm]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hN)
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x); linarith
  have hε : 0 < ε := by positivity
  have h2 : (M + x) ^ (3 / 2 : ℝ) ≤ ε * (M + x) ^ 2 + (M + x) / (4 * ε) := by
    rw [rpow32 _ (by positivity)]
    have := sqrt_le_lin (M + x) ε (by positivity) hε
    calc (M + x) * Real.sqrt (M + x) ≤ (M + x) * (ε * (M + x) + 1 / (4 * ε)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hexp : N * x + (ε * (M + x) ^ 2 + (M + x) / (4 * ε)) - δ * s ^ 2 ≤ K - (δ / 2) * s ^ 2 := by
    rw [← hx2]
    have hq : a * x ≤ a ^ 2 / δ + δ / 4 * x ^ 2 := by
      have h0 := sq_nonneg (δ / 2 * x - a)
      have : a * x = (a ^ 2 + δ ^ 2 / 4 * x ^ 2 - (δ / 2 * x - a) ^ 2) / δ := by field_simp; ring
      rw [this, div_le_iff₀ hδ]
      have : (a ^ 2 / δ + δ / 4 * x ^ 2) * δ = a ^ 2 + δ ^ 2 / 4 * x ^ 2 := by field_simp
      rw [this]; linarith
    have e : N * x + (ε * (M + x) ^ 2 + (M + x) / (4 * ε)) - δ * x ^ 2 - (K - δ / 2 * x ^ 2) =
        a * x - 3 * δ / 8 * x ^ 2 - δ * M ^ 2 / 8 - a ^ 2 / δ := by
      simp only [ε, a, K]; field_simp; ring
    have : a * x - 3 * δ / 8 * x ^ 2 - δ * M ^ 2 / 8 - a ^ 2 / δ ≤ 0 := by
      nlinarith [sq_nonneg x, sq_nonneg M, hδ]
    linarith
  calc (1 + |s|) ^ N * Real.exp ((M + |s|) ^ (3 / 2 : ℝ)) * Real.exp (-δ * s ^ 2)
      ≤ Real.exp (N * x) * Real.exp (ε * (M + x) ^ 2 + (M + x) / (4 * ε)) * Real.exp (-δ * s ^ 2) := by
        gcongr
    _ = Real.exp (N * x + (ε * (M + x) ^ 2 + (M + x) / (4 * ε)) - δ * s ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (K - (δ / 2) * s ^ 2) := Real.exp_le_exp.2 hexp
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring_nf

theorem norm_prod_pairs_le {m : ℕ} (R : ℕ) (hm : m ≤ R) (y : Fin m → ℝ) (hy : ∀ a, 1 ≤ y a) (P : Fin m → Fin m → ℂ) (B E : ℝ)
    (hE : 0 ≤ E) (hP : ∀ a b, a < b → ‖P a b‖ ≤ B * (y a * y b) ^ E) :
    ‖∏ a, ∏ b, if a < b then P a b else 1‖ ≤ (max 1 B) ^ (R * R) * ∏ a, y a ^ (E * R ^ 2) := by
  have hy0 : ∀ a, 0 < y a := fun a => by linarith [hy a]
  set Y := ∏ a, y a
  have hY : 1 ≤ Y := one_le_prod_of_forall_mem_one_le _ _ fun a _ => hy a
  set Bp' := max 1 B
  have hBp' : 1 ≤ Bp' := le_max_left _ _
  have h3 : ‖∏ a, ∏ b, if a < b then P a b else 1‖ ≤ (Bp' * Y ^ E) ^ (m * m) := by
    rw [norm_prod]
    have hq : ∀ a b, ‖(if a < b then P a b else 1 : ℂ)‖ ≤ Bp' * Y ^ E := by
      intro a b
      have hYE : 1 ≤ Y ^ E := Real.one_le_rpow hY hE
      split
      · refine le_trans (hP a b ‹_›) (mul_le_mul (le_max_right _ _) ?_
          (Real.rpow_nonneg (by nlinarith [hy a, hy b]) _) (by linarith))
        exact Real.rpow_le_rpow (by nlinarith [hy a, hy b]) (pair_le_prod y hy (ne_of_lt ‹_›)) hE
      · simp; nlinarith
    calc ∏ a, ‖∏ b, (if a < b then P a b else 1 : ℂ)‖ ≤ ∏ _a : Fin m, (Bp' * Y ^ E) ^ m := by
          refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
          rw [norm_prod]
          calc ∏ b, ‖(if a < b then P a b else 1 : ℂ)‖ ≤ ∏ _b : Fin m, (Bp' * Y ^ E) :=
                Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hq a b
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  refine le_trans h3 ?_
  rw [mul_pow]
  refine mul_le_mul (pow_le_pow_right₀ hBp' (Nat.mul_le_mul hm hm)) ?_ (by positivity) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hY ?_)
    (le_of_eq (Real.finsetProd_rpow _ _ (fun a _ => (hy0 a).le) _).symm)
  have : ((m * m : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : (m : ℝ) ≤ R := by exact_mod_cast hm
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith

end ArtinGaloisProofs.a12_s4
