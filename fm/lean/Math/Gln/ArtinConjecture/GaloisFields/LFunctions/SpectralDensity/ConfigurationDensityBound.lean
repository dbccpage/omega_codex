import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.PairFactorBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4

theorem pair_le_prod {m : ℕ} (y : Fin m → ℝ) (hy : ∀ a, 1 ≤ y a) {a b : Fin m} (hab : a ≠ b) :
    y a * y b ≤ ∏ c, y c := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ _ hb]
  have h1 : 1 ≤ ∏ c ∈ (Finset.univ.erase a).erase b, y c := one_le_prod_of_forall_mem_one_le _ _ fun c _ => hy c
  have := hy a; have := hy b
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y a) (by linarith : (0:ℝ) ≤ y b)]

theorem config_bound {m : ℕ} (R : ℕ) (hm : m ≤ R) (y : Fin m → ℝ) (hy : ∀ a, 1 ≤ y a) (A : Fin m → ℝ)
    (hA : ∀ a, 0 ≤ A a) (O : Fin m → ℂ) (P : Fin m → Fin m → ℂ) (Bo Bp E₁ E₂ C₂ e : ℝ) (hBo : 0 ≤ Bo)
    (hBp : 0 ≤ Bp) (hE₂ : 0 ≤ E₂) (hO : ∀ a, ‖O a‖ ≤ Bo * A a * y a ^ (E₁ - e))
    (hP : ∀ a b, a < b → ‖P a b‖ ≤ Bp * (y a * y b) ^ E₂) :
    (∏ a, y a) ^ C₂ * ‖(∏ a, O a) * ∏ a, ∏ b, if a < b then P a b else 1‖ ≤
      (max 1 Bo) ^ R * (max 1 Bp) ^ (R * R) * (∏ a, A a) * ∏ a, y a ^ (-(e - (|C₂| + E₁ + E₂ * R ^ 2))) := by
  have hy0 : ∀ a, 0 < y a := fun a => by linarith [hy a]
  set Y := ∏ a, y a
  have hY : 1 ≤ Y := one_le_prod_of_forall_mem_one_le _ _ fun a _ => hy a
  set Bp' := max 1 Bp
  have hBp' : 1 ≤ Bp' := le_max_left _ _
  have h1 : Y ^ C₂ ≤ ∏ a, y a ^ |C₂| :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hY (le_abs_self _))
      (le_of_eq (Real.finsetProd_rpow _ _ (fun a _ => (hy0 a).le) _).symm)
  have h2 : ‖∏ a, O a‖ ≤ Bo ^ m * (∏ a, A a) * ∏ a, y a ^ (E₁ - e) := by
    rw [norm_prod]
    calc ∏ a, ‖O a‖ ≤ ∏ a, (Bo * A a * y a ^ (E₁ - e)) :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hO a
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
  have h3 : ‖∏ a, ∏ b, if a < b then P a b else 1‖ ≤ (Bp' * Y ^ E₂) ^ (m * m) := by
    rw [norm_prod]
    have hq : ∀ a b, ‖(if a < b then P a b else 1 : ℂ)‖ ≤ Bp' * Y ^ E₂ := by
      intro a b
      have hYE : 1 ≤ Y ^ E₂ := Real.one_le_rpow hY hE₂
      split
      · refine le_trans (hP a b ‹_›) (mul_le_mul (le_max_right _ _) ?_
          (Real.rpow_nonneg (by nlinarith [hy a, hy b]) _) (by linarith))
        exact Real.rpow_le_rpow (by nlinarith [hy a, hy b]) (pair_le_prod y hy (ne_of_lt ‹_›)) hE₂
      · simp; nlinarith
    calc ∏ a, ‖∏ b, (if a < b then P a b else 1 : ℂ)‖ ≤ ∏ _a : Fin m, (Bp' * Y ^ E₂) ^ m := by
          refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
          rw [norm_prod]
          calc ∏ b, ‖(if a < b then P a b else 1 : ℂ)‖ ≤ ∏ _b : Fin m, (Bp' * Y ^ E₂) :=
                Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hq a b
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have h4 : (Bp' * Y ^ E₂) ^ (m * m) ≤ Bp' ^ (R * R) * ∏ a, y a ^ (E₂ * R ^ 2) := by
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_right₀ hBp' (Nat.mul_le_mul hm hm)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hY ?_) (le_of_eq (Real.finsetProd_rpow _ _ (fun a _ => (hy0 a).le) _).symm)
    have : ((m * m : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      have : (m : ℝ) ≤ R := by exact_mod_cast hm
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have h5 : Bo ^ m ≤ (max 1 Bo) ^ R :=
    le_trans (pow_le_pow_left₀ hBo (le_max_right _ _) m) (pow_le_pow_right₀ (le_max_left _ _) hm)
  have hAp : 0 ≤ ∏ a, A a := Finset.prod_nonneg fun a _ => hA a
  have hyp : ∀ E : ℝ, 0 ≤ ∏ a, y a ^ E := fun E => Finset.prod_nonneg fun a _ => (Real.rpow_pos_of_pos (hy0 a) _).le
  rw [norm_mul]
  calc Y ^ C₂ * (‖∏ a, O a‖ * ‖∏ a, ∏ b, if a < b then P a b else 1‖)
      ≤ (∏ a, y a ^ |C₂|) * ((Bo ^ m * (∏ a, A a) * ∏ a, y a ^ (E₁ - e)) *
          (Bp' ^ (R * R) * ∏ a, y a ^ (E₂ * R ^ 2))) := by
        refine mul_le_mul h1 (mul_le_mul h2 (le_trans h3 h4) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg hBo _) hAp) (hyp _))) (by positivity) (hyp _)
    _ = Bo ^ m * Bp' ^ (R * R) * (∏ a, A a) * ((∏ a, y a ^ |C₂|) * (∏ a, y a ^ (E₁ - e)) * ∏ a, y a ^ (E₂ * R ^ 2)) := by
        ring
    _ = Bo ^ m * Bp' ^ (R * R) * (∏ a, A a) * ∏ a, y a ^ (-(e - (|C₂| + E₁ + E₂ * R ^ 2))) := by
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← Real.rpow_add (hy0 a), ← Real.rpow_add (hy0 a)]; congr 1; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity)) hAp) (hyp _)

end ArtinGaloisProofs.a12_s4
