import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.ProductNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC51W4

open Polynomial

theorem exists_pow_mul_eval_div_eq_intCast (p : ℚ[X]) : ∃ D K : ℕ, 0 < D ∧ ∀ (l : ℤ) (m : ℕ), m ≠ 0 → ∀ K', K ≤ K' →
    ∀ D' : ℕ, D ∣ D' → ∃ z : ℤ, (m : ℚ) ^ K' * D' * p.eval ((l : ℚ) / m) = z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D1, K1, hD1, h1⟩ := hp
    obtain ⟨D2, K2, hD2, h2⟩ := hq
    refine ⟨D1 * D2, max K1 K2, Nat.mul_pos hD1 hD2, fun l m hm K' hK D' hD => ?_⟩
    obtain ⟨z1, hz1⟩ := h1 l m hm K' (le_of_max_le_left hK) D' (dvd_trans (dvd_mul_right _ _) hD)
    obtain ⟨z2, hz2⟩ := h2 l m hm K' (le_of_max_le_right hK) D' (dvd_trans (dvd_mul_left _ _) hD)
    refine ⟨z1 + z2, ?_⟩
    rw [eval_add, mul_add, hz1, hz2]
    push_cast
    ring
  | monomial k c =>
    refine ⟨c.den, k, c.den_pos, fun l m hm K' hK D' hD => ?_⟩
    obtain ⟨t, rfl⟩ := hD
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
    refine ⟨(m : ℤ) ^ j * t * c.num * l ^ k, ?_⟩
    have hc : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [eval_monomial]
    push_cast
    rw [hc, div_pow, pow_add]
    have hmk : (m : ℚ) ^ k ≠ 0 := pow_ne_zero _ hm'
    field_simp

theorem exists_pow_mul_eval_div_eq_intCast_family {ι : Type} [Fintype ι] (p : ι → ℚ[X]) : ∃ D K : ℕ, 0 < D ∧
    ∀ i (l : ℤ) (m : ℕ), m ≠ 0 → ∃ z : ℤ, (m : ℚ) ^ K * D * (p i).eval ((l : ℚ) / m) = z := by
  choose D K hD h using fun i => exists_pow_mul_eval_div_eq_intCast (p i)
  exact ⟨∏ i, D i, ∑ i, K i, Finset.prod_pos fun i _ => hD i, fun i l m hm =>
    h i l m hm _ (Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _
      (Finset.dvd_prod_of_mem D (Finset.mem_univ i))⟩

theorem exists_den_rationalCurve_eval_le_pow (P : Matrix (Fin n) (Fin n) ℚ[X]) (q : ℚ[X]) : ∃ Cf : ℕ, ∀ l m : ℕ, 2 ≤ m →
    q.eval ((l : ℚ) / m) ≠ 0 → |((q.eval ((l : ℚ) / m) : ℚ) : ℝ)| ≤ 3 / 2 →
    ∃ e : ℕ, Den e ((q.eval ((l : ℚ) / m))⁻¹ • P.map (eval ((l : ℚ) / m))) ∧ e ≤ m ^ Cf := by
  obtain ⟨D, K, hD, h⟩ := exists_pow_mul_eval_div_eq_intCast_family (fun o : Option (Fin n × Fin n) => o.elim q fun p => P p.1 p.2)
  refine ⟨2 * K + 1 + 2 * D, fun l m hm hq0 hq1 => ?_⟩
  have hm0 : m ≠ 0 := by omega
  obtain ⟨N, hN⟩ := h none l m hm0
  simp only [Option.elim, Int.cast_natCast] at hN
  choose Z hZ using fun i j => h (some (i, j)) l m hm0
  simp only [Option.elim, Int.cast_natCast] at hZ
  have hs0 : (m : ℚ) ^ K * D ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hm0)) (Nat.cast_ne_zero.2 hD.ne')
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hN
    exact mul_ne_zero hs0 hq0 hN
  obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℤ, ((N.natAbs : ℕ) : ℚ) = σ * N ∧ σ * σ = 1 := by
    have habs : ((N.natAbs : ℕ) : ℚ) = |(N : ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases le_or_gt 0 N with hN' | hN'
    · exact ⟨1, by rw [habs, abs_of_nonneg (by exact_mod_cast hN')]; push_cast; ring, by norm_num⟩
    · exact ⟨-1, by rw [habs, abs_of_neg (by exact_mod_cast hN')]; push_cast; ring, by norm_num⟩
  refine ⟨N.natAbs * (m ^ K * D), ⟨?_, (σ * (m ^ K * D : ℕ)) • Matrix.of Z, ?_⟩, ?_⟩
  · exact Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hN0) (Nat.mul_ne_zero (pow_ne_zero _ hm0) hD.ne')
  · ext i j
    simp only [zq, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    rw [hσ, ← hZ i j, ← hN]
    field_simp
  · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hNR : (m : ℝ) ^ K * D * ((q.eval ((l : ℚ) / m) : ℚ) : ℝ) = N := by exact_mod_cast hN
    have hDm : (D : ℝ) ≤ (m : ℝ) ^ D := by
      have h1 : D < 2 ^ D := Nat.lt_two_pow_self
      have h2 : 2 ^ D ≤ m ^ D := Nat.pow_le_pow_left hm D
      exact_mod_cast (h1.trans_le h2).le
    have hsR : (m : ℝ) ^ K * D ≤ (m : ℝ) ^ K * (m : ℝ) ^ D :=
      mul_le_mul_of_nonneg_left hDm (by positivity)
    have hs0R : (0 : ℝ) ≤ (m : ℝ) ^ K * D := by positivity
    have habsN : ((N.natAbs : ℕ) : ℝ) = (m : ℝ) ^ K * D * |((q.eval ((l : ℚ) / m) : ℚ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← hNR, abs_mul, abs_of_nonneg hs0R]
    have key : ((N.natAbs * (m ^ K * D) : ℕ) : ℝ) ≤ ((m ^ (2 * K + 1 + 2 * D) : ℕ) : ℝ) := by
      push_cast
      rw [habsN]
      have h3 : (m : ℝ) ^ K * D * |((q.eval ((l : ℚ) / m) : ℚ) : ℝ)| * ((m : ℝ) ^ K * D)
          ≤ 2 * ((m : ℝ) ^ K * (m : ℝ) ^ D) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hq1 hs0R
        nlinarith [mul_le_mul hsR hsR hs0R (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ K * (m : ℝ) ^ D)]
      have h4 : 2 * ((m : ℝ) ^ K * (m : ℝ) ^ D) ^ 2 ≤ (m : ℝ) ^ (2 * K + 1 + 2 * D) := by
        have : (m : ℝ) ^ (2 * K + 1 + 2 * D) = m * ((m : ℝ) ^ K * (m : ℝ) ^ D) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hmR (by positivity)
      linarith
    exact_mod_cast key

theorem aeval_ratCast_eq_cast_eval (p : ℚ[X]) (r : ℚ) : aeval (r : ℂ) p = ((p.eval r : ℚ) : ℂ) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) r p
  rwa [eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ ℂ)] at this

theorem complexify_ratCast_eq_rationalCurvePoint (P : Matrix (Fin n) (Fin n) ℚ[X]) (q : ℚ[X]) (r : ℚ) :
    cx (qr ((q.eval r)⁻¹ • P.map (eval r))) = rationalCurvePoint P q (r : ℂ) := by
  ext i j
  simp only [cx, qr, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, rationalCurvePoint_apply,
    aeval_ratCast_eq_cast_eval]
  push_cast
  rfl

theorem complexify_ratCast_list_prod (l : List (Mat ℚ n)) : cx (qr l.prod) = (l.map fun T => cx (qr T)).prod := by
  induction l with
  | nil =>
    ext i j
    simp only [List.prod_nil, List.map_nil, cx, qr, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, qr_mul, complexifyMatrix_mul₂]

end lmC51W4

end MumfordTateTateForms
