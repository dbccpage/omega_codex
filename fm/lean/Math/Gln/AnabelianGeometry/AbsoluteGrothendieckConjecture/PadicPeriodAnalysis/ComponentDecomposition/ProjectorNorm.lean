import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.MahlerCoefficients

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

theorem pow_le_pow_one_add_div {s P : ℝ} {q : ℕ} (hq : 0 < q) (hs : 1 ≤ s) (hsq : s ^ q ≤ P) (n : ℕ) :
    s ^ n ≤ P ^ (1 + n / q) := by
  have hP : 1 ≤ P := (one_le_pow₀ hs).trans hsq
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  calc s ^ n = (s ^ q) ^ (n / q) * s ^ (n % q) := by
        conv_lhs => rw [hn]
        rw [pow_add, pow_mul]
    _ ≤ P ^ (n / q) * P :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg (by linarith) _) hsq _)
          ((pow_le_pow_right₀ hs (Nat.mod_lt n hq).le).trans hsq)
          (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    _ = P ^ (1 + n / q) := by rw [pow_add, pow_one, mul_comm]

theorem binomialProjectorBound_thm : binomialProjectorBound := by
  intro C _ _ V _ _ _ p hp hpn k g D s hs hsq hD v hfin a
  set q := p ^ k with hqdef
  have hq : 0 < q := pow_pos hp.pos k
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set c : (Fin g → ℕ) → C := fun I =>
    ((mvMahlerCoeff (congrClassIndicator q a : (Fin g → ℤ) → ℤ) I : ℤ) : C) with hc
  have hcI : ∀ I, ‖c I‖ ≤ ((p : ℝ) ^ (∑ i, I i / q))⁻¹ := by
    intro I
    obtain ⟨t, ht⟩ := indicatorMahlerCoeffDvd_thm p hp k g a I
    have : c I = (p : C) ^ (∑ i, I i / q) * (t : C) := by
      simp only [hc, ← hqdef] at ht ⊢
      rw [ht]; push_cast; ring
    rw [this, norm_mul, norm_pow, hpn, inv_pow]
    calc ((p : ℝ) ^ (∑ i, I i / q))⁻¹ * ‖(t : C)‖ ≤ ((p : ℝ) ^ (∑ i, I i / q))⁻¹ * 1 := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one C t
      _ = _ := mul_one _
  have hsI : ∀ I : Fin g → ℕ, s ^ (∑ i, I i) ≤ (p : ℝ) ^ g * (p : ℝ) ^ (∑ i, I i / q) := by
    intro I
    rw [← Finset.prod_pow_eq_pow_sum, ← pow_add]
    have : g + ∑ i, I i / q = ∑ i : Fin g, (1 + I i / q) := by
      rw [Finset.sum_add_distrib]; simp
    rw [this, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (by linarith) _)
      (fun i _ => pow_le_pow_one_add_div hq hs hsq (I i))
  have hterm : ∀ I, ‖c I • D I v‖ ≤ (p : ℝ) ^ g * ‖v‖ := by
    intro I
    have hpos : (0 : ℝ) < (p : ℝ) ^ (∑ i, I i / q) := pow_pos hp0 _
    calc ‖c I • D I v‖ ≤ ‖c I‖ * ‖D I v‖ := norm_smul_le _ _
      _ ≤ ((p : ℝ) ^ (∑ i, I i / q))⁻¹ * (s ^ (∑ i, I i) * ‖v‖) :=
          mul_le_mul (hcI I) (hD I v) (norm_nonneg _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((p : ℝ) ^ (∑ i, I i / q))⁻¹ * (((p : ℝ) ^ g * (p : ℝ) ^ (∑ i, I i / q)) * ‖v‖) := by
          gcongr; exact hsI I
      _ = (p : ℝ) ^ g * ‖v‖ := by field_simp
  have hsupp : (Function.support fun I => c I • D I v) ⊆ (hfin.toFinset : Set (Fin g → ℕ)) := by
    intro I hI
    simp only [Function.mem_support, Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hI ⊢
    intro h0; exact hI (by rw [h0, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg hp0.le _) (norm_nonneg _)) fun I _ => hterm I

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
