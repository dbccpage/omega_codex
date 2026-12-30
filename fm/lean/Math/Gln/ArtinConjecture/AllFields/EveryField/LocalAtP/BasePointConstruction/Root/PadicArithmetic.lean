import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Interpolation
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open PowerSeries

section Ring
variable {R : Type} [CommRing R] {n : ℕ}

theorem eval_eq_fin_sum (P : Polynomial R) (hP : P.natDegree ≤ n) (x : R) :
    P.eval x = ∑ i : Fin (n + 1), P.coeff i.1 * x ^ i.1 := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by omega)]
  exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * x ^ i) (n + 1)).symm

theorem lagrange_fix (u w : Fin (n + 1) → R) (isF : Fin (n + 1) → Prop) [DecidablePred isF]
    (A : Polynomial R) (hA : A.natDegree ≤ n)
    (hw : ∀ x, isF x → A.eval (u x) = w x) (hw0 : ∀ y, ¬ isF y → w y = 0)
    (γ : Fin (n + 1) → R) (hγ : ∀ y, ¬ isF y → γ y * ∏ z ∈ Finset.univ.erase y, (u y - u z) = - A.eval (u y)) :
    ∃ P : Polynomial R, P.natDegree ≤ n ∧
      (∀ i, P.coeff i = A.coeff i + ∑ y ∈ Finset.univ.filter (fun y => ¬ isF y),
        γ y * (∏ z ∈ Finset.univ.erase y, (Polynomial.X - Polynomial.C (u z))).coeff i) ∧
      ∀ x, P.eval (u x) = w x := by
  let L : Fin (n + 1) → Polynomial R := fun y => ∏ z ∈ Finset.univ.erase y, (Polynomial.X - Polynomial.C (u z))
  have hL : ∀ y, (L y).natDegree ≤ n := by
    intro y
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ => Polynomial.natDegree_X_sub_C_le (u z)).trans ?_
    simp
  have hLe : ∀ y x, (L y).eval (u x) = ∏ z ∈ Finset.univ.erase y, (u x - u z) := by
    intro y x; simp [L, Polynomial.eval_prod]
  refine ⟨A + ∑ y ∈ Finset.univ.filter (fun y => ¬ isF y), Polynomial.C (γ y) * L y, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le hA ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hL y)
  · intro i
    simp [L, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  · intro x
    simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hLe]
    by_cases hx : isF x
    · rw [Finset.sum_eq_zero, add_zero, hw x hx]
      intro y hy
      have hyx : y ≠ x := fun e => (Finset.mem_filter.1 hy).2 (e ▸ hx)
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyx.symm, Finset.mem_univ x⟩) (sub_self _), mul_zero]
    · rw [Finset.sum_eq_single x, hγ x hx, hw0 x hx, add_neg_cancel]
      · intro y _ hyx
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hyx, Finset.mem_univ x⟩) (sub_self _), mul_zero]
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) h

theorem prod_dvd_pow {ι : Type} (s : Finset ι) (f : ι → R) (μ : R) (q : ℕ) (h : ∀ z ∈ s, f z ∣ μ ^ q) :
    ∏ z ∈ s, f z ∣ μ ^ (q * s.card) := by
  rw [pow_mul, ← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

end Ring

section Series
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ : Type}

theorem isUnit_of_cc {g : MvPowerSeries σ k} (h : MvPowerSeries.constantCoeff g ≠ 0) : IsUnit g :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)

theorem binom_unit_form (φ : ℤ_[p] →+* k) (β0 : ℤ_[p]) (j : ℕ) {f : MvPowerSeries σ k}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f ((binomialSeries ℤ_[p] (β0 * (p : ℤ_[p]) ^ j)).map φ) =
      PowerSeries.subst (f ^ (p ^ j)) ((binomialSeries ℤ_[p] β0).map φ) := by
  rw [← binom_subst_comp φ β0 _ hf, binom_subst_pow_char φ j hf, add_sub_cancel_left]

theorem binom_pow_dvd (φ : ℤ_[p] →+* k) {β0 : ℤ_[p]} (hβ0 : IsUnit β0) (j : ℕ) {f : MvPowerSeries σ k}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f ((binomialSeries ℤ_[p] (β0 * (p : ℤ_[p]) ^ j)).map φ) - 1 ∣ f ^ (p ^ j) := by
  rw [← binom_subst_comp φ β0 _ hf, binom_subst_pow_char φ j hf, add_sub_cancel_left]
  have hf' : MvPowerSeries.constantCoeff (f ^ (p ^ j)) = 0 := by
    rw [map_pow, hf, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨w, hw, e⟩ := binom_subst_sub_one φ β0 hf'
  rw [e]
  have hu : IsUnit w := isUnit_of_cc (by rw [hw]; exact (hβ0.map φ).ne_zero)
  exact ⟨↑hu.unit⁻¹, by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

omit [CharP k p] in
theorem binom_sub_dvd (φ : ℤ_[p] →+* k) {β0 : ℤ_[p]} (hβ0 : IsUnit β0) {Y Y' : MvPowerSeries σ k}
    (hY : MvPowerSeries.constantCoeff Y = 0) (hY' : MvPowerSeries.constantCoeff Y' = 0) :
    PowerSeries.subst Y ((binomialSeries ℤ_[p] β0).map φ) - PowerSeries.subst Y' ((binomialSeries ℤ_[p] β0).map φ) ∣
      Y - Y' := by
  obtain ⟨e, hc, -, he⟩ := interp_nodes (m := 1) ((binomialSeries ℤ_[p] β0).map φ - 1) ![Y, Y']
    (fun j => by fin_cases j <;> simp [hY, hY'])
  have h0 := he 0
  have h1 := he 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp [Fin.sum_univ_succ] at h0 h1
  have hs : ∀ Z : MvPowerSeries σ k, MvPowerSeries.constantCoeff Z = 0 →
      PowerSeries.subst Z ((binomialSeries ℤ_[p] β0).map φ - 1) = PowerSeries.subst Z ((binomialSeries ℤ_[p] β0).map φ) - 1 := by
    intro Z hZ
    rw [← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero hZ), map_sub, map_one]
  rw [hs Y hY] at h0
  rw [hs Y' hY'] at h1
  have hu : IsUnit (e 1) := isUnit_of_cc (by
    rw [hc 1]
    simp only [Fin.val_one, map_sub, coeff_map, binomialSeries_coeff, Ring.choose_one_right, smul_eq_mul, mul_one,
      PowerSeries.coeff_one, one_ne_zero, if_false, sub_zero]
    exact (hβ0.map φ).ne_zero)
  refine ⟨↑hu.unit⁻¹, ?_⟩
  have : PowerSeries.subst Y ((binomialSeries ℤ_[p] β0).map φ) - PowerSeries.subst Y' ((binomialSeries ℤ_[p] β0).map φ) =
      e 1 * (Y - Y') := by linear_combination h1 - h0
  rw [this, mul_comm (e 1), mul_assoc, IsUnit.mul_val_inv, mul_one]

theorem sub_dvd_of {u v Z t : MvPowerSeries σ k} (hu : u ∣ Z) (hv : v = Z * t) (ht : MvPowerSeries.constantCoeff t = 0) :
    u - v ∣ u := by
  obtain ⟨r, hr⟩ := hu
  have hU : IsUnit (1 - r * t) := isUnit_of_cc (by simp [ht])
  refine ⟨↑hU.unit⁻¹, ?_⟩
  have : u - v = u * (1 - r * t) := by rw [hv, hr]; ring
  rw [this, mul_assoc, IsUnit.mul_val_inv, mul_one]

end Series

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP

variable {p : ℕ} [Fact p.Prime]

theorem split_tau {c' b : ℤ_[p]} {N3 : ℕ} (hN : 1 ≤ N3) (hb : b ≠ 0) (h : (N3 : ℝ) * ‖c'‖ ≤ ‖b‖) :
    ∃ kk : ℕ, ∃ c0 : ℤ_[p], N3 ≤ p ^ kk ∧ c' = c0 * ((p : ℤ_[p]) ^ kk * b) := by
  by_cases hc : c' = 0
  · exact ⟨N3, 0, (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le, by simp [hc]⟩
  have e1 := PadicInt.unitCoeff_spec hc
  have e2 := PadicInt.unitCoeff_spec hb
  rw [PadicInt.norm_eq_zpow_neg_valuation hc, PadicInt.norm_eq_zpow_neg_valuation hb] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h2 : (N3 : ℝ) ≤ (p : ℝ) ^ ((c'.valuation : ℤ) - b.valuation) := by
    have hpos : (0 : ℝ) < (p : ℝ) ^ (c'.valuation : ℤ) := zpow_pos hp0 _
    calc (N3 : ℝ) = N3 * (p : ℝ) ^ (-(c'.valuation : ℤ)) * (p : ℝ) ^ (c'.valuation : ℤ) := by
          rw [mul_assoc, ← zpow_add₀ hp0.ne', neg_add_cancel, zpow_zero, mul_one]
      _ ≤ (p : ℝ) ^ (-(b.valuation : ℤ)) * (p : ℝ) ^ (c'.valuation : ℤ) := mul_le_mul_of_nonneg_right h hpos.le
      _ = _ := by rw [← zpow_add₀ hp0.ne']; ring_nf
  have hle : b.valuation ≤ c'.valuation := by
    by_contra hlt
    push Not at hlt
    have h3 : (p : ℝ) ^ ((c'.valuation : ℤ) - b.valuation) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
    have h4 : (1 : ℝ) ≤ N3 := by exact_mod_cast hN
    linarith
  refine ⟨c'.valuation - b.valuation, ↑(PadicInt.unitCoeff hc) * ↑(PadicInt.unitCoeff hb)⁻¹, ?_, ?_⟩
  · have : (p : ℝ) ^ ((c'.valuation : ℤ) - b.valuation) = ((p ^ (c'.valuation - b.valuation) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← zpow_natCast, Nat.cast_sub hle]
    exact_mod_cast h2.trans this.le
  · have hpp : (p : ℤ_[p]) ^ c'.valuation = (p : ℤ_[p]) ^ (c'.valuation - b.valuation) * (p : ℤ_[p]) ^ b.valuation := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hu : (↑(PadicInt.unitCoeff hb)⁻¹ : ℤ_[p]) * ↑(PadicInt.unitCoeff hb) = 1 := Units.inv_mul _
    linear_combination e1 + (↑(PadicInt.unitCoeff hc) : ℤ_[p]) * hpp -
      ((↑(PadicInt.unitCoeff hc) : ℤ_[p]) * ↑(PadicInt.unitCoeff hb)⁻¹ * (p : ℤ_[p]) ^ (c'.valuation - b.valuation)) * e2 -
      ((↑(PadicInt.unitCoeff hc) : ℤ_[p]) * (p : ℤ_[p]) ^ (c'.valuation - b.valuation) * (p : ℤ_[p]) ^ b.valuation) * hu

end ArtinAllFieldsProofs.GrowthAtP
end
end
