import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowUnfolding

open Filter Complex Polynomial
open scoped Classical
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.FirstRowTateSeries

theorem laurentSeries_coeff_of_bddBelow {a : ℤ → ℂ} (h : BddBelow (Function.support a)) (e : ℤ) : (ls a).coeff e = a e := by
  unfold ls; rw [dif_pos h]; rfl

theorem bdd_of {a : ℤ → ℂ} {e₀ : ℤ} (h : ∀ e < e₀, a e = 0) : BddBelow (Function.support a) :=
  ⟨e₀, fun e he => by by_contra hlt; exact he (h e (not_le.1 hlt))⟩

theorem cauchy {a b : ℤ → ℂ} (ha : BddBelow (Function.support a)) (hb : BddBelow (Function.support b)) (e : ℤ) :
    (ls a * ls b).coeff e = ∑ᶠ e₁ : ℤ, a e₁ * b (e - e₁) := by
  rw [HahnSeries.coeff_mul]
  have hsub : (Function.support fun e₁ : ℤ => a e₁ * b (e - e₁)) ⊆
      ((Finset.addAntidiagonal (ls a).isPWO_support (ls b).isPWO_support e).image Prod.fst : Finset ℤ) := by
    intro e₁ h1
    have h2 : a e₁ ≠ 0 := left_ne_zero_of_mul h1
    have h3 : b (e - e₁) ≠ 0 := right_ne_zero_of_mul h1
    rw [Finset.coe_image]
    exact ⟨(e₁, e - e₁), Finset.mem_coe.2 (Finset.mem_addAntidiagonal.2 ⟨by simpa [laurentSeries_coeff_of_bddBelow ha] using h2, by simpa [laurentSeries_coeff_of_bddBelow hb] using h3, by simp⟩), rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have := (Finset.mem_addAntidiagonal.1 hp).2.2
    rw [laurentSeries_coeff_of_bddBelow ha, laurentSeries_coeff_of_bddBelow hb, show e - p.1 = p.2 by omega]
  · intro p hp p' hp' h
    have h1 := (Finset.mem_addAntidiagonal.1 hp).2.2
    have h2 := (Finset.mem_addAntidiagonal.1 hp').2.2
    exact Prod.ext h (by have : p.1 = p'.1 := h; omega)

theorem tate_ser (q : ℝ) (z : ℂ) (d : ℤ) (hq : 1 < q) (hz : z ≠ 0) :
    ls (fun e₁ : ℤ => z ^ e₁ * (if d ≤ e₁ then 1 - (q : ℂ)⁻¹ else if e₁ + 1 = d then -(q : ℂ)⁻¹ else 0)) = HahnSeries.single d (z ^ d) * invGammaLaurentSeries q z := by
  set W : ℤ → ℂ := fun e₁ : ℤ => z ^ e₁ * (if d ≤ e₁ then 1 - (q : ℂ)⁻¹ else if e₁ + 1 = d then -(q : ℂ)⁻¹ else 0) with hW
  have hWb : BddBelow (Function.support W) := bdd_of (e₀ := d - 1) fun e he => by
    simp only [hW]; rw [if_neg (by omega), if_neg (by omega), mul_zero]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hne : (1 - HahnSeries.single 1 z : LaurentSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
    simp [HahnSeries.coeff_single] at this
  have key : ls W * (1 - HahnSeries.single 1 z) = HahnSeries.single d (z ^ d) * (1 - HahnSeries.single (-1) ((q * z)⁻¹)) := by
    rw [mul_sub, mul_sub, mul_one, mul_one, HahnSeries.single_mul_single]
    ext e
    have h1 : (ls W * HahnSeries.single 1 z).coeff e = W (e - 1) * z := by
      have := HahnSeries.coeff_mul_single_add (x := ls W) (r := z) (a := e - 1) (b := 1)
      rw [sub_add_cancel] at this
      rw [this, laurentSeries_coeff_of_bddBelow hWb]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, h1, laurentSeries_coeff_of_bddBelow hWb, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp only [hW]
    have hz1 : ∀ e : ℤ, z ^ (e - 1) * z = z ^ e := fun e => by rw [← zpow_add_one₀ hz, sub_add_cancel]
    rcases lt_trichotomy e (d - 1) with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have : z ^ d = z ^ e * z := by rw [← zpow_add_one₀ hz]; congr 1; omega
      rw [this]; field_simp; ring
    · rcases eq_or_lt_of_le (show d ≤ e by omega) with h' | h'
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        subst h'
        have := hz1 d
        linear_combination ((q : ℂ)⁻¹) * this
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have := hz1 e
        linear_combination (-(1 - (q : ℂ)⁻¹)) * this
  unfold invGammaLaurentSeries
  rw [← mul_assoc, ← key, mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem main : CauchyProductTateSeries := by
  intro q z κ d B T hq hz hB hT
  obtain ⟨e₀, he₀⟩ := hB
  have hBb := bdd_of he₀
  set W : ℤ → ℂ := fun e₁ : ℤ => z ^ e₁ * (if d ≤ e₁ then 1 - (q : ℂ)⁻¹ else if e₁ + 1 = d then -(q : ℂ)⁻¹ else 0) with hW
  have hWb : BddBelow (Function.support W) := bdd_of (e₀ := d - 1) fun e he => by
    simp only [hW]; rw [if_neg (by omega), if_neg (by omega), mul_zero]
  have hTb : BddBelow (Function.support T) := bdd_of (e₀ := d - 1 + e₀) fun e he => by
    rw [hT e, finsum_eq_zero_of_forall_eq_zero, mul_zero]
    intro e₁
    by_cases h1 : e₁ < d - 1
    · rw [if_neg (by omega), if_neg (by omega)]; simp
    · rw [he₀ (e - e₁) (by omega), mul_zero]
  have e1 : HahnSeries.single d (κ * z ^ d) = HahnSeries.single (0 : ℤ) κ * HahnSeries.single d (z ^ d) := by
    rw [HahnSeries.single_mul_single, zero_add]
  rw [e1, mul_assoc (HahnSeries.single (0 : ℤ) κ), ← tate_ser q z d hq hz, mul_assoc]
  ext e
  have := HahnSeries.coeff_single_mul_add (r := κ) (x := ls W * ls B) (a := e) (b := 0)
  rw [add_zero] at this
  rw [this, laurentSeries_coeff_of_bddBelow hTb, cauchy hWb hBb, hT e]

end GeneralLinearForms.Proofs₂.FirstRowTateSeries
