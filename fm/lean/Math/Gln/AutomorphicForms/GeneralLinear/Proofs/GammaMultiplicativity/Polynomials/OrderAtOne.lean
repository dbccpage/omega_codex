import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Polynomials.Order

open Polynomial
open scoped Classical
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.PolynomialOrderOfVanishing

namespace GeneralLinearForms.Proofs₂.PolynomialOrderConstantCase

theorem main : PolynomialQuotientOrderConstantCase := by
  intro q₀ P Q α G c' C₀ a hq hP hQ h0 hC hfin hQG hG
  have hls : ls c' = io (C (c' 0)) := by
    rw [polynomialToHahn_C]
    ext e
    rw [GeneralLinearForms.Proofs₂.FirstRowTateSeries.laurentSeries_coeff_of_bddBelow (GeneralLinearForms.Proofs₂.FirstRowTateSeries.bdd_of (e₀ := 0) fun e he => hfin e (ne_of_lt he))]
    by_cases he : e = 0
    · subst he; simp
    · rw [hfin e he, HahnSeries.coeff_single_of_ne he]
  set A : ℂ[X] := (α.map fun z : ℂ => X - C (((q₀ : ℂ) * z)⁻¹)).prod with hA
  set Bp : ℂ[X] := (α.map fun z : ℂ => 1 - C z * X).prod with hB
  have hga := prod_gaI_mul_eq_io_prod_X_sub_C q₀ α h0
  have hk : 0 ≤ a + ((a.natAbs : ℕ) : ℤ) := by have := neg_abs_le a; push_cast; omega
  have s1 := sg a.natAbs a C₀ hk
  have s2 := sg α.length ((a.natAbs : ℕ) : ℤ) 1 (by positivity)
  have E : Q * (C C₀ * X ^ (a + ((a.natAbs : ℕ) : ℤ)).toNat) * A * C (c' 0) = P * Bp * (C 1 * X ^ (((a.natAbs : ℕ) : ℤ) + α.length).toNat) := by
    apply polynomialToHahn_injective
    simp only [polynomialToHahn_mul (_ * _), polynomialToHahn_mul Q, polynomialToHahn_mul P]
    rw [← s1, ← s2, ← hga]
    have hP' : io P = io Q * (HahnSeries.single a C₀ * (α.map (invGammaLaurentSeries q₀)).prod * io (C (c' 0))) := by
      rw [← hls]
      unfold io
      rw [← hQG, hG]
    rw [hP']
    ring
  have hαz : ∀ z ∈ α, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hAl := fun t => rootMultiplicity_list_prod₂ α (fun z : ℂ => X - C (((q₀ : ℂ) * z)⁻¹)) (fun z _ => X_sub_C_ne_zero _) t
  have hBl := fun t => rootMultiplicity_list_prod₂ α (fun z : ℂ => 1 - C z * X) (fun z hz => (rmB z 1 (hαz z hz) one_ne_zero).1) t
  have hXn : ∀ (r : ℂ) (i : ℕ), r ≠ 0 → (C r * X ^ i : ℂ[X]) ≠ 0 := fun r i hr => mul_ne_zero (C_ne_zero.mpr hr) (pow_ne_zero _ X_ne_zero)
  have hR : P * Bp * (C 1 * X ^ (((a.natAbs : ℕ) : ℤ) + α.length).toNat) ≠ 0 := mul_ne_zero (mul_ne_zero hP (hBl 0).1) (hXn 1 _ one_ne_zero)
  intro t ht
  have hti : t⁻¹ ≠ 0 := inv_ne_zero ht
  have hX0 : ∀ (r : ℂ) (i : ℕ), r ≠ 0 → (C r * X ^ i : ℂ[X]).rootMultiplicity t⁻¹ = 0 := fun r i hr =>
    rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_mul, eval_C, eval_pow, eval_X]; exact mul_ne_zero hr (pow_ne_zero _ hti))
  have hm := congrArg (rootMultiplicity t⁻¹) E
  rw [rootMultiplicity_mul (by rw [E]; exact hR), rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hQ (hXn _ _ hC)) (hAl 0).1), rootMultiplicity_mul (mul_ne_zero hQ (hXn _ _ hC)), hX0 _ _ hC, rootMultiplicity_C,
    rootMultiplicity_mul hR, rootMultiplicity_mul (mul_ne_zero hP (hBl 0).1), hX0 _ _ one_ne_zero, (hAl _).2, (hBl _).2,
    cnt α _ (t / q₀) (fun z hz => rmA q₀ hq z t (hαz z hz) ht), cnt α _ t (fun z hz => (rmB z t (hαz z hz) ht).2)] at hm
  omega

end GeneralLinearForms.Proofs₂.PolynomialOrderConstantCase
