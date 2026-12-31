import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalGammaFactor.LaurentPolynomials
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF}

theorem isLaurentPolynomialInCpow_congr {f g : ℂ → ℂ} (hf : IsLaurentPolynomialInCpow x f) (h : ∀ s, f s = g s) : IsLaurentPolynomialInCpow x g := by
  have : f = g := funext h
  exact this ▸ hf

theorem X_ne (s : ℂ) : (x.q : ℂ) ^ (-s) ≠ 0 := cpow_ne x _

theorem gammaFactor_eq_monomial {P Pd ε eB Bi Zi : ℂ → ℂ} (M : ℕ) (hNorm : IsNormalizedLocalFactors x P Pd ε) (hP1 : ∀ s, P s = 1)
    (B₀ Z₀ : ℂ) (k : ℤ) (hB0 : B₀ ≠ 0) (hZ0 : Z₀ ≠ 0)
    (hBi : ∀ s, Bi s = B₀ * ((x.q : ℂ) ^ (-s)) ^ k) (hZi : ∀ s, Zi s = Z₀ * ((x.q : ℂ) ^ (-s)) ^ (k + (M : ℤ)))
    (hQ : LocalCorrespondence.Quot x (fun s => P (1 / 2 + s)) Bi eB) (C : ℝ)
    (hC : ∀ s : ℂ, s.re < C → Zi s = (ε (1 / 2 + s) * P (1 / 2 + s) / Pd (1 - (1 / 2 + s))) * eB s / P (1 / 2 + s)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, ε s * P s / Pd (1 - s) = c * ((x.q : ℂ) ^ (-s)) ^ M := by
  obtain ⟨⟨p, hp0, hpP⟩, ⟨pd, hpd0, hpdP⟩, cε, j, hcε, hεj⟩ := hNorm
  obtain ⟨hLe, c1, hc1⟩ := hQ
  have heB : ∀ s, eB s = B₀ * ((x.q : ℂ) ^ (-s)) ^ k := fun s =>
    IsLaurentPolynomialInCpow.eq (x := x) hLe (laurent_monomial₂ B₀ k) c1 (fun s hs => by rw [hc1 s hs]; show Bi s * P (1 / 2 + s) = _; rw [hP1, mul_one, hBi]) s
  let F1 : ℂ → ℂ := fun s => ε (1 / 2 + s)
  let F2 : ℂ → ℂ := fun s => (Z₀ / B₀) * ((x.q : ℂ) ^ (-s)) ^ (M : ℤ) * Pd (1 - (1 / 2 + s))
  have hL1 : IsLaurentPolynomialInCpow x F1 := isLaurentPolynomialInCpow_congr (laurent_monomial₂ (cε * (((x.q : ℂ) ^ (-(1 / 2 : ℂ))) ^ j)) j) (fun s => by
    simp only [F1, hεj]
    have : -(1 / 2 + s) = -(1 / 2 : ℂ) + -s := by ring
    rw [this, Complex.cpow_add _ _ (q_ne x), mul_zpow]; ring)
  have hL2 : IsLaurentPolynomialInCpow x F2 := isLaurentPolynomialInCpow_congr (isLaurentPolynomialInCpow_mul (laurent_monomial₂ (Z₀ / B₀) (M : ℤ)) (laurent_eval_cpow_neg_sub pd (1 / 2))) (fun s => by
    simp only [F2, hpdP]
    have : 1 - (1 / 2 + s) = (1 / 2 : ℂ) - s := by ring
    rw [this])
  have hhalf : ∀ s : ℂ, s.re < C → F1 s = F2 s := by
    intro s hs
    have h := hC s hs
    rw [hZi, heB, hP1, mul_one, div_one] at h
    have hX := X_ne (x := x) s
    simp only [F1, F2]
    by_cases hd : Pd (1 - (1 / 2 + s)) = 0
    · rw [hd, div_zero, zero_mul] at h
      exact absurd h (mul_ne_zero hZ0 (zpow_ne_zero _ hX))
    · rw [zpow_add₀ hX, div_mul_eq_mul_div, eq_div_iff hd] at h
      have hk := zpow_ne_zero k hX
      apply mul_right_cancel₀ (mul_ne_zero hB0 hk)
      rw [show Z₀ / B₀ * ((x.q : ℂ) ^ (-s)) ^ (M : ℤ) * Pd (1 - (1 / 2 + s)) * (B₀ * ((x.q : ℂ) ^ (-s)) ^ k) =
        Z₀ * (((x.q : ℂ) ^ (-s)) ^ k * ((x.q : ℂ) ^ (-s)) ^ (M : ℤ)) * Pd (1 - (1 / 2 + s)) by field_simp]
      linear_combination -1 * h
  have hall : ∀ s, F1 s = F2 s := laurent_eq_of_eq_on_left_halfPlane hL1 hL2 C hhalf
  have hpd1 : pd = 1 := poly_one hpd0 (fun y hy h0 => by
    obtain ⟨s0, hs0⟩ := exists_cpow_eq (x := x) hy
    have e := hall (1 / 2 - s0)
    simp only [F1, F2, hpdP, hεj] at e
    rw [show 1 - (1 / 2 + (1 / 2 - s0)) = s0 by ring, hs0, h0, mul_zero] at e
    exact mul_ne_zero hcε (zpow_ne_zero _ (X_ne _)) e)
  have hPd : ∀ s, Pd s = 1 := fun s => by rw [hpdP, hpd1, Polynomial.eval_one]
  refine ⟨Z₀ / B₀ * ((x.q : ℂ) ^ (1 / 2 : ℂ)) ^ M,
    mul_ne_zero (div_ne_zero hZ0 hB0) (pow_ne_zero _ (cpow_ne x _)), fun s => ?_⟩
  have e := hall (s - 1 / 2)
  simp only [F1, F2, hPd] at e
  rw [show 1 / 2 + (s - 1 / 2) = s by ring] at e
  rw [hP1, hPd, mul_one, div_one, e, mul_one, zpow_natCast, show -(s - 1 / 2) = (1 / 2 : ℂ) + -s by ring,
    Complex.cpow_add _ _ (q_ne x), mul_pow]
  ring
end ArtinGaloisProofs.LaurentFunctionalEquation
