import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.PowerSeriesIdentity

open Filter Complex Polynomial
open scoped Classical Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {n : ℕ}

theorem fam (A : ℕ → (Fin n → ℂ) → ℂ) (K : ℕ) (P Q : Fin n → ℂ[X]) (lam : ℂ) (D : Set (Fin n → ℂ)) (hl : lam ≠ 0) (hQ : ∀ j, Q j ≠ 0)
    (hA : ∀ ν, LPf (A ν)) (hD : D ⊆ Tor n) (hZ : IsZariskiDenseSet D)
    (h : ∀ β ∈ D, (∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ → Summable fun ν => A ν β * x ^ ν) ∧ ∃ c₀, GammaPolynomialIdentity lam (fun x => (x ^ K)⁻¹ * ∑' ν, A ν β * x ^ ν) P Q β c₀) :
    ∃ e : ℕ, ∀ β ∈ Tor n, ∃ c : ℂ, (ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk (fun μ => A μ β) = ((C c * X ^ e * ScaledPolynomialProduct₂ Q lam β : ℂ[X]) : PowerSeries ℂ) := by
  by_cases hall : ∀ ν, ∀ β ∈ Tor n, PowerSeries.coeff ν ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) = 0
  · exact ⟨0, fun β hβ => ⟨0, by ext ν; rw [hall ν β hβ]; simp⟩⟩
  rw [not_forall] at hall
  refine ⟨Nat.find hall, fun β hβ => ?_⟩
  have hmin : ∀ ν < Nat.find hall, ∀ β ∈ Tor n, PowerSeries.coeff ν ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) = 0 :=
    fun ν hν => not_not.1 (Nat.find_min hall hν)
  have hspec := Nat.find_spec hall
  generalize Nat.find hall = e at hmin hspec ⊢
  have key : ∀ ν, ∀ β ∈ Tor n, (ScaledPolynomialProduct₂ Q lam β).coeff 0 * PowerSeries.coeff (e + ν) ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) -
      PowerSeries.coeff e ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) * (ScaledPolynomialProduct₂ Q lam β).coeff ν = 0 := by
    intro ν
    refine (lp_dom hD hZ (t_lp P lam A hA e) (lp_sub (lp_mul (scaledPolynomialProduct_coeff_laurent Q lam 0) (t_lp P lam A hA (e + ν))) (lp_mul (t_lp P lam A hA e) (scaledPolynomialProduct_coeff_laurent Q lam ν)))
      fun β hβ => ?_).resolve_left hspec
    obtain ⟨⟨ρ, hρ, hs⟩, c₀, hI⟩ := h β hβ
    obtain ⟨a, b, i, c, hps⟩ := powerSeries_eq_of_identity (fun μ => A μ β) K P Q lam β ρ hρ hs c₀ hI
    exact shape _ _ a b _ c (pow_ne_zero _ hl) (scaledPolynomialProduct_coeff_zero_ne_zero Q lam β hl hQ (hD hβ)) hps e (fun ν hν => hmin ν hν β (hD hβ)) ν
  have q0 := scaledPolynomialProduct_coeff_zero_ne_zero Q lam β hl hQ hβ
  refine ⟨PowerSeries.coeff e ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) / (ScaledPolynomialProduct₂ Q lam β).coeff 0, ?_⟩
  ext N
  rw [Polynomial.coeff_coe, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hN : e ≤ N
  · rw [if_pos hN]
    obtain ⟨ν, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Nat.add_sub_cancel_left]
    have := key ν β hβ
    field_simp
    linear_combination this
  · rw [if_neg hN, mul_zero]; exact hmin N (by omega) β hβ

theorem main : St_ext := by
  intro n A K P Q lam D hl _ hQ hA hD hZ h β hβ ⟨ρ, hρ, hs⟩
  obtain ⟨e, he⟩ := fam A K P Q lam D hl hQ hA hD hZ h
  obtain ⟨c, hc⟩ := he β hβ
  exact identity_of_powerSeries_eq (fun μ => A μ β) K P Q lam hl β ρ hρ hs c e hc

end GeneralLinearForms.Proofs₂.RationalSeriesExtension
