import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.SecondDifference
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Ser2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem hasSum_log_series_second_difference (hN3 : N3) (hL3 : L3) (S : Sv P r) (ζ : S.K ≃+* S.K) (hζc : ∀ s, ζ (S.C.c s) = S.C.c s)
    (hζn : ∀ x, ‖ζ x‖ ≤ ‖x‖) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (q : Fin (r + 1)) (n0 : ℤ) (c0 t : ℂ_[l]) (ht : σ t = t) (hd : ‖t * c0‖ < 1)
    (h0 : PolarSecondDifference S ζ p c σ hσ (lo l (1 + S.C.c (t * c0) * DiscMonomial₂ S q n0)) = 0) :
    HasSum (fun n : ℕ => t ^ (n + 1) * (-(((n + 1 : ℕ) : ℂ_[l]))⁻¹ * (-1) ^ (n + 1) *
      (2 * c0 ^ (n + 1) - σ c0 ^ (n + 1) - σ.symm c0 ^ (n + 1)) *
      PolarCombination S ζ p c (DiscMonomial₂ S q n0 ^ (n + 1)))) 0 := by
  have hQl := bundledCover_splitting_padic_condition hL3 S
  have hσ' := galois_fixing_symm σ hσ
  have hU : U1 (1 + S.C.c (t * c0) * DiscMonomial₂ S q n0) := by
    unfold U1
    rw [add_sub_cancel_left]
    refine lt_of_le_of_lt ((S.C.nr _ ‖t * c0‖ (norm_nonneg _)).2 fun j i => ?_) hd
    rw [coeff_const_mul_expansion, coeff_discMonomial_apply]; split_ifs <;> simp <;> positivity
  have hser := ((hN3 l S.K S.C.toCe hQl).1 _ hU).2.1
  have h2 := hser.map _ (continuous_polarSecondDifference S ζ hζn p c σ hσ)
  rw [h0] at h2
  convert h2 using 1
  funext n
  simp only [Function.comp]
  have e1 : 1 - (1 + S.C.c (t * c0) * DiscMonomial₂ S q n0) = S.C.c (-(t * c0)) * DiscMonomial₂ S q n0 := by
    rw [map_neg]; ring
  have e2 : -(Ring.inverse ((n + 1 : ℕ) : S.K) * (1 - (1 + S.C.c (t * c0) * DiscMonomial₂ S q n0)) ^ (n + 1)) =
      S.C.c (-(((n + 1 : ℕ) : ℂ_[l]))⁻¹ * (-(t * c0)) ^ (n + 1)) * DiscMonomial₂ S q n0 ^ (n + 1) := by
    rw [e1, ringInverse_natCast_succ, mul_pow, ← map_pow, map_mul, map_neg]; ring
  have hte : ∀ (τ' : Au l) (h' : IsIsometryFixingField k τ'), CoeffTwist S.C.toLr τ' (DiscMonomial₂ S q n0 ^ (n + 1)) =
      DiscMonomial₂ S q n0 ^ (n + 1) := fun τ' h' => by
    rw [show CoeffTwist S.C.toLr τ' (DiscMonomial₂ S q n0 ^ (n + 1)) = CoefficientTwistRingHom S τ' h' (DiscMonomial₂ S q n0 ^ (n + 1)) from rfl,
      map_pow, coefficientTwistRingHom_apply, twist_eq_self_of_rational S τ' h' _ (discMonomial_rational S q n0)]
  rw [e2, polarSecondDifference_apply, coeffTwist_mul S.C.toLr σ hσ.1, coeffTwist_mul S.C.toLr σ.symm hσ'.1, twist_constant S σ hσ,
    twist_constant S σ.symm hσ', hte σ hσ, hte σ.symm hσ', psi_const_mul S ζ p c hζc, psi_const_mul S ζ p c hζc,
    psi_const_mul S ζ p c hζc]
  have hts : σ.symm t = t := by rw [RingEquiv.symm_apply_eq]; exact ht.symm
  simp only [map_mul, map_neg, map_pow, map_inv₀, map_natCast, ht, hts]
  ring
end Ser2
end PadicSections.G.LocalCurveModels
