import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassicalHeckeEigenvalues
open GeneralLinearForms.ClassicalHecke GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms

theorem heckeOperator_const_mul₃ {n N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ) (c : ℂ) (ψ : GL (Fin (n + 1)) ℝ → ℂ) :
    Tm χ m (fun x => c * ψ x) = fun x => c * Tm χ m ψ x := by
  funext g
  unfold ClassicalForms.Tm
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ => by ring

theorem main : HermiteFormTriangularDet → HeckeCoprimeMultiplicative → HeckeOperatorLinear → IntegralUnipotentInvariance → HeckePrimePowerSatakeAction → HeckeMultiplierMultiplicativeBound → St_mu := by
  intro _ hT _ hU hp hP n N χ τ e M Ψ b hL hb m
  have pp : ∀ p k : ℕ, p.Prime → ¬ p ∣ N →
      Tm χ (p ^ k) (fun x => Ψ (infinitePlaceEmbedding _ e x)) = fun x => muT χ b (p ^ k) * Ψ (infinitePlaceEmbedding _ e x) := by
    intro p k h1 h2
    obtain ⟨v, a, hv, hs, h0, hba⟩ := hb p h1 h2
    rw [hp n N χ τ e M Ψ p k v a hL h1 hv h2 hs h0, (hP N χ b).2.1 p k h1, hba]
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k h1 hk =>
    intro _ hc
    exact pp p k h1 ((Nat.Prime.coprime_iff_not_dvd h1).1 (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hc))
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ _
    obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (N + 1)
    have := pp p 0 h2 (fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hL.1) h; omega)
    simpa using this
  | coprime a c ha hc hac iha ihc =>
    intro _ hN
    have a0 : a ≠ 0 := by omega
    have c0 : c ≠ 0 := by omega
    rw [hT n N χ a c _ a0 c0 hac (fun γ hγ g => hU n N χ τ e M Ψ γ g hL hγ),
      iha a0 (Nat.Coprime.coprime_dvd_left (dvd_mul_right a c) hN), heckeOperator_const_mul₃,
      ihc c0 (Nat.Coprime.coprime_dvd_left (dvd_mul_left c a) hN), (hP N χ b).1 a c hac]
    funext x
    ring

end GeneralLinearForms.Proofs₂.ClassicalHeckeEigenvalues
