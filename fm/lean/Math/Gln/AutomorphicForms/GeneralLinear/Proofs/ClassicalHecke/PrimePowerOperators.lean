import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerHeckeOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem sq_pow (p : ℝ) (hp : 0 ≤ p) (k : ℕ) : √(p ^ k) = √p ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hp k) (pow_nonneg (Real.sqrt_nonneg p) k), ← mul_pow, Real.mul_self_sqrt hp]

theorem main : ClassicalHecke.HermiteFormTriangularDet → ClassicalHecke.St_up → ClassicalHecke.St_sum → ClassicalHecke.HeckePrimePowerSatakeAction := by
  intro _ hup hsum n N χ τ e M Ψ p k v a hL hp hq hN hS h0
  funext x
  have t : ∀ C ∈ HermiteNormalForms (n + 1) (p ^ k), χ (∏ a : Fin n, C a.castSucc a.castSucc : ℕ) * Ψ (infinitePlaceEmbedding _ e (realGLOfMatrix C * x)) = χ p ^ k * Ψ (infinitePlaceEmbedding _ e x * finitePlaceEmbedding v (natMatrixToGL _ C)⁻¹) := by
    intro C hC
    rw [hup n N χ τ e M Ψ p k v C x hL hp hq hN hC, ← mul_assoc, ← map_mul, ← Nat.cast_mul, ← Fin.prod_univ_castSucc (fun a => C a a)]
    have : ∏ a, C a a = p ^ k := (Finset.mem_filter.1 hC).2.1
    rw [this, Nat.cast_pow, map_pow]
  have hp0 : (√(p : ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  have hc : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0
  unfold ClassicalForms.Tm
  rw [Finset.sum_congr rfl t, ← Finset.mul_sum, hsum (n + 1) p k v Ψ a _ hp hq hS h0]
  rw [Nat.cast_pow, sq_pow _ (Nat.cast_nonneg p), ofReal_pow, Nat.add_sub_cancel, pow_mul, inv_pow]
  field_simp

end GeneralLinearForms.Proofs₂.PrimePowerHeckeOperators
