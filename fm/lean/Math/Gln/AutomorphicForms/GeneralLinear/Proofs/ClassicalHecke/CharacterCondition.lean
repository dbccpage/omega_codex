import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterCondition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.AdelicAnalysis

theorem mul_scalar_comm₂ {n : ℕ} {R : Type} [CommRing R] (x : Rˣ) (g : GL (Fin n) R) : g * blockScalarDiagonal n x = blockScalarDiagonal n x * g := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have h1 : (blockScalarDiagonal n x : GL (Fin n) R).val = diagonal fun _ => (x : R) := by
    show (diagonal fun a : Fin n => if a.val < n then (x : R) else 1) = _
    congr 1
    funext a
    simp [a.2]
  rw [Units.val_mul, Units.val_mul, h1, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem comm {n : ℕ} (hc : AdelicGLComponentProperties ℚ n) (v : Pl ℚ) (y : GL (Fin n) (v.adicCompletion ℚ)) (κ : G ℚ n) (h : gv v κ = 1) :
    finitePlaceEmbedding v y * κ = κ * finitePlaceEmbedding v y := by
  obtain ⟨h1, h2, h3⟩ := hc.jF v y
  refine hc.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, h1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw; rw [h, one_mul, mul_one]
    · rw [h3 w hw, one_mul, mul_one]

theorem main : AdelicAnalysis.St_cmp → CharacterLevelSubspaceStable := by
  intro hc n N χ
  refine ⟨{ carrier := {Ψ | HasNebentypusLevel χ Ψ}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun Ψ => Iff.rfl, ?_⟩
  · intro a b ha hb κ c hk g
    show χ (c : ℤ) * (a (g * κ) + b (g * κ)) = a g + b g
    rw [mul_add, ha κ c hk g, hb κ c hk g]
  · intro κ c hk g
    show χ (c : ℤ) * 0 = 0
    rw [mul_zero]
  · intro t a ha κ c hk g
    show χ (c : ℤ) * (t * a (g * κ)) = t * a g
    rw [mul_left_comm, ha κ c hk g]
  · intro M hM Φ hΦ
    refine ⟨fun z κ c hk g => ?_, fun v y hv κ c hk g => ?_⟩
    · show χ (c : ℤ) * Φ (g * κ * blockScalarDiagonal (n + 1) z) = Φ (g * blockScalarDiagonal (n + 1) z)
      rw [mul_assoc, mul_scalar_comm₂, ← mul_assoc]
      exact hΦ κ c hk _
    · show χ (c : ℤ) * Φ (g * κ * finitePlaceEmbedding v y) = Φ (g * finitePlaceEmbedding v y)
      rw [hM v] at hv
      rw [mul_assoc, ← comm (hc ℚ (n + 1)) v y κ ((hk.2.2 v).2 hv), ← mul_assoc]
      exact hΦ κ c hk _

end GeneralLinearForms.Proofs₂.HeckeCharacterCondition
