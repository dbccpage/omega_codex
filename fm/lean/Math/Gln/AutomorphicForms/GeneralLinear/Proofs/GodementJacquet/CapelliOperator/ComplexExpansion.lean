import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.DeterminantOfExponential

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

variable {H : Type} [Group H] {j : GL (Fin n) ℂ →* H}

def fo (j : GL (Fin n) ℂ →* H) (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) (F : H → ℂ) : H → ℂ :=
  L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) F

theorem cap_eq (u : ℂ) (F : H → ℂ) (x : H) :
    capelli j u F x = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * fo j σ u (List.finRange n) F x := rfl

theorem iteratedCapelliFactor_cons (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) (L : List (Fin n)) (F : H → ℂ) :
    fo j σ u (b :: L) F = fun x => elementaryLieDerivative j (σ b) b (fo j σ u L F) x +
      if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * fo j σ u L F x else 0 := rfl

theorem smoothAt_iteratedCapelliFactor (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) {F : H → ℂ} (hF : SmoothAt j F) :
    SmoothAt j (fo j σ u L F) := by
  induction L with
  | nil => exact hF
  | cons b L ih =>
    rw [iteratedCapelliFactor_cons]
    have := smoothAt_linearCombination (smoothAt_elementaryDeriv ih (σ b) b) ih 1 (if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0)
    convert this using 2 with x
    split_ifs <;> ring

end GeneralLinearForms.GodementJacquet.ComplexCapelliOperatorSum
