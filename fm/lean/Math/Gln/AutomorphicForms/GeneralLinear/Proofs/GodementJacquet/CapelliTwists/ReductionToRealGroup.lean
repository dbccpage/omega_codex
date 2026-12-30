import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.IteratedOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.RealCoordinate
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.LocalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv ex)

section grp
variable {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H)

def capelliTermOperatorAlong (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) (F : H → ℂ) : H → ℂ :=
  L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) F

theorem lie_R (X : Matrix (Fin n) (Fin n) ℝ) (F : H → ℂ) (g : H) (h : GL (Fin n) ℝ) :
    lie j X F (g * j h) = lie (MonoidHom.id _) X (fun h' => F (g * j h')) h := by
  unfold lie
  simp only [map_mul, mul_assoc, MonoidHom.id_apply]

theorem dE_apply_mul_eq_dE_id (a b : Fin n) (F : H → ℂ) (g : H) (h : GL (Fin n) ℝ) :
    elementaryLieDerivative j a b F (g * j h) = elementaryLieDerivative (MonoidHom.id _) a b (fun h' => F (g * j h')) h := by
  unfold elementaryLieDerivative
  rw [lie_R, lie_R]

theorem capelliTermOperatorAlong_mul_eq_fo (σ : Equiv.Perm (Fin n)) (u : ℂ) (L : List (Fin n)) (F : H → ℂ) (g : H) :
    (fun h => capelliTermOperatorAlong j σ u L F (g * j h)) = fo σ u L (fun h => F (g * j h)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [fo_cons_eq_dE_add, ← ih]
    funext h
    show elementaryLieDerivative j (σ b) b (capelliTermOperatorAlong j σ u L F) (g * j h) + _ = _
    rw [dE_apply_mul_eq_dE_id]
    rfl

theorem cap_R (u : ℂ) (F : H → ℂ) (g : H) :
    capelli j u F g = capelli (MonoidHom.id _) u (fun h => F (g * j h)) 1 := by
  rw [cap_eq]
  show ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * capelliTermOperatorAlong j σ u (List.finRange n) F g = _
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← congrFun (capelliTermOperatorAlong_mul_eq_fo j σ u _ F g) 1]
  simp only [map_one, mul_one]

theorem smo_apply_mul_of_smoothAt {F : H → ℂ} (hF : SmoothAt j F) (g : H) : IsSmoothOnRealGroup fun h => F (g * j h) := by
  intro h0
  obtain ⟨Φ, h1, h2⟩ := hF (g * j h0)
  refine ⟨Φ, h1, fun h => ?_⟩
  simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]
  exact h2 h
end grp

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {n : ℕ}

end GeneralLinearForms.GodementJacquet.RealDeterminantSmooth
