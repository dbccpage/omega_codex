import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.UnipotentDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.LocalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.NewformTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.NewformConstruction GeneralLinearForms.Proofs₂.ClassLocalFactorisation

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def lp (l : Fin n → ℤ) : Fin (n + 1) → ℤ := fun i => if h : i.val < n then l ⟨i, h⟩ else 0
def le0 (m : ℕ) (e : ℤ) : Fin m → ℤ := fun i => if i.val = 0 then e else 0

theorem up_dg_zpow_eq_dg_lp (MK : MatApi (v.adicCompletion k) (n + 1)) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : up n.le_succ (dg fun i => ϖ ^ l i) = dg fun i => ϖ ^ lp l i := by
  rw [blockEmbedding_succ_diagonal_eq_diagonal MK]
  congr 1
  funext i
  unfold lp
  split_ifs <;> simp

theorem dg_zpow_le0_eq_dia_one (m : ℕ) (ϖ : (v.adicCompletion k)ˣ) (e : ℤ) : (dg fun i : Fin m => ϖ ^ le0 m e i) = blockScalarDiagonal 1 (ϖ ^ e) := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext a
  unfold le0
  by_cases h : a.val = 0
  · simp [h]
  · have : ¬ a.val < 1 := by omega
    simp [h, this]

theorem lp_le0 (hn : 0 < n) {l : Fin n → ℤ} {e : ℤ} (h : lp l = le0 (n + 1) e) : l = le0 n e := by
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  unfold lp le0 at this
  rw [dif_pos i.2] at this
  exact this

theorem sum_firstCoordinateWeight (hn : 0 < n) (e : ℤ) : ∑ i, le0 n e i = e := by
  unfold le0
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg (fun e' => hb (Fin.ext e'))]
  · intro h; exact absurd (Finset.mem_univ _) h

end GeneralLinearForms.Proofs₂.NewformTheorem
