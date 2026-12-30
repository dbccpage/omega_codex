import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiLocalElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.CoefficientBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Places.ResidueCardinality
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k]

def zu (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) : (Ad k)ˣ := GeneralLinearGroup.det (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ) : G k 1)

theorem dia_zu_eq_jFin_dia (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (i n : ℕ) : (blockScalarDiagonal i (zu u ϖ) : G k n) = finitePlaceEmbedding u (blockScalarDiagonal i ϖ) := by
  apply Units.ext
  ext a b
  simp only [blockScalarDiagonal, zu, finitePlaceEmbedding, emb, GeneralLinearGroup.val_det_apply, Matrix.det_unique, Units.coe_map, MonoidHom.coe_coe,
    MonoidHom.coe_mk, OneHom.coe_mk, diagonal_apply, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, one_apply]
  by_cases h : a = b
  · subst h; by_cases h' : a.val < i <;> simp [h']
  · simp [h]

theorem place (hB : ConverseTheoremPreliminaries.St_base) (hS : ConverseTheoremPreliminaries.St_sim) (S' : Finset (Pl k)) (i : ℕ) (hi : 0 < i) :
    ∃ u ∉ S', ∃ ϖ, Unif u ϖ ∧ 0 < -lnd (blockScalarDiagonal i (zu u ϖ) : G k i) := by
  haveI := (hS k).2.2
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset S'
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists u
  refine ⟨u, hu, ϖ, hϖ, ?_⟩
  rw [GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (hB.ln k) (hB.mat (Ad k) i), zu,
    GeneralLinearForms.Proofs₂.AsaiPeriod.ln_det_jFin_dia_eq_neg_mul_log (hB.bas k) (hB.cmp k 1) u ϖ 1 hϖ]
  have h1 : 0 < Real.log (q u) := Real.log_pos (GeneralLinearForms.Proofs₂.ResidueCardinalityGtOne.one_lt_q u)
  have h2 : (0 : ℝ) < i := by exact_mod_cast hi
  push_cast; nlinarith

end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
