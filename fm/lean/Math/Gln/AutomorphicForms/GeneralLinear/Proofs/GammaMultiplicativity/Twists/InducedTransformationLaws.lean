import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.LowerBlockEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedTransformationLaws
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem listCharacter_apply_one (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (j : ℕ) : chL L j 1 = 1 := by
  unfold chL LocalZetaFunction.chX IwahoriForms.chU
  simp

theorem fac_one (L : List (CharactersOfLevelTrivialAt v ϖ t × ℂ)) (j : ℕ) (x : ℝ) : chL L j 1 * ((‖((1 : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ x : ℝ) : ℂ) = 1 := by
  rw [listCharacter_apply_one]; simp

theorem diagonal_const_one₂ {R : Type} [CommRing R] : (dg fun _ : Fin n => (1 : Rˣ)) = 1 := by
  apply Units.ext
  show (diagonal fun _ : Fin n => ((1 : Rˣ) : R)) = 1
  simp

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin n) R) := fun a b _ => by
  show (1 : Matrix (Fin n) (Fin n) R) a b = _
  rw [Matrix.one_apply]

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → St_inR := by
  intro _ _ k _ _ v ϖ t n i l h L F' _ hI
  refine ⟨fun r g => ?_, fun τ g => ?_⟩
  · have := hI (lo h (uni r)) (fun _ => 1) g (GeneralLinearForms.Proofs₂.GammaInductiveStep.lo_uni h r).1
    rw [diagonal_const_one₂, mul_one, Finset.prod_eq_one (fun (j : Fin n) _ => fac_one L j.val (((n : ℝ) - 1) / 2 - j.val)), one_mul] at this
    exact this
  · have := hI 1 (fun j => if j.val = i then τ else 1) g uni_one
    rw [one_mul] at this
    have hi : i < n := by omega
    unfold ai
    rw [this, Finset.prod_eq_single (⟨i, hi⟩ : Fin n) (fun j _ hj => by
      have : j.val ≠ i := fun e => hj (Fin.ext e)
      rw [if_neg this]; exact fac_one L j _) (fun hh => absurd (Finset.mem_univ _) hh)]
    rw [if_pos rfl]
    congr 2
    unfold chL LocalZetaFunction.chX IwahoriForms.chU
    congr 2
    exact List.getD_map L ((1, 1) : CharactersOfLevelTrivialAt v ϖ t × ℂ) Prod.snd

end GeneralLinearForms.Proofs₂.InducedTransformationLaws
