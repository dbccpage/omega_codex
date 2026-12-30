import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TranslateSpanFunctional
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriDualLocalEmbedding
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem ent {R : Type} [CommRing R] {n : ℕ} (y : GL (Fin n) R) (a b : Fin n) : (wl n * transposeInverse₃ y * wl n).val a b = y⁻¹.val (Fin.rev b) (Fin.rev a) := by
  have h1 : ∀ c d : Fin n, (wl n : GL (Fin n) R).val c d = if Fin.rev c = d then 1 else 0 := fun c d => by
    simp [wl, Matrix.one_apply]
  have h2 : ∀ c d : Fin n, (transposeInverse₃ y).val c d = y⁻¹.val d c := fun c d => rfl
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply]
  simp only [Matrix.mul_apply, h1, h2]
  rw [Finset.sum_eq_single (Fin.rev b)]
  · rw [Finset.sum_eq_single (Fin.rev a)]
    · simp
    · intro c _ hc; rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [if_neg (fun h => hc (by rw [← h, Fin.rev_rev])), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem longWeyl_mul_transposeInv_embedding_mul_longWeyl {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (x : GL (Fin n) A) : wl n * transposeInverse₃ (emb ι x) * wl n = emb ι (wl n * transposeInverse₃ x * wl n) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have e : ∀ (g : GL (Fin n) A) (c d : Fin n), (emb ι g).val c d = (1 : Matrix (Fin n) (Fin n) B) c d + ι ((g.val - 1) c d) := fun g c d => rfl
  rw [ent, ← map_inv, e, e]
  simp only [Matrix.sub_apply, ent, Matrix.one_apply, Fin.rev_inj]
  simp only [eq_comm]

open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → DualInvolutionLocalProperties := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ _ _ _ _ _ _ _ k _ _ v n x
  refine ⟨?_, ?_, fun a b => ent x a b⟩
  · exact longWeyl_mul_transposeInv_embedding_mul_longWeyl _ x
  · rintro ⟨x₀, rfl⟩
    obtain ⟨-, -, -, -, -, hm⟩ := hwl (v.adicCompletionIntegers k) n
    obtain ⟨m1, m2⟩ := hm (v.adicCompletion k) (v.adicCompletionIntegers k).subtype
    exact ⟨wl n * transposeInverse₃ x₀ * wl n, by rw [map_mul, map_mul, m1, m2]⟩

end GeneralLinearForms.Proofs₂.IwahoriDualLocalEmbedding
