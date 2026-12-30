import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.BoundedDegreeNumbers
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.PadicComplexIsomorphism
namespace PadicSections.G.FunctionFieldLanglands
theorem algebraicity_holds : AlgebraicOfNormOneEmbeddings := by
  intro l _ j x h
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, -⟩ := padic_complex_isomorphism_holds l j (IsAlgClosed.lift : HR.Qb →ₐ[ℚ] ℂ).toRingHom
  exact mem_range_of_isAlgebraic_padicAlgCl j x (isAlgebraic_of_forall_embedding_norm_eq_one e.toRingHom x h)
end PadicSections.G.FunctionFieldLanglands
