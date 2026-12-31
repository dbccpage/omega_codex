import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.Finiteness

namespace ProPGrothendieck.SO.G
theorem senTheory_third_statement_variant_holds : SPf := fun _ _ hp _ o _ _ _ ρ c h => sen_fin hp o ρ c h
theorem senTheory_third_statement_of_second (rg : FieldIndependentFormsConstant) : InertiaActsAlikeAtAllPoints := senTheory_third_statement_of_variant senTheory_third_statement_variant_holds rg
theorem senTheory_third_statement_holds : InertiaActsAlikeAtAllPoints := senTheory_third_statement_of_second senTheory_second_statement_holds
end ProPGrothendieck.SO.G
