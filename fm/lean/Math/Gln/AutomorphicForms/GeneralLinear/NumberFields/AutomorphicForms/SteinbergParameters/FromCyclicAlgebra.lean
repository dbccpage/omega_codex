import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalTheory
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.CyclicAlgebraModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.CyclicSubspaceProjection
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.SpectralSide
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.GeometricSide
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TraceEquality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.MatchingClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TestFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.SatakeRelations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.CuspidalClass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.TrivialCentralCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UniformiserEigenvalue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.FormOnDivisionAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.SuitablePrimes

namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable (k : Type) [Field k] [NumberField k]

theorem iwahori_eisenstein_cosets_holds : IwahoriCosetRulesAllPlaces k := have := Main.Top.s_Ra_adelesLocallyCompact k; iwahori_eisenstein_cosets k
theorem untwist : Untwist k := have := Main.Top.s_Ra_adelesLocallyCompact k; s_untwist k Arcs.s_class
theorem part (aw : St_away) (tp : St_top) (cj : EisensteinConjugacyClasses) (tc : SteinbergForms.Statement.TrueCovers) : SteinbergFormsAreParameters k :=
  have := Main.Top.s_Ra_adelesLocallyCompact k
  have iw := iwahori_eisenstein_cosets k
  have nu' := s_nu k iw
  glue (s_abs (s_spec cyclic_subspace_projection) s_geo) iw nu' (s_match k iw nu') (s_test k iw nu') (s_like k) (s_cls k) (s_sign k iw Arcs.s_haar Arcs.s_class) (s_form k nu' (s_like k))
    (s_model k (s_primes k) aw tp cj iw nu') (Arcs.s_local Arcs.s_haar Arcs.s_class) tc

end GeneralLinearForms.JacquetLanglandsSteinberg
