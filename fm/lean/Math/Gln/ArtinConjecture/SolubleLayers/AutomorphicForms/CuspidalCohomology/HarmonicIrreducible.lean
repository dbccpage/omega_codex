import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HarmonicCochains
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.BottomDegreeCohomology.Irreducible
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel cohomologyBottomDegree)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open scoped ArtinGalois.ArchimedeanStandardDatum UnitaryBaseChange Classical Matrix.Norms.Operator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (GiN E n)] [SimpleTraceFormula.LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)} (u : GeneralLinearDatum₂ l)
  {Zs : Submodule ℂ u.d.g.π.E} {P : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))}

theorem irr_harm (wt : P.Wt l.a) (cor : u.d.cor Zs (P.twAbs (l.ex / 2))) : UnitaryBaseChange.IsIrreducibleSubrepresentation u.M (harm u.i Zs (cohomologyBottomDegree E (n + 1))) := by
  obtain ⟨N, h, m⟩ := F3.bot_irr u wt cor
  rwa [show N = harm u.i Zs (cohomologyBottomDegree E (n + 1)) from Submodule.ext m] at h

end ArtinSoluble.X.CuspidalCohomology
