import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.VoronoiDomination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_homology_neat_full_support {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)}
    (h : IsCompactOpenSubgroupAt S J) (neat : IsNeatAtPlaces X S J) (W : Rep.{0} R J) [Module.Finite R W] (i : ℤ) :
    Module.Finite R ((functionChainComplex X S (typedJ S J W) .univ).homology i) := by
  have v := X.valid_sys (S := S) (A := Set.univ) (U := cong p K N) (π := typedJ S J W)
  exact (dom_sys_univ_of_dom_gsys X _ v (dom_Ψs X W h neat)).finite_homology v.isDifferentialGraded₂ i

end ArtinAllFieldsProofs.NeatLevelResolution
