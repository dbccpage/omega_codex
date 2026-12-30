import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.NewtonPolytopeWidths
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.Ultraproduct
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.GenericMap
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.GoodPlace
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.FewEigenvalues
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.SimpleEigenvalues
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Chebotarev.Parameters
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CompactGroups.ParameterCharacters
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.RankOne
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.Rationals
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SquareOfEigenvalue
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SatakeOrConjugate
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.SatakeParameters
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.UnramifiedForms
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.Descent
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.RankAtLeastThree
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CubicFields.DisjointFieldsByMeans
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BaseChange.RankTwo
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.TwistBound
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.WeilExplicitFormula
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.ConverseTheorem
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Automorphy
import Gln.AutomorphicForms.UnramifiedPlaces.GaloisRepresentations.AlgebraicCuspForms

namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms

theorem leaves : Leaves := ⟨s_width, s_moment, s_limit, s_generic, s_good, fewEigenvalues_holds, s_simple, s_law, s_alg, s_chars s_one, s_dir, hasPositiveUpperDirichletMean_congr, potentialAutomorphy_of_weaklyAutomorphic, s_places, s_empty,
  s_both, s_count s_law, eichlerShimura_satake, s_fam, s_dim, s_down, s_high, s_fields, s_two, s_twists⟩

theorem automorphy (lat : Lattice) (rig : Rigid) (t : AdelicTransferComparison.Transfers) : NoTransfers.AutomorphyOverRat :=
  automorphy_of leaves lat rig conv s_one UnramifiedPlaces.pre (ramanujan' t) t

theorem potential (lat : Lattice) (rig : Rigid) (t : AdelicTransferComparison.Transfers) : Descent.Potential := potential_of_automorphy potentialAutomorphy_of_weaklyAutomorphic (automorphy lat rig t)

theorem existence (lat : Lattice) (rig : Rigid) (t : AdelicTransferComparison.Transfers) (F : Type) [Field F] [NumberField F] : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  existence_of_automorphy t (automorphy lat rig t) F

end UnramifiedPlaces.PotentialAutomorphy
