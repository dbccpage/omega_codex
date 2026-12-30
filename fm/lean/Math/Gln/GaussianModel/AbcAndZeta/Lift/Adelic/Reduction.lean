import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Reduction
import Gln.ForMathlib.CatZeroCone.ConeEstimates
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.FiltrationHeight
later_mathlib

open NumberField Discrete

variable {F : Type} [Field F] [NumberField F]

namespace AdelicModel

variable (A : AdelicModel F) (v : ResiduePoint (𝓞 F))

theorem mapFiltration_filtration (x : PartitionProfile) :
    (A.reductionAt v).mapFiltration (A.filtration x) = (A.fibre v).filtration x := rfl

theorem mapFiltration_symmetry_smul (g : PartitionProfile.Symmetry) (y : A.M.Filtration) :
    (A.reductionAt v).mapFiltration (g • y) = g • (A.reductionAt v).mapFiltration y :=
  RealFiltration.map_group_smul g y (A.isEquivariant_reductionAt v g)

end AdelicModel
