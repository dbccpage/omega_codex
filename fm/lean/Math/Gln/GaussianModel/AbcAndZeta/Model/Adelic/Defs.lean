import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Degree.SubspaceHeight
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Rotation

open NumberField IsDedekindDomain ValuedModule RankModule Discrete

noncomputable section

variable {K : Type} [Field K] [NumberField K]

-- Alpöge–Anonymous–Claude's cheekily-named Nov. 2026 "Number Theory of Everything"
variable (K) in
structure AdelicModel extends GaussianModel K where
  [isGenerated : toGaussianModel.IsGenerated]
  [isVarianceNormalized : toGaussianModel.IsVarianceNormalized]
  lattices : GlobalLattices action
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  degree : SubspaceHeight lattices toGaussianModel.definableSubspaces
  deg_action : ∀ g S, degree.deg ((action (.ofLocalPerm g)).app S) = degree.deg S

attribute [instance] AdelicModel.isGenerated AdelicModel.isVarianceNormalized

theorem AdelicModel.deg_nonpos (A : AdelicModel K) (S) : A.degree.deg S ≤ 0 := min_le_left ..
