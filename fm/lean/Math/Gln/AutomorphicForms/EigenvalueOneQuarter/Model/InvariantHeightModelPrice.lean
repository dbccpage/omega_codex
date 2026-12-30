import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.Main

open Gaussian Discrete Discrete.PartitionProfile ValuedModule RankModule NumberField Products

theorem price_exists_invariant_height_model (K : Type) [Field K] [NumberField K] : ∃ A : AdelicModel K,
    DimensionsMultiply A.action ∧ (∀ 𝔭, LengthsMultiply (A.lattices 𝔭)) ∧
    (∀ (n : ℕ) 𝔭 ξ ζ a b,
      letI V θ c := (A.lattices 𝔭).lattice ((A.filtration (.ofCoeffs θ)).step c) n
      V (ξ + ζ) (a + b) ∈ Set.uIcc (V ξ a) (V ζ b)) ∧
    ∃ η : A.toGaussianModel.Definable → ℝ, η 0 = 0 ∧ (∀ S T, η (S + T) = η S + η T) ∧
      (∀ (g : LocalPerm) S, η (g • S) = η S) ∧
      ∀ S T x, GlobalLattices.IsBuiltFrom A.lattices (Set.range A.toGaussianModel.step)
        (GaussianModel.Definable.sub T) (GaussianModel.Definable.sub S) x → η T ≤ η S + x :=
  ExactProducts.exists_model K
