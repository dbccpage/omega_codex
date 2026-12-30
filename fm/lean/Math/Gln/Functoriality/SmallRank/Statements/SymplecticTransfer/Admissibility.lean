import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.Statement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
def InIrrAdm (v : Pl F) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒱 : Submodule ℂ (GL ι (Fv F v) → ℂ)),
  IsRightInvariantSpace 𝒱 → (∀ f ∈ 𝒱, FSmooth f) → (∀ 𝒱' ≤ 𝒱, IsRightInvariantSpace 𝒱' → 𝒱' = ⊥ ∨ 𝒱' = 𝒱) →
  ∀ J : Subgroup (GL ι (Fv F v)), IsOpen (J : Set (GL ι (Fv F v))) →
    ∃ W : Submodule ℂ (GL ι (Fv F v) → ℂ), FiniteDimensional ℂ W ∧ ∀ f ∈ 𝒱, (∀ j ∈ J, rt j f = f) → f ∈ W
def SepAdm : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F),
  InIrrAdm v → InSep n v ∧ ∀ 𝔣 : Fam n v, InAdm 𝔣
end WhittakerFunctionals
