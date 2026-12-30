import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.Correspondence.PrimeMeans
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Defs

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open FormsOfAllRanks.Statement (Eigenform)
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {n : ℕ}

def realPart (f : Eigenform n F) (v : Place F) : ℝ := (∑ i, f.α v i).re

structure Belongs (Θ : Integers.Theta L) {Z : Flow} (Fr : DegOne F → Z) : Prop where
  pos (v) : Z.pos (Fr v) = Real.log (pnorm v.1)
  char {d χ} : Automorphic.IsChar d χ → ∃ α : Place F → Multiset ℂ, Represents Θ α ∧ ∀ᶠ v in cofinite, χ (Fr v) = (α v.1).sum

def Uncorrelated (Θ : Integers.Theta L) (b : Place F → ℝ) : Prop := ∀ ⦃Z : Flow⦄ ⦃Fr : DegOne F → Z⦄, Belongs Θ Fr → Spreads Fr b 0

def NearlyConstant (Θ : Integers.Theta L) (b : Place F → ℝ) : Prop := ∀ R, ∃ (Z : Flow) (Fr : DegOne F → Z) (φ : Z → ℝ) (𝒰 : Filter ℝ),
  Belongs Θ Fr ∧ Continuous φ ∧ HasCompactSupport φ ∧ 0 ≤ φ ∧ ∫ z, φ z = 1 ∧ 𝒰.NeBot ∧ 𝒰 ≤ atTop ∧
    ∀ σ, |Z.pos σ| ≤ R → ∃ c, ∀ᶠ x in 𝒰, mean Fr (fun v => (b v - c) ^ 2) (Z.shift (Z.real x) (Z.shift σ φ)) ≤ 1 / 4

end FormsAsCovers.Close
