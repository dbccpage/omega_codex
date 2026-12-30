import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Statement
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.BaseField
namespace ArtinAllFields.EF
open ArtinSoluble

structure OrdTh {p : ℕ} [Fact p.Prime] (E : ImagQuad p) (W : Type) [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] where
  κ : Pat.KroneckerClassFamily E W
  std : κ.Std
  Th : Theory E (Pat.OO W)
  real : CyclicPatchedModules.IsReal (Pat.real κ) Th
  partIII : Th.EisensteinDivisorTheorem

def Ordinary : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : ImagQuad p), p ≠ 2 →
  Nonempty (@OrdTh p _ E (Z.K.Witt p) _ Zeta.ZetaKatzMeasure.wittAlg Zeta.ZetaKatzMeasure.witt_coef)

theorem Ordinary.ex (h : Ordinary) (p : ℕ) [Fact p.Prime] (E : ImagQuad p) (odd : p ≠ 2) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra ℤ_[p] W) (_ : IsCoef p W), Nonempty (OrdTh E W) := ⟨_, _, _, _, h p E odd⟩

end ArtinAllFields.EF
