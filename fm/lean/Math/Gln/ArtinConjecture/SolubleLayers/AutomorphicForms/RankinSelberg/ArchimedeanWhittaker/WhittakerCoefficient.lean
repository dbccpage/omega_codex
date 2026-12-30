import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.CuspidalMembership
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
namespace ArtinSoluble.X.A12.Arch
open RamanujanSelberg.AdelicModelIsomorphism (e)

theorem exists_shift {K : Type} [Field K] [NumberField K] {n : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n) : ∃ a : Kˣ, Norm.chi Z = CMBaseChange.χa a ∧
    ∀ φ : RankinSelbergTheory.G K n → ℂ, RamanujanSelberg.Cb φ → ∀ x, Z.WhittakerCoefficientAt (fun y => φ (e y)) x = RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb K true) 1 φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ (CMBaseChange.diagonalPowerMatrix₂ a n) * e x) := by
  obtain ⟨a, a0, h⟩ := Norm.exists_chi_eq Z
  have : Norm.chi Z = CMBaseChange.χa (.mk0 a a0) := DFunLike.ext _ _ h
  refine ⟨_, this, fun φ c x => ?_⟩
  rw [Norm.whittakerCoefficient_eq Z c.inv, this]
  exact RankinSelbergTheory.AsC.cl2 _ n φ c.cont (by rintro _ ⟨_, -, rfl⟩; exact c.inv _) _

end ArtinSoluble.X.A12.Arch
