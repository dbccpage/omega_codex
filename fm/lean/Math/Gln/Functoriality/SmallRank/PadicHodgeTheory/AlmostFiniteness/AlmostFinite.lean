import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.SectionExtension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.TorsionModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement

open CategoryTheory PadicHodge UnitarySimilitudeShimura
universe u
namespace PerfectRingCohomology.AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime]
theorem almostFin : T.AlmostFin.{u} p := almostFin_of AlmostKernels.kernelAlmostFinite_holds AlmostKernels.kernelAlmostFinite_holds
theorem almostFin' {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} {f : X ⟶ Sp R₀} {r : ℕ}
    (P : FiniteMapToProjectiveSpace f r) (Q : AlmostQuasiCoherentSystem.{u} p P) (h : ∀ x, nF x < 1 → ∀ j, Loc (ι := ι) Q x j) (q : ℕ) :
    IsAlmostFinitelyGenerated p (Ainf p) ((orderedCech Q.G).H q) := almostFin FiniteLevelApproximation.almost_finiteness_aux_statement ι P Q h q
end PerfectRingCohomology.AlmostQuasiCoherent
