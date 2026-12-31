import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Ring
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

noncomputable section
namespace ArtinSoluble.R.SliceRing
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (A : SliceRing p d)

instance instPCompleteΛ' : PComplete p A.Λ := .of_mem _ A.p_mem_maximalIdeal

variable (T : Type) [CommGroup T] [TopologicalSpace T]

def gaussPrime : Ideal (Iwasawa A.Λ T) := RingHom.ker (Iwasawa.mapCoeff T (Ideal.Quotient.mk A.𝔓))

variable [IsFiniteZpModule p T] [IsMulTorsionFree T]

instance : (A.gaussPrime T).IsPrime := RingHom.ker_isPrime _

abbrev 𝔬 : Type := CompletedLocal (A.gaussPrime T)

end ArtinSoluble.R.SliceRing
