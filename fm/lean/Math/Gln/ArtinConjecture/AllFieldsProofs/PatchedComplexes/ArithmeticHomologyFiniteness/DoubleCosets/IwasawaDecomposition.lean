import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.IwasawaLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem iwasawa {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) (a : GA K N) :
    ∃ q ∈ adelicFlagStabilizer σ, ∃ k ∈ integralAdelicGL, a = q * k :=
  ParabolicIwasawaDecomposition.iwasawa_aux ch a

end ArtinAllFieldsProofs.NeatLevelResolution
