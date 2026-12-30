import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FiniteOrderSeparation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem sep [IsLocalRing (UnivRing p G)] [IsNoetherianRing (UnivRing p G)]
    [IsAdicComplete (maximalIdeal (UnivRing p G)) (UnivRing p G)] [PComplete p (UnivRing p G)] (t : E.𝔸 (UnivRing p G) ⊗[Z2 p] ℂ_[p])
    (h : ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
      [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (ι : O →+* ℂ_[p]), Function.Injective ι → IsPoint ι →
      (∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) → ∀ (ψ : UnivRing p G →+* O) [IsLocalHom ψ]
      (hψ : ∀ z : Z2 p, ψ (algebraMap _ _ z) = algebraMap _ O z), (∃ n, 0 < n ∧ ∀ g, (ψ (ArtinSoluble.Iwasawa.univChar (Z2 p) G g : UnivRing p G)) ^ n = 1) → LinearMap.rTensor ℂ_[p] (specLin ψ hψ) t = 0) : t = 0 :=
  ArtinAllFieldsProofs.FlatBoundarySeparation.sep_main t h

end ArtinAllFieldsProofs.CentralActionTwist
