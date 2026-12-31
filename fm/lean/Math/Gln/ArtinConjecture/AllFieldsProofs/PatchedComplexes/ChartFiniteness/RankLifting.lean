import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.RankLifting.OneDegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem rankAt_lift {A : Type} [CommRing A] (q : A) (nil : IsNilpotent q) (Y : ArtinAllFields.OperatorCalculus.Cx A) (e b : ℕ) (hb : 2 * e < b)
    (n : ℤ) (r₀ r₁ : ℕ)
    (h₀ : ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk A q b) (q ^ e • 𝟙 Y) (n - 1) r₀)
    (h₁ : ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk A q b) (q ^ e • 𝟙 Y) n r₁) :
    ArtinAllFields.OperatorCalculus.RankAt (.id A) (q ^ (4 * e) • 𝟙 Y) n (r₀ + 2 * r₁) :=
  ArtinAllFieldsProofs.RankAtLift.rankAt_lift' q nil Y e b hb n r₀ r₁ h₀ h₁

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
