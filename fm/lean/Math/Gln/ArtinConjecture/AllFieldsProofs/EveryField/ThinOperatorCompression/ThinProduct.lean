import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.UnitPart
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.GenericCompression
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}
open ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.thin_mul_of (hl : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (X.Y n b S)))
    (hZ : ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T) (hp : (X.PlainLocus n b S).IsPrime) (γ₁ : X.Gen n b 1 S)
    {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} {g F : X.Poly n S} (hs : X.Smooth n b S 𝔭) (hg : X.IsThin b m 𝔭 g) (hF : X.UnitAt b 𝔭 F) :
    X.IsThin b m 𝔭 (F * g * F) := by
  have hJ : CompressionHeckePrime X n b S = RankInduction₂.hecke (X.Y n b S) := comap_plainPrime_eq_hecke_ideal
  rw [← hJ] at hl
  obtain ⟨θ, hθ⟩ := hl.exists_hom hZ
  have huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
      (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) :=
    by intro k _ φ val H; exact RankInduction₂.Frame.IsLine.unique hl φ H
  have hle : X.PlainLocus n b S ≤ overK 𝔭 := le_of_regAt hs.reg
  exact ⟨thin_mul_unit huniq θ hθ hs.prime hg.unit hF, thin_mul_thin huniq θ hθ hle γ₁ hg.unit hg.thin⟩

end Ctx
end ArtinAllFields.EF.Rat
