import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadTwistProd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (H : Subgroup G), IsOpen (H : Set G) → ∀ Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G,
    ∃ Ψ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G, ∀ χ : G →* ℂ_[p]ˣ, Cont χ →
      val Ψ χ = ∏ᶠ α : {α : G →* ℂ_[p]ˣ // ∀ g ∈ H, α g = 1}, val Θ (χ * α.1)

def HeadArtinJoinT : Prop :=
  InputRec → InputTate → U.HeadProfinite → U.HeadVal → U.HeadDetermined → HeadCrit → NormCharacterBracketFormula → HeadTwistProd → HeadArtin

end ArtinAllFieldsProofs.Z.B
