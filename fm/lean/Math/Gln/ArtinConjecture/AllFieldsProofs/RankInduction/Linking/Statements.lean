import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.TangentSplitting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingTargetSmooth.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingSourceSmooth.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RankOneTangentVector.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistedSolutions.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem tan_base (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    ∀ d₁ ∈ Tan ((mkₐ O 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((mkₐ O 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    ∃ u ∉ 𝔶, ∃ d ∈ Tan (mkₐ O 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (_ ⧸ 𝔶), ∃ s : WildPrime D.K → _ ⧸ 𝔶,
      (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = mkₐ O 𝔶 u * d₁ r) ∧
      let P := (uS O D.K C.k').map ((mkₐ O 𝔶).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - mkₐ O 𝔶 u * d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } :=
  have := h.prime
  (link_field_of_nodes h C X).mp (tan_base_of_field h C X)

theorem tan_base_phi (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    ∀ d ∈ Tan ((mkₐ O (pt O D 𝔶)).comp (Φ O D C)) (srcIdeal O D C S ∪ Set.range (inL O D C)),
    ∃ d' ∈ Tan (mkₐ O (pt O D 𝔶)) (tgtIdeal O D C S X), ∃ u ≠ 0, ∀ a, d' (Φ O D C a) = u * d a := by
  filter_upwards [tan_base h C X, h.eventually_isUnobstructed] with S hT hU
  exact ArtinAllFieldsProofs.RankOneTangentVector.main h C X S hU hT

theorem smooth_src (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt ((Φ O D C).comp (inL O D C)) (locIdeal O D C) (tgtIdeal O D C S X) (pt O D 𝔶) :=
  ArtinAllFieldsProofs.SourceSmoothness.smooth_src h C X

theorem smooth_tgt (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt (inL O D C) (locIdeal O D C) (srcIdeal O D C S) ((pt O D 𝔶).comap (Φ O D C)) :=
  ArtinAllFieldsProofs.TargetSmoothness.smooth_tgt h C X

theorem src_le (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) [IsCNL (Tgt O D n ⧸ tgtIdeal O D C S X)] :
    srcIdeal O D C S ≤ (tgtIdeal O D C S X).comap (Φ O D C) :=
  ArtinAllFieldsProofs.RankOneTwistCoordinates.src_le' C S X

theorem tan_split (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] (hs : sols O n S ≤ 𝔭)
    (d' : Tgt O D n →ₗ[O] 𝒰 O D.K n ⧸ 𝔭) (hd : d' ∈ Tan ((mkₐ O 𝔭).comp (triv O D)) (tgtIdeal O D C S X)) :
    ∃ ψ ∈ S.homs (𝒰 O D.K n ⧸ 𝔭), ∃ s : WildPrime D.K → 𝒰 O D.K n ⧸ 𝔭, (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧
      let P := (uS O D.K C.k').map ((mkₐ O 𝔭).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d' (inS O D (C.other O D.K r)) - d' (otherTw O D C r)) =
        { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } :=
  tan_split' C S X 𝔭 d' hd

end ArtinAllFieldsProofs.TwoBlockLinking
