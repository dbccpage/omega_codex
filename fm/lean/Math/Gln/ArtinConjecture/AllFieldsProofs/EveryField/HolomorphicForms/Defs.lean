import Gln.ArtinConjecture.AllFields.EveryField.Companions.PositionLimit
import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def tw (V : MatRep K.fixingSubgroup ν C) (χ : Chars 𝒯.G C) : K.fixingSubgroup → Matrix ν ν C := fun g => (χ (𝒯.π g) : C) • V g

def cob (V : MatRep K.fixingSubgroup ν C) (χ : Chars 𝒯.G C) (v : ν → C) : K.fixingSubgroup → ν → C := fun g => tw V χ g *ᵥ v - v

def expCob (V : MatRep K.fixingSubgroup ν C) (e : Chars 𝒯.G C → cmType K t × ν → K.fixingSubgroup → ν → C) (χ : Chars 𝒯.G C) :
    Submodule C (K.fixingSubgroup → ν → C) := Submodule.span C (Set.range (e χ) ∪ Set.range (cob (𝒯 := 𝒯) V χ))

def spec {A : Type} [CommRing A] (f : Iwasawa Λ 𝒯.G →+* A) (r : MatRep K.fixingSubgroup ν Λ) (z : contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅) :
    K.fixingSubgroup → ν → A := fun g => f ∘ z.1 g

end ArtinAllFieldsProofs.CochainLinearForms
