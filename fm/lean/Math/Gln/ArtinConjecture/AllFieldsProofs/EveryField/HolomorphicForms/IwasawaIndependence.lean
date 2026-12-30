import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.IndependenceAtCentre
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

theorem indep {σ : Type} [Fintype σ] [DecidableEq σ] (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι)
    {r : MatRep K.fixingSubgroup (Fin N) Λ} {w : Fin N → ℤ} (cont : r.Cont Λ) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ)
    (o : IsOrd (r.map ι) w) (hi : High t m w) (c : σ → Form K.fixingSubgroup (Fin N) C⟦X⟧)
    (y : σ → K.fixingSubgroup → Fin N → C) (hy : ∀ k, y k ∈ Blk.cocycles (tw (𝒯 := 𝒯) (r.map ι) γ.χ))
    (det : (Matrix.of fun i k => ((c i).map PowerSeries.constantCoeff).val (y k)).det ≠ 0) :
    ∃ z : σ → contCocycles (Iwasawa Λ 𝒯.G) (locTw 𝒯.π r).lin ∅,
      IsUnit (Matrix.of fun i k => Form.on (γ.tay pt) (locTw 𝒯.π r) (c i) (z k)).det :=
  indep_core γ pt cont o hi c y hy det

end ArtinAllFieldsProofs.CochainLinearForms
