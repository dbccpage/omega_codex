import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.ProductTorus.NormOneUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

section
variable {T' : F.Lev} (N : Subgroup T'.LevelClassGroup)

def cutMk : T'.LevelClassGroup →ₜ* T'.LevelClassGroup ⧸ N :=
  { toMonoidHom := QuotientGroup.mk' N, continuous_toFun := continuous_quot_mk }

def cutLift {G : Type} [CommGroup G] [TopologicalSpace G] (φ : T'.LevelClassGroup →ₜ* G) (h : ∀ c ∈ N, φ c = 1) : T'.LevelClassGroup ⧸ N →ₜ* G :=
  { toMonoidHom := QuotientGroup.lift N φ.toMonoidHom (fun c hc => h c hc),
    continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 φ.continuous }

theorem cutLift_mk {G : Type} [CommGroup G] [TopologicalSpace G] (φ : T'.LevelClassGroup →ₜ* G) (h : ∀ c ∈ N, φ c = 1) (c : T'.LevelClassGroup) :
    cutLift N φ h (cutMk N c) = φ c := rfl

def locCl (T' : F.Lev) : u.K.fixingSubgroup →ₜ* T'.LevelClassGroup := T'.toCl.comp (B.loc F.K u.emb)

theorem cut_edge [IsFiniteZpModule p (T'.LevelClassGroup ⧸ N)] [IsMulTorsionFree (T'.LevelClassGroup ⧸ N)] [T2Space (T'.LevelClassGroup ⧸ N)] {X : F.Lev} (r₀ : Retr 𝒯 X T')
    (h0 : ∀ c ∈ N, r₀.φ c = 1) :
    ∃ (E₂ : Edge p (T'.LevelClassGroup ⧸ N)) (S₂ : Vec.Site u.K E₂), E₂.ℓ = 𝒯.E₀.ℓ.comp (cutLift N r₀.φ h0) ∧
      S₂.π = onUnits ((cutMk N).comp (locCl (u := u) T')) ∧ An.IsAlone S₂ := by
  refine edge_of_alone 𝒯.alone (cutLift N r₀.φ h0) (onUnits ((cutMk N).comp (locCl (u := u) T'))) fun x => ?_
  rw [𝒯.π₀, 𝒯.π_eq, onUnits_apply, onUnits_apply]
  exact r₀.here _
end

end ArtinAllFieldsProofs.RetractionTameTwist
