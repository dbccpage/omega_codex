import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.LeadingCoefficient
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


theorem spreadA_coeff_eq {𝒯₂ : An.Torus u.K} {T' : F.Lev} {e : ℤ} (γ : Path 𝒯 t C m) (γ' : Path 𝒯 t C (m · - e))
    (dir : γ'.toDir = γ.toDir) (q : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T' → (𝒯₂.G →ₜ* 𝒯.G)) (f : Chars 𝒯₂.G C → C)
    (A : Chars 𝒯₂.G C) (j : ℕ) (r : CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') :
    spreadCoeff (X := X) (S := S) γ γ' q f A j r = PowerSeries.coeff j (γ'.jet fun χ => f (χ.comp (q r) * A)) := by
  unfold spreadCoeff
  congr 1
  apply spreadA_jet_congr
  intro x
  congr 1
  ext g
  have h1 := spreadA_pt_mul γ' γ dir x (q r g)
  have hi : γ.χ⁻¹ (q r g) = (γ.χ (q r g))⁻¹ := rfl
  simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul, hi]
  have hu := Units.mul_inv (γ.χ (q r g))
  linear_combination (↑(A g) * ↑((γ.χ (q r g))⁻¹) : C.C) * h1.symm + (↑(A g) * ↑((γ'.pt x) ((q r) g)) : C.C) * hu

end ArtinAllFieldsProofs.RetractionTameTwist
