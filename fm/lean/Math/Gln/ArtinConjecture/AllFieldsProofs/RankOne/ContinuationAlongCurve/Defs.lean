import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

variable (u) in
abbrev hu : ℕ := Module.finrank ℚ_[p] u.K / 2

def lapSign {h : ℕ} (I : Finset (Fin (2 * h))) : ℤ := (-1) ^ (∑ i ∈ I, (i : ℕ) + ∑ k ∈ Finset.range h, k)

theorem card_compl_half {h : ℕ} (I : {I : Finset (Fin (2 * h)) // I.card = h}) : I.1ᶜ.card = h := by
  rw [Finset.card_compl, Fintype.card_fin, I.2]; omega

variable (t j) in
def lap {A : Type} [CommRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) (φ : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit A) (a : Matrix (Fin (2 * hu u)) (Half u) A) : A :=
  ∑ I : {I : Finset (Fin (2 * hu u)) // I.card = hu u},
    (lapSign I.1 : A) * (a.submatrix (I.1.orderEmbOfFin I.2) id).det *
      r.xi t j x φ fun i => fs (I.1ᶜ.orderEmbOfFin (card_compl_half I) i.1)

omit [Fact (7 ≤ p)] [B.Over F.G] in
variable (u t) in
theorem card_half_eq [HasQuad u.K] : Fintype.card (Half u) = Fintype.card (cmType u.K t) := by
  rw [Fintype.card_fin, Fintype.card_coe, ← CohomologyPosition.BoundarySplittingRank.two_card u.K t]; omega

variable (u t) in
def rig [HasQuad u.K] : Half u ≃ cmType u.K t := Fintype.equivOfCardEq (card_half_eq u t)

def ev {ι : 𝕆 R →+* C} (hι : IsPoint ι) (χ' : Chars 𝒯.G C) : Iwasawa (𝕆 R) 𝒯.G →+* C :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C; hι.evHom χ'

variable (t j) in
def xiU [HasQuad u.K] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T) {ι : 𝕆 R →+* C} (hι : IsPoint ι)
    (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G))
    (e : Chars 𝒯.G C → cmType u.K t × Unit → u.K.fixingSubgroup → Unit → C) (χ' : Chars 𝒯.G C) : C :=
  lap t j x r (ev hι χ') (fun i => (fs i).map (ev hι χ'))
    (Matrix.of fun i a => ((fs i).map (ev hι χ')).val (e χ' (rig u t a, ())))

variable (u) in
def divMat {A : Type} [CommRing A] (d : A) : Matrix (Fin (2 * hu u)) (Half u) A :=
  Matrix.of fun i k => if (i : ℕ) = k then (if (k : ℕ) + 1 = hu u then d else 1) else 0

def smithProd {A : Type} [CommRing A] (P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) A) (d : A) (Q : Matrix (Half u) (Half u) A) :
    Matrix (Fin (2 * hu u)) (Half u) A := P * (divMat u d * Q)

def lastForms {A : Type} [CommRing A] (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit A) (Pinv : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) A) :
    Half u × Unit → Form u.K.fixingSubgroup Unit A :=
  fun i => ∑ l, Pinv ⟨hu u + i.1, by have h := i.1.2; show hu u + (i.1 : ℕ) < 2 * hu u; simp only [hu] at h ⊢; omega⟩ l • fs l

variable (u) in
structure IsCoord (x : MatRep F.G Unit R) (φ₀ : Iwasawa (𝕆 R) 𝒯.G →+* C) (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) : Prop where
  cycle : ∀ i v, (fs i).val (fun g => ((locTw 𝒯.π (cpt x u)) g).map (atU (RingHom.id _)) *ᵥ v - v) = 0
  indep : IsCond (atU φ₀) (locTw 𝒯.π (cpt x u)) fun i => (fs i).map φ₀

end ArtinAllFieldsProofs.RankOneLaplace
