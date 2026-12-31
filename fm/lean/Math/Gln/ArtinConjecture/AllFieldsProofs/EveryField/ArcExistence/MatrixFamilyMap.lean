import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem toMat_cond_map {n : ℕ} {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q] (σ : Q →+* R) (τ : R →+* R')
    (t : Fin n → Q) (d : Bool) (A B : Gal.Mat n Q) :
    (Gal.toMat (σ ∘ t) (cond d (A.map σ)ᵀ (B.map σ))).map τ =
      Gal.toMat ((τ.comp σ) ∘ t) (cond d (A.map (τ.comp σ))ᵀ (B.map (τ.comp σ))) := by
  rw [Gal.map_toMat]
  cases d <;> simp [Matrix.transpose_map, Matrix.map_map] <;> rfl

end ArtinAllFieldsProofs.ArcExistence
