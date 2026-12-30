import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.FieldMain
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}

theorem Spot.Family.IsNode.isoAt (H : Imports F Th n)
    (good : ∀ {T : F.Lev} {σ : Spot Th T j} (fam : σ.Family b) (e : σ.Seed) 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 → fam.IsoAt e 𝔤)
    (core : ∀ {T : F.Lev} {σ : Spot Th T j} (fam : σ.Family b) e y {F' : Fld E} (le : F' ≤ F) ψ, fam.ContinuationStepSetting ψ e y le → fam.IsoAt e y.ker)
    {σ : Spot Th S j} {fam : σ.Family b} {e : σ.Seed} {y : Point σ.Λ} [IsAlgClosed y.k] (node : fam.IsNode e y) : fam.IsoAt e y.ker := 
  SelmerDeterminantOrder.isoAt fam H good core node

end ArtinAllFields.EisensteinContinuation₃
