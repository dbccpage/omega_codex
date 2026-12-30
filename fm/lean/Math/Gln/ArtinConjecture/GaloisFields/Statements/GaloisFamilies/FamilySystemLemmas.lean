import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
def BaseChangeMapOnModels : Prop := ∀ [CanP], FIn → SIn → ∀ (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (c : Coef B)
  (Λ : LevelFamily D c) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ) (𝔊' : Loci D' c) (𝓕' : FamilyThroughAnchor 𝔊' φ')
  (S S' : Setting B.p) (k : PadicCoefficientRing₂ B.p) (m m' : ℕ) (b : Bas D m) (b' : Bas D' m') (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c)
  (e' : WeightAlgebra k m' ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) (X : Fam S k m) (X' : Fam S' k m') (l : IsFam Λ.𝓕 e X) (l' : IsFam 𝓕' e' X')
  (L : DatumLiesOver D D') (s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m),
  BelongsToGroundField Δ A → BelongsToGroundField Δ A' → Fits Δ A S → Fits Δ A' S' → ArtinGalois.Fam.Seed A' c φ' →
  k.O = ArtinGalois.Fam.Oof B c.Ep → IsCoord c k b.b e → IsCoord c k b'.b e' → (∀ a, e (s a) = L.sm c (e' a)) →
  ∀ t, ArtinGalois.Fam.IsHeckeRootPowerMap 𝓕' Λ.𝓕 (L.sm c) t → ∃ β : HeckeBaseChangeHom₃ X' X s, (l.eT.toRingHom.comp β.b).comp l'.eT.symm.toRingHom = t ∧
    l.BCs l' (L.sm c) (smW L c) β.b β.bW
def M_coord : Prop := ∀ [CanP], FIn → ∀ (B : Base) (c c' : Coef B) (k k' : PadicCoefficientRing₂ B.p) (hc : c.Ep ≤ c'.Ep) (h : k.O ≤ k'.O)
  (G : Type) [CommGroup G] [TopologicalSpace G] (m : ℕ) (b : PadicIntPower B.p m ≃ₜ* G) (e : WeightAlgebra k m ≃+* Iwasawa c.O G)
  (e' : WeightAlgebra k' m ≃+* Iwasawa c'.O G), k.O = ArtinGalois.Fam.Oof B c.Ep → k'.O = ArtinGalois.Fam.Oof B c'.Ep →
  IsCoord c k b e → IsCoord c' k' b e' →
  ∀ s, e' (MvPowerSeries.map (Subring.inclusion h) s) = Iwasawa.mapCoeff G (ArtinGalois.Fam.Coef.inc hc) (e s)
def PlaceConjugateToSequenceLimit : Prop := ∀ [CanP], SIn → ∀ (B : Base) (Δ : FamilySystemData B) (D : Datum B) (A : F0 D) (S : Setting B.p) (c : Coef B) (Λ : LevelFamily D c),
  BelongsToGroundField Δ A → Fits Δ A S → ∀ w : Place B.p, ∃ g ∈ S.K, ∃ (v : ℕ → QPlace) (w' : ℕ → RamanujanSelberg.Pl D.K), w = g • Place.ofSeq B.p v ∧
    (∀ n, Lies (v n).ideal (w' n)) ∧ (Off (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) w' ↔
      w ∉ S.pR ∧ ¬ (Tame w ∧ w ∈ FamilyThroughAnchor.SR (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn)))
end ArtinGalois.ReciprocityTheoremAssembly
