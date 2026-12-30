import Gln.ArtinConjecture.GaloisFields.Families.BaseChangePeriods.Uniqueness
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l6
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off)

section emb
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ}
  {S : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m}
  {F : Type} [Field F]

def emb (l : IsFam 𝓕 e X) (ι : X.T →+* F) : 𝓕.TT →+* AlgebraicClosure F :=
  ((algebraMap F (AlgebraicClosure F)).comp ι).comp l.eT.symm.toRingHom

theorem emb_eT (l : IsFam 𝓕 e X) (ι : X.T →+* F) (x : X.T) :
    emb l ι (l.eT x) = algebraMap F (AlgebraicClosure F) (ι x) :=
  congrArg (fun y => algebraMap F (AlgebraicClosure F) (ι y)) (l.eT.symm_apply_apply x)

theorem emb_alg (l : IsFam 𝓕 e X) (ι : X.T →+* F) (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) :
    emb l ι (algebraMap _ _ s) = algebraMap F (AlgebraicClosure F) (ι (algebraMap _ _ (e.symm s))) := by
  rw [← emb_eT l ι, l.alg, RingEquiv.apply_symm_apply]

theorem emb_inj (l : IsFam 𝓕 e X) (ι : X.T →+* F) (h : Function.Injective ι) : Function.Injective (emb l ι) :=
  ((algebraMap F (AlgebraicClosure F)).injective.comp h).comp l.eT.symm.injective

theorem emb_eval (l : IsFam 𝓕 e X) (ι : X.T →+* F) {R : Type} [CommRing R] (g : R →+* WeightAlgebra k m) (P : R[X]) (a : F) :
    algebraMap F (AlgebraicClosure F) (P.eval₂ (ι.comp ((algebraMap (WeightAlgebra k m) X.T).comp g)) a) =
      ((P.map g).map e.toRingHom).eval₂ ((emb l ι).comp (algebraMap _ _)) (algebraMap F (AlgebraicClosure F) a) := by
  rw [hom_eval₂, eval₂_map, eval₂_map]
  refine congrArg (fun f => eval₂ f _ _) (RingHom.ext fun x => ?_)
  show _ = emb l ι (algebraMap _ _ (e (g x)))
  rw [emb_alg, RingEquiv.symm_apply_apply]
  rfl

end emb

theorem emb_cancel {T' T1 T0 U U1 U0 K : Type} [CommRing T'] [CommRing T1] [CommRing T0] [CommRing U] [CommRing U1]
    [CommRing U0] [CommRing K] (a' : U ≃+* T') (a1 : U1 ≃+* T1) (a0 : U0 ≃+* T0) (b : U →+* U1) (b0 : U →+* U0)
    (e : T1 ≃+* T0) (i1 : T1 →+* K) (i0 : T0 →+* K) (hi : i0.comp e.toRingHom = i1)
    (h : e.toRingHom.comp ((a1.toRingHom.comp b).comp a'.symm.toRingHom) =
      (a0.toRingHom.comp b0).comp a'.symm.toRingHom) (x : U) : i1 (a1 (b x)) = i0 (a0 (b0 x)) := by
  have hx := RingHom.congr_fun h (a' x)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at hx
  rw [← hx, ← hi]
  rfl

end ArtinGaloisProofs.rk_l6
