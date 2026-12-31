import Gln.ArtinConjecture.GaloisFields.Families.BaseChangePeriods.EmbeddingCancellation
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l6
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off DatumLiesOver UnrAt)

def Sep [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊0 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕0 : FamilyThroughAnchor 𝔊0 φ0)
    (P' : (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c)[X]) (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) : Prop :=
  ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] (ι0 : 𝓕0.TT →+* 𝕂), Function.Injective ι0 →
  ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) nn hnn (𝔊1 : Loci (D.lev S h hq nn hnn) c) φ
    (𝓕1 : FamilyThroughAnchor 𝔊1 φ) (ι : 𝓕1.TT →+* 𝕂), (∀ e ∈ l, ¬ D.LiesAbovePlaceSet₂ S e.2.1) → (∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
    Function.Injective ι → (∀ s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c,
      ι (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) _ s) = ι0 (algebraMap _ _ s)) →
    P'.eval₂ (ι0.comp (algebraMap _ _)) (ι ((l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum)) = 0 ∧
    (ι ((l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum) =
      ι0 ((l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum) →
      ∃ e : 𝓕1.TT ≃+* 𝓕0.TT, ι0.comp e.toRingHom = ι ∧
        ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕0.FamilyHeckePolynomial w)

section per
variable [CanP] {B : Base} {Δ : FamilySystemData B} {D : Datum B} {A : ArtinGalois.Fam.F0 D} {c : Coef B} {𝔊0 : Loci D c}
  {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕0 : FamilyThroughAnchor 𝔊0 φ0} {St : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c}
  {Y X : Fam St k m} (l0 : IsFam 𝓕0 e Y) (Λ : LevelFamily D c) (l1 : IsFam Λ.𝓕 e X)
  {F : Type} [Field F] (ι₀ : Y.T →+* F) (ι : X.T →+* F)

theorem alg_eq (hcomp : ι.comp (algebraMap (WeightAlgebra k m) X.T) = ι₀.comp (algebraMap (WeightAlgebra k m) Y.T)) (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) :
    emb l1 ι (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) c) _ s) =
      emb l0 ι₀ (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) _ s) :=
  (emb_alg l1 ι s).trans
    ((congrArg (algebraMap F (AlgebraicClosure F)) (RingHom.congr_fun hcomp _)).trans (emb_alg l0 ι₀ s).symm)

theorem per (hι₀ : Function.Injective ι₀) (hι : Function.Injective ι)
    (hcomp : ι.comp (algebraMap (WeightAlgebra k m) X.T) = ι₀.comp (algebraMap (WeightAlgebra k m) Y.T))
    (hram : X.ram = ∅) (L : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) (q : RamanujanSelberg.Pl D.K → QPlace) (hq : ∀ w, Lies (q w).ideal w)
    (N : ℕ) (hN : B.p < N) (hp : ∀ a ∈ L, (B.p : 𝓞 D.K) ∉ a.2.1.asIdeal)
    (hY : ∀ a ∈ L, Place.ofQ B.p (q a.2.1) ∉ Y.lev) (hX : ∀ a ∈ L, Place.ofQ B.p (q a.2.1) ∉ X.lev)
    {R : Type} [CommRing R] (g : R →+* WeightAlgebra k m) (P₀ : R[X]) (H : Sep 𝓕0 ((P₀.map g).map e.toRingHom) L) :
    P₀.eval₂ (ι₀.comp ((algebraMap (WeightAlgebra k m) Y.T).comp g)) (ι (X.op (comb L (fun w => Place.ofQ B.p (q w)) N))) = 0 ∧
    (ι (X.op (comb L (fun w => Place.ofQ B.p (q w)) N)) = ι₀ (Y.op (comb L (fun w => Place.ofQ B.p (q w)) N)) →
      ∃ f : Λ.𝓕.TT ≃+* 𝓕0.TT, (emb l0 ι₀).comp f.toRingHom = emb l1 ι ∧
        (∀ s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c, f (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) c) _ s) =
          algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) _ s) ∧
        ∀ w, Off (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) w → (Λ.𝓕.FamilyHeckePolynomial w).map f.toRingHom = 𝓕0.FamilyHeckePolynomial w) := by
  obtain ⟨hroot, hsame⟩ := H (AlgebraicClosure F) (emb l0 ι₀) (emb_inj _ _ hι₀)
    Λ.S Λ.h Λ.hq Λ.nn Λ.hnn _ _ Λ.𝓕 (emb l1 ι)
    (fun a ha => place_off l1 (hq _) (p_not_mem (hq _) (hp a ha)) (hX a ha))
    (fun w hw => if hpw : (B.p : 𝓞 D.K) ∈ w.asIdeal then Λ.unr w hpw hw else unr_all l1 hram hpw)
    (emb_inj _ _ hι) (alg_eq l0 Λ l1 ι₀ ι hcomp)
  have ht1 := (congrArg (emb l1 ι) (op_eq l1 L q hq N hN hp hX)).symm.trans (emb_eT l1 ι _)
  refine ⟨(algebraMap F (AlgebraicClosure F)).injective ?_, fun heq => ?_⟩
  · rw [map_zero, emb_eval l0, ← ht1]
    exact hroot
  obtain ⟨f, hf, hfH⟩ := hsame (ht1.trans ((congrArg (algebraMap F (AlgebraicClosure F)) heq).trans
    ((emb_eT l0 ι₀ _).symm.trans (congrArg _ (op_eq l0 L q hq N hN hp hY)))))
  exact ⟨f, hf, fun s => emb_inj _ _ hι₀ ((RingHom.congr_fun hf _).trans (alg_eq l0 Λ l1 ι₀ ι hcomp s)), hfH⟩

theorem period_baseChange (hB : FamilyBaseChangeExistsUnique) (fin : FIn) (hg : BelongsToGroundField Δ A) (hs : ArtinGalois.Fam.Seed A c φ0)
    {D' : Datum B} {A' : ArtinGalois.Fam.F0 D'} (L : DatumLiesOver D D') (hg' : BelongsToGroundField Δ A') {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (hs' : ArtinGalois.Fam.Seed A' c φ') {𝔊' : Loci D' c} {𝓕' : FamilyThroughAnchor 𝔊' φ'} {St' : Setting B.p} {m' : ℕ}
    {e' : WeightAlgebra k m' ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c} {Y' : Fam St' k m'} (l' : IsFam 𝓕' e' Y') (β : Y'.T →+* X.T) (b : Y'.T →+* Y.T)
    (hb : ArtinGalois.Fam.IsFamilyBaseChangeMap 𝓕' 𝓕0 L ((l0.eT.toRingHom.comp b).comp l'.eT.symm.toRingHom))
    (hβ : ArtinGalois.Fam.IsHeckeRootPowerMap 𝓕' Λ.𝓕 (L.sm c) ((l1.eT.toRingHom.comp β).comp l'.eT.symm.toRingHom))
    (f : Λ.𝓕.TT ≃+* 𝓕0.TT) (hf : (emb l0 ι₀).comp f.toRingHom = emb l1 ι)
    (halg : ∀ s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c, f (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) c) _ s) =
          algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) _ s)
    (hfH : ∀ w, Off (D.lev Λ.S Λ.h Λ.hq Λ.nn Λ.hnn) w → (Λ.𝓕.FamilyHeckePolynomial w).map f.toRingHom = 𝓕0.FamilyHeckePolynomial w) :
    ι.comp β = ι₀.comp b := by
  have key := baseChange_unique hB fin Δ L 𝓕0 𝓕' hg hg' hs hs' _ hb Λ.𝓕 _ hβ f halg hfH
  refine RingHom.ext fun x => (algebraMap F (AlgebraicClosure F)).injective ?_
  have hx := emb_cancel l'.eT l1.eT l0.eT β b f (emb l1 ι) (emb l0 ι₀) hf key x
  exact (emb_eT l1 ι _).symm.trans (hx.trans (emb_eT l0 ι₀ _))

end per

end ArtinGaloisProofs.rk_l6
