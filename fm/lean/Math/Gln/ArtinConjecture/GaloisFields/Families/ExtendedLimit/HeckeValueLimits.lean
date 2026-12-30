import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

theorem hasLim_hecke_values (hS : WeightRingProperties) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {Z : Over b 𝓕.A}
    {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)} {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (h : 𝓕.ZAppr Z χ y Fs) {yn : ∀ n, (Zn n).bar →+* Ql B.p}
    (hyn : ∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)) (s : bT D c) :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (yn n ((Zn n).bT (prT D c n s))))
      (cstQ B.p (y (Z.bT (𝓕.π s)))) := by
  obtain ⟨f, hf, hlim⟩ := h.2.2.2.2.1
  refine hasLim_of_tendsto ((hlim s).congr' ?_)
  filter_upwards [hf, hyn] with n h1 h2
  have := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS h1.1 h1.2 h2.2
  rw [this]
  rfl

theorem exists_Yn {T : Type} [CommRing T] (W : Over b T) (yb : W.bar →+* Ql B.p)
    (φ : ArtinSoluble.Iwasawa b.c'.Br (WeightGroup D) →+* ℂ_[B.p]) (hφ : IsUnramifiedLinearExtension (yb.comp W.bB) φ) :
    ∃ Yn : W.ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p], Yn.comp (W.eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp yb ∧
      Yn.comp (W.eR _) = φ := by
  let _ : Algebra (WeightIwasawaAlgebra D b.c') ℂ_[B.p] := ((algebraMap (Ql B.p) ℂ_[B.p]).comp (yb.comp W.bB)).toAlgebra
  let f1 : Via W.bB →ₐ[WeightIwasawaAlgebra D b.c'] ℂ_[B.p] :=
    { (algebraMap (Ql B.p) ℂ_[B.p]).comp yb with commutes' := fun _ => rfl }
  let f2 : Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')) →ₐ[WeightIwasawaAlgebra D b.c'] ℂ_[B.p] :=
    { φ with commutes' := fun s => RingHom.congr_fun hφ.1 s }
  let L := Algebra.TensorProduct.lift f1 f2 fun _ _ => Commute.all _ _
  refine ⟨L.toRingHom, ?_, ?_⟩
  · refine RingHom.ext fun a => ?_
    have e : W.eL (integersToCompletedUnramified b.c') a = (show Via W.bB from a) ⊗ₜ[WeightIwasawaAlgebra D b.c']
        (1 : Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c'))) := rfl
    refine (congrArg L e).trans ?_
    refine (Algebra.TensorProduct.lift_tmul f1 f2 _ _ _).trans ?_
    refine (congrArg (f1 a * ·) (map_one f2)).trans ?_
    exact mul_one _
  · refine RingHom.ext fun r => ?_
    have e : W.eR (integersToCompletedUnramified b.c') r = (1 : Via W.bB) ⊗ₜ[WeightIwasawaAlgebra D b.c']
        (show Via (S := WeightIwasawaAlgebra D b.c') (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (integersToCompletedUnramified b.c')) from r) := rfl
    refine (congrArg L e).trans ?_
    refine (Algebra.TensorProduct.lift_tmul f1 f2 _ _ _).trans ?_
    refine (congrArg (· * f2 r) (map_one f1)).trans ?_
    exact one_mul _

end ArtinGaloisProofs.UnramifiedIwasawaPoints
