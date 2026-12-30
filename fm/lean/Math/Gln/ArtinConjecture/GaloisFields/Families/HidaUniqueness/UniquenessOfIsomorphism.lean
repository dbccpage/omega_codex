import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.Assembly
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointUniqueness
open DworkFamily.St (Ql)

def HidaFamiliesEventuallyIsomorphic : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  HidaFamilyExistence → SeparatingElementExists₄ → SeparatingPolynomialVanishes → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn Zn' : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn → ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn' →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → Cap 𝓕 Z Zn' χ y Fs →
    ∀ᶠ n in NatHyperfilter₂, ∃ e : (Zn n).Z ≃+* (Zn' n).Z, (∀ t, e ((Zn n).ρ t) = (Zn' n).ρ t) ∧
      ∀ a : WeightIwasawaAlgebra D b.c', e (algebraMap _ (Zn n).Z a) = algebraMap _ (Zn' n).Z a

section bar
variable {R₁ R₂ : Type} [CommRing R₁] [IsDomain R₁] [CommRing R₂] [IsDomain R₂]

def normalisationMap (e : R₁ ≃+* R₂) : integralClosure R₁ (FractionRing R₁) →+* integralClosure R₂ (FractionRing R₂) :=
  ((IsFractionRing.ringEquivOfRingEquiv e : FractionRing R₁ ≃+* FractionRing R₂).toRingHom.comp
    (integralClosure R₁ (FractionRing R₁)).val.toRingHom).codRestrict (integralClosure R₂ (FractionRing R₂))
    (fun x => by
      have h : (algebraMap R₂ (FractionRing R₂)).comp (e : R₁ →+* R₂) =
          (IsFractionRing.ringEquivOfRingEquiv e : FractionRing R₁ ≃+* FractionRing R₂).toRingHom.comp
            (algebraMap R₁ (FractionRing R₁)) := by
        ext a
        simp
      exact IsIntegral.map_of_comp_eq (e : R₁ →+* R₂) _ h x.2)

omit [IsDomain R₁] [IsDomain R₂] in
theorem coe_normalisationMap (e : R₁ ≃+* R₂) (x : integralClosure R₁ (FractionRing R₁)) :
    (normalisationMap e x : FractionRing R₂) = IsFractionRing.ringEquivOfRingEquiv e (x : FractionRing R₁) := rfl

omit [IsDomain R₁] [IsDomain R₂] in
theorem normalisationMap_algebraMap (e : R₁ ≃+* R₂) (z : R₁) :
    normalisationMap e (algebraMap R₁ (integralClosure R₁ (FractionRing R₁)) z) =
      algebraMap R₂ (integralClosure R₂ (FractionRing R₂)) (e z) := by
  apply Subtype.ext
  rw [coe_normalisationMap]
  show IsFractionRing.ringEquivOfRingEquiv e (algebraMap R₁ (FractionRing R₁) z) = algebraMap R₂ (FractionRing R₂) (e z)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap e z

omit [IsDomain R₁] [IsDomain R₂] in
theorem normalisationMap_symm_apply (e : R₁ ≃+* R₂) (x : integralClosure R₁ (FractionRing R₁)) : normalisationMap e.symm (normalisationMap e x) = x := by
  apply Subtype.ext
  rw [coe_normalisationMap, coe_normalisationMap]
  exact (IsFractionRing.ringEquivOfRingEquiv e : FractionRing R₁ ≃+* FractionRing R₂).symm_apply_apply _
end bar

section tr
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {n : ℕ}

omit [CanP] in
theorem onH_comp_normalisationMap_iff (Z₁ Z₂ : Over b (AbstractLevelHeckeAlgebra D c n)) (e : Z₁.Z ≃+* Z₂.Z) (hρ : ∀ t, e (Z₁.ρ t) = Z₂.ρ t)
    (ha : ∀ a : WeightIwasawaAlgebra D b.c', e (algebraMap _ Z₁.Z a) = algebraMap _ Z₂.Z a) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (χ : Arith D)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (y₂ : Z₂.bar →+* Ql B.p) : FormLiesOnHidaFamily Z₁ x χ φ (y₂.comp (normalisationMap e)) ↔ FormLiesOnHidaFamily Z₂ x χ φ y₂ := by
  have h1 : (y₂.comp (normalisationMap e)).comp Z₁.bB = y₂.comp Z₂.bB := by
    ext a
    simp only [RingHom.comp_apply, Over.bB]
    rw [normalisationMap_algebraMap, ha]
  have h2 : (y₂.comp (normalisationMap e)).comp Z₁.bT = y₂.comp Z₂.bT := by
    ext t
    simp only [RingHom.comp_apply, Over.bT]
    rw [normalisationMap_algebraMap, hρ]
  unfold FormLiesOnHidaFamily
  rw [h1, h2]

omit [CanP] in
theorem cap_tr (Z₁ Z₂ : Over b (AbstractLevelHeckeAlgebra D c n)) (e : Z₁.Z ≃+* Z₂.Z) (hρ : ∀ t, e (Z₁.ρ t) = Z₂.ρ t)
    (ha : ∀ a : WeightIwasawaAlgebra D b.c', e (algebraMap _ Z₁.Z a) = algebraMap _ Z₂.Z a) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (χ : Arith D)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) (h : ∃! y₂, FormLiesOnHidaFamily Z₂ x χ φ y₂) : ∃! y₁, FormLiesOnHidaFamily Z₁ x χ φ y₁ := by
  obtain ⟨y₂, hy₂, hu⟩ := h
  have hρ' : ∀ t, e.symm (Z₂.ρ t) = Z₁.ρ t := fun t => by rw [← hρ t, RingEquiv.symm_apply_apply]
  have ha' : ∀ a : WeightIwasawaAlgebra D b.c', e.symm (algebraMap _ Z₂.Z a) = algebraMap _ Z₁.Z a := fun a => by
    rw [← ha a, RingEquiv.symm_apply_apply]
  refine ⟨y₂.comp (normalisationMap e), (onH_comp_normalisationMap_iff Z₁ Z₂ e hρ ha x χ φ y₂).2 hy₂, fun y₁ hy₁ => ?_⟩
  have hz : y₁.comp (normalisationMap e.symm) = y₂ :=
    hu _ ((onH_comp_normalisationMap_iff Z₂ Z₁ e.symm hρ' ha' x χ φ y₁).2 hy₁)
  rw [← hz]
  ext w
  simp only [RingHom.comp_apply]
  rw [normalisationMap_symm_apply]
end tr

theorem uniq_of_iso (hI : HidaFamiliesEventuallyIsomorphic) : HidaFamilySequenceUnique := by
  intro _ hH h13 h13o hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn Zn' hC1 hC1' χ y Fs hy hc hc' χ' y' Fs' _ hc2
  filter_upwards [hI hH h13 h13o hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn Zn' hC1 hC1' χ y Fs hy hc hc', hc2]
    with n hn h2
  obtain ⟨e, hρ, ha⟩ := hn
  exact cap_tr (Zn n) (Zn' n) e hρ ha _ χ' (Fs' n) h2

end ArtinGaloisProofs.PointUniqueness
