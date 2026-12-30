import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ShiftedDatum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumComparison
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

variable {B : Base}

theorem alg_inj [CanP] {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    Function.Injective (algebraMap 𝓕.A 𝓕.TT) := by
  intro a b h
  have h' := congrArg (fun z : integralClosure 𝓕.A (FractionRing 𝓕.A) => (z : FractionRing 𝓕.A)) h
  exact IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) h'

theorem away_key {A T : Type} [CommRing A] [CommRing T] [IsDomain T] (f : A →+* T) (a : A) (hf : f a ≠ 0) (t : T)
    (hsurj : Function.Surjective (Localization.awayMap f a)) : ∃ (b : A) (k : ℕ), f b = t * f a ^ k := by
  obtain ⟨zz, hzz⟩ := hsurj (algebraMap T _ t)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) zz
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 s.2
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk'] at hzz
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hzz
  have := IsLocalization.injective (M := Submonoid.powers (f a)) (Localization.Away (f a))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf) hzz
  refine ⟨b, k, this.trans ?_⟩
  show t * f (s : A) = t * f a ^ k
  rw [← hk, map_pow]

theorem transfer [CanP] (hUp : Up) (hAF : FamilyThroughAnchorTheorems) {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (t : 𝓕.TT) (z : 𝓕.TT →+* Ql B.p) (hz : 𝓕.LiesOverAnchor z) (hzt : z t ≠ 0) :
    ∃ h0 : 𝓕.A, 𝓕.x0 h0 ≠ 0 ∧ ∀ y : 𝓕.TT →+* Ql B.p, y (algebraMap _ _ h0) ≠ 0 → y t ≠ 0 := by
  obtain ⟨H, C, rfl, h0C, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨h21, h21k, -, -, hgx, -⟩ := (hAF B D c H C 𝓕.can h0C).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, ⟨J, -, -, hJg, -⟩, -⟩ := h21
  obtain ⟨a, haJ, hxa⟩ := (hJg (Ql B.p) 𝓕.x0).1 hgx
  have hbij := h21k.2 J hJg a haJ
  have hza : ∀ a' : 𝓕.A, z (algebraMap 𝓕.A 𝓕.TT a') = 𝓕.x0 a' := fun a' => by
    rw [← RingHom.comp_apply, hz]
  set u : 𝓕.TT := algebraMap 𝓕.A 𝓕.TT a with hu
  have hu0 : u ≠ 0 := fun h0 => hxa (by rw [← hza, ← hu, h0, map_zero])
  obtain ⟨b, k, key⟩ := away_key (algebraMap 𝓕.A 𝓕.TT) a hu0 t hbij.2
  refine ⟨a * b, ?_, fun y hy => ?_⟩
  · rw [map_mul, ← hza b, key, map_mul, map_pow, hza]
    exact mul_ne_zero hxa (mul_ne_zero hzt (pow_ne_zero _ hxa))
  · rw [map_mul, map_mul] at hy
    have hb : y (algebraMap 𝓕.A 𝓕.TT b) ≠ 0 := right_ne_zero_of_mul hy
    rw [key, map_mul] at hb
    exact left_ne_zero_of_mul hb

end ArtinGaloisProofs.ShiftedDatumComparison
