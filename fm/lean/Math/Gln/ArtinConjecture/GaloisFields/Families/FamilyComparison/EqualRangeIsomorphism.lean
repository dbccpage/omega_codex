import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three

theorem range_char {S T 𝕂 : Type} [CommRing S] [CommRing T] [IsDomain T] [Algebra S T] [Algebra.IsIntegral S T]
    [IsIntegrallyClosed T] [Field 𝕂] (ι : T →+* 𝕂) (hι : Function.Injective ι) (R : Subring T)
    (hR : ∀ a : T, ∃ u ∈ R, ∃ v ∈ R, v ≠ 0 ∧ v * a = u) (z : 𝕂) :
    z ∈ ι.range ↔ (∃ u ∈ R.map ι, ∃ v ∈ R.map ι, v ≠ 0 ∧ v * z = u) ∧
      (ι.comp (algebraMap S T)).IsIntegralElem z := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨u, hu, v, hv, hv0, hvu⟩ := hR a
    refine ⟨⟨ι u, Subring.mem_map.mpr ⟨u, hu, rfl⟩, ι v, Subring.mem_map.mpr ⟨v, hv, rfl⟩,
      (map_ne_zero_iff ι hι).mpr hv0, by rw [← map_mul, hvu]⟩, ?_⟩
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := S) a
    exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, hpa, map_zero]⟩
  · rintro ⟨⟨u, hu, v, hv, hv0, hvu⟩, p, hp, hpz⟩
    obtain ⟨u', -, rfl⟩ := Subring.mem_map.mp hu
    obtain ⟨v', -, rfl⟩ := Subring.mem_map.mp hv
    let L : FractionRing T →+* 𝕂 := IsFractionRing.lift hι
    have hv'0 : v' ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    set w : FractionRing T := algebraMap T (FractionRing T) u' / algebraMap T (FractionRing T) v' with hw
    have hLw : L w = z := by
      rw [hw, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rw [div_eq_iff hv0, mul_comm, hvu]
    have hint : IsIntegral T w := by
      refine ⟨p.map (algebraMap S T), hp.map _, ?_⟩
      apply L.injective
      rw [map_zero, Polynomial.eval₂_map, Polynomial.hom_eval₂, hLw]
      have : L.comp ((algebraMap T (FractionRing T)).comp (algebraMap S T)) = ι.comp (algebraMap S T) := by
        ext s; simp [L]
      rw [this, hpz]
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := T) (K := FractionRing T)).mp hint
    refine ⟨y, ?_⟩
    rw [← hLw, ← hy]
    simp [L]

theorem iso_of_range {T T' 𝕂 : Type} [CommRing T] [CommRing T'] [CommRing 𝕂] (ι : T →+* 𝕂) (ι' : T' →+* 𝕂)
    (hι : Function.Injective ι) (hι' : Function.Injective ι') (h : ι.range = ι'.range) :
    ∃ e : T ≃+* T', ι'.comp e.toRingHom = ι := by
  let e1 : T ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab => hι (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let e2 : T' ≃+* ι'.range := RingEquiv.ofBijective ι'.rangeRestrict
    ⟨fun a b hab => hι' (congrArg Subtype.val hab), ι'.rangeRestrict_surjective⟩
  refine ⟨e1.trans ((RingEquiv.subringCongr h).trans e2.symm), ?_⟩
  ext a
  have key : ∀ x : ι'.range, ι' (e2.symm x) = x := fun x => by
    conv_rhs => rw [← e2.apply_symm_apply x]
    rfl
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.trans_apply]
  rw [key]
  rfl

end ArtinGaloisProofs.F12_three
