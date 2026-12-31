import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ValuationOverIdealStatement

noncomputable section

open NumberField

namespace PadicSections
namespace G

theorem valuationOverIdeal_holds : Nf0DfU := by
  intro C _ L _ _ ι Q hQ
  let φ : 𝓞 L →+* C := ι.comp (algebraMap (𝓞 L) L)
  have hφ : Function.Injective φ :=
    ι.injective.comp (RingOfIntegers.coe_injective (K := L))
  let A : Subring C := φ.range
  let e : 𝓞 L ≃+* A := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h => hφ (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hI : Q.map (e : 𝓞 L →+* A) ≠ ⊤ := by
    intro h
    apply hQ
    have := Ideal.comap_map_of_bijective (e : 𝓞 L →+* A) e.bijective (I := Q)
    rw [← this, h, Ideal.comap_top]
  obtain ⟨u, hA, hu⟩ := Ideal.image_subset_nonunits_valuationSubring (Q.map (e : 𝓞 L →+* A)) hI
  refine ⟨u, fun x => hA ⟨x, rfl⟩, fun x hx => ?_⟩
  have hm : A.subtype (e x) ∈ A.subtype '' (Q.map (e : 𝓞 L →+* A) : Set A) :=
    ⟨e x, Ideal.mem_map_of_mem _ hx, rfl⟩
  have := hu hm
  exact (ValuationSubring.mem_nonunits_iff u).1 this

theorem normBelow_holds : Nf0DfNorm := by
  intro K M L _ _ _ _ _ _ _ _ _ _ Q r hQ hQb hr hN
  have : IsScalarTower (𝓞 K) (𝓞 M) (𝓞 L) := inferInstance
  have : Module.Finite (𝓞 K) (𝓞 M) := inferInstance
  have hPp : (Q.under (𝓞 M)).IsPrime := Ideal.IsPrime.under _ _
  have hpp : (Q.under (𝓞 K)).IsPrime := Ideal.IsPrime.under _ _
  have hpb : Q.under (𝓞 K) ≠ ⊥ := Ideal.under_ne_bot _ hQb
  have : (Q.under (𝓞 M)).LiesOver (Q.under (𝓞 K)) := ⟨(Ideal.under_under (A := 𝓞 K) Q).symm⟩
  have h := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver (Q.under (𝓞 M)) (Q.under (𝓞 K)) hpp hpb
  rw [hN] at h
  set a := Ideal.absNorm (Q.under (𝓞 K))
  set f := (Q.under (𝓞 K)).inertiaDeg' (Q.under (𝓞 M))
  have hf : f ≠ 0 := by
    rintro hf0; rw [hf0, pow_zero] at h; exact hr.one_lt.ne' h
  have hdvd : a ∣ r := h ▸ dvd_pow_self a hf
  rcases hr.eq_one_or_self_of_dvd a hdvd with h1 | h1
  · rw [h1, one_pow] at h; exact absurd h hr.one_lt.ne'
  · exact h1

end G
end PadicSections
