import Mathlib

namespace PadicSections
namespace G
namespace ValuationExtensionAlgebraic

theorem ext_val {T T' : Type} [Field T] [Field T'] (e : T' →+* T) (P : ValuationSubring T') :
    ∃ V : ValuationSubring T, ∀ z, e z ∈ V ↔ z ∈ P := by
  obtain ⟨V, h, hloc⟩ := (LocalSubring.map e P.toLocalSubring).exists_le_valuationSubring
  refine ⟨V, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · by_contra hzP
    have hz0 : z ≠ 0 := by rintro rfl; exact hzP P.zero_mem
    have hinv : z⁻¹ ∈ P := (P.mem_or_inv_mem z).resolve_left hzP
    have hmem : e z⁻¹ ∈ (LocalSubring.map e P.toLocalSubring).toSubring := by
      rw [LocalSubring.map_toSubring]; exact ⟨z⁻¹, hinv, rfl⟩
    let a : (LocalSubring.map e P.toLocalSubring).toSubring := ⟨e z⁻¹, hmem⟩
    have hu : IsUnit (Subring.inclusion h a) := by
      refine isUnit_iff_exists_inv.mpr ⟨(⟨e z, hz⟩ : V.toSubring), ?_⟩
      apply Subtype.ext
      show e z⁻¹ * e z = 1
      rw [← map_mul, inv_mul_cancel₀ hz0, map_one]
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit a hu)
    have hbv : (b : T) = e z := by
      have h1 : (e z⁻¹) * (b : T) = 1 := congrArg Subtype.val hb
      rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, inv_inv]
    have hbm : (b : T) ∈ P.toSubring.map e := b.2
    obtain ⟨w, hw, hwe⟩ := Subring.mem_map.mp hbm
    rw [hbv] at hwe
    exact hzP (e.injective hwe ▸ hw)
  · exact h (show e z ∈ (LocalSubring.map e P.toLocalSubring).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨z, hz, rfl⟩)

theorem top_of_alg {T : Type} [Field T] (Q : ValuationSubring T) (M : Subfield T) (hMQ : ∀ t ∈ M, t ∈ Q)
    (halg : ∀ f : T, IsAlgebraic M f) (f : T) : f ∈ Q := by
  have hi : IsIntegral M f := (halg f).isIntegral
  let φ : M →+* Q :=
    { toFun := fun t => ⟨t, hMQ t t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hQ : IsIntegral Q (RingHom.id T f) := IsIntegral.map_of_comp_eq φ (RingHom.id T) (by ext; rfl) hi
  have hv : Q.valuation.Integers Q :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun x => Q.valuation_le_one x
      exists_of_le_one := fun {r} hr => ⟨⟨r, Q.mem_of_valuation_le_one r hr⟩, rfl⟩ }
  exact Q.mem_of_valuation_le_one f (hv.mem_of_integral hQ)

end ValuationExtensionAlgebraic
end G
end PadicSections
