import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.MaximalIdeal

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem exists_place_over_maximal_ideal₂ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)]
    (𝔮 : Ideal (𝓞 (Fx W))) (h𝔮 : 𝔮.IsMaximal) : ∃ u, u ≠ ⊤ ∧ pu W u = 𝔮 := by
  let f : 𝓞 (Fx W) →+* HE.Cl ℚ :=
    (algebraMap (Fx W) (HE.Cl ℚ)).comp (algebraMap (𝓞 (Fx W)) (Fx W))
  have hf : Function.Injective f :=
    (algebraMap (Fx W) (HE.Cl ℚ)).injective.comp RingOfIntegers.coe_injective
  let e := f.rangeRestrict
  have he : Function.Surjective e := f.rangeRestrict_surjective
  have hker : RingHom.ker e ≤ 𝔮 := by
    intro x hx
    have h0 : f x = f 0 := by
      rw [map_zero]
      have := congrArg Subtype.val ((RingHom.mem_ker).mp hx)
      simpa [e] using this
    rw [hf h0]; exact 𝔮.zero_mem
  have hmax : (𝔮.map e).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le he hker
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring (𝔮.map e) hmax.ne_top
  have hin : ∀ x ∈ 𝔮, f x ∈ B.nonunits := fun x hx =>
    hB ⟨e x, Ideal.mem_map_of_mem e hx, rfl⟩
  have hle : 𝔮 ≤ pu W B := by
    intro x hx
    rw [mem_pu_iff_valuation_lt_one]
    exact (ValuationSubring.mem_nonunits_iff B).mp (hin x hx)
  have hpu : pu W B = 𝔮 := (h𝔮.eq_of_le (pu_isPrime W B).ne_top hle).symm
  refine ⟨B, ?_, hpu⟩
  intro hT
  have hnb : 𝔮 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔮 (RingOfIntegers.not_isField (Fx W))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
  have hfx : f x ≠ 0 := by
    intro h; exact hx0 (hf (h.trans (map_zero f).symm))
  rcases (ValuationSubring.mem_nonunits_iff_or B).mp (hin x hx) with h | h
  · exact hfx h
  · exact h (by rw [hT]; exact ValuationSubring.mem_top _)

end RealQuadraticModularity
end G
end PadicSections
