import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.MonomialValue.FactorialPower
noncomputable section
open Classical IntermediateField Filter
namespace PadicSections.G.LocalCurveModels

theorem finiteFunctionsForValuationRings_holds : FiniteFunctionsForValuationRings := by
  intro l _ Ω κ F _ _ _ _ b t h hF ht hh
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨x0, hx0, halg0⟩ := hF.2.1
  have : FiniteDimensional Ω⟮t⟯ F := finiteDimensional_adjoin_of_transcendental₂ hF.1 x0 hx0 halg0 t ht
  by_contra hne
  push Not at hne
  choose W _ hW2 using hne
  let U : Ultrafilter (Finset (Ω × Ω × ℤ)) := Ultrafilter.of atTop
  let Fl : Filter (Finset (Ω × Ω × ℤ)) := (U : Filter (Finset (Ω × Ω × ℤ)))
  have hFl : Fl.NeBot := Ultrafilter.neBot U
  let Vi : ValuationSubring F :=
    { carrier := {x | ∀ᶠ S in Fl, x ∈ W S}
      mul_mem' := fun {a c} (ha : ∀ᶠ S in Fl, a ∈ W S)
          (hc : ∀ᶠ S in Fl, c ∈ W S) =>
        show ∀ᶠ S in Fl, a * c ∈ W S from (ha.and hc).mono fun S hS => mul_mem hS.1 hS.2
      one_mem' := Eventually.of_forall fun S => one_mem (W S)
      add_mem' := fun {a c} (ha : ∀ᶠ S in Fl, a ∈ W S)
          (hc : ∀ᶠ S in Fl, c ∈ W S) =>
        show ∀ᶠ S in Fl, a + c ∈ W S from (ha.and hc).mono fun S hS => add_mem hS.1 hS.2
      zero_mem' := Eventually.of_forall fun S => zero_mem (W S)
      neg_mem' := fun {a} (ha : ∀ᶠ S in Fl, a ∈ W S) =>
        show ∀ᶠ S in Fl, -a ∈ W S from ha.mono fun S hS => neg_mem hS
      mem_or_inv_mem' := fun x => by
        by_cases hx : ∀ᶠ S in Fl, x ∈ W S
        · exact Or.inl hx
        · refine Or.inr ?_
          exact (Ultrafilter.eventually_not.mpr hx).mono fun S hS =>
            ((W S).mem_or_inv_mem x).resolve_left hS }
  obtain ⟨α, c, -, j, hj⟩ := exists_hasMonomialValue_pow_factorial ht Vi hh
  set N := (Module.finrank Ω⟮t⟯ F).factorial
  set y := algebraMap Ω F c * (t - algebraMap Ω F α) ^ j with hy
  have hN0 : Vi.valuation (h ^ N) ≠ 0 := fun h0 => pow_ne_zero N hh ((Valuation.zero_iff _).mp h0)
  have hy0 : Vi.valuation y ≠ 0 := hj ▸ hN0
  let z := h ^ N * y⁻¹
  have hz1 : Vi.valuation z = 1 := by
    show Vi.valuation (h ^ N * y⁻¹) = 1
    rw [map_mul, map_inv₀, hj, mul_inv_cancel₀ hy0]
  have hzV : ∀ᶠ S in Fl, z ∈ W S := (Vi.valuation_le_one_iff z).mp hz1.le
  have hzV' : ∀ᶠ S in Fl, z⁻¹ ∈ W S :=
    (Vi.valuation_le_one_iff z⁻¹).mp (by rw [map_inv₀, hz1, inv_one])
  have hq : ∀ᶠ S in Fl, ({(c, α, j)} : Finset (Ω × Ω × ℤ)) ≤ S :=
    Ultrafilter.of_le _ (eventually_ge_atTop _)
  obtain ⟨S, ⟨hS1, hS2⟩, hS3⟩ := ((hzV.and hzV').and hq).exists
  apply hW2 S (c, α, j) (Finset.singleton_subset_iff.mp hS3)
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Valuation.map_zero] at hz1; exact zero_ne_one hz1
  have hvz0 : 0 < (W S).valuation z := by
    rw [zero_lt_iff]
    exact fun h0 => hz0 ((Valuation.zero_iff _).mp h0)
  have e1 : (W S).valuation z ≤ 1 := ((W S).valuation_le_one_iff z).mpr hS1
  have e2 : (W S).valuation z⁻¹ ≤ 1 := ((W S).valuation_le_one_iff z⁻¹).mpr hS2
  rw [map_inv₀, inv_le_one₀ hvz0] at e2
  have e3 : (W S).valuation (h ^ N * y⁻¹) = 1 := le_antisymm e1 e2
  have hy1 : y ≠ 0 := fun h0 => hy0 (by rw [h0, Valuation.map_zero])
  rw [map_mul, map_inv₀, mul_inv_eq_one₀] at e3
  · exact e3
  · exact fun h0 => hy1 ((Valuation.zero_iff _).mp h0)

end PadicSections.G.LocalCurveModels
