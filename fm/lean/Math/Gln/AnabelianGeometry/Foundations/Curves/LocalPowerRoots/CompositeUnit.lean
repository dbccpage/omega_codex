import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.UnitUpToConstant
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem val_place_add {W : HPlace Ω F} {a a' : F} {e e' : Ω} (h : Val W a e) (h' : Val W a' e') :
    Val W (a + a') (e + e') := by
  show W.1.valuation (a + a' - algebraMap Ω F (e + e')) < 1
  have h1 : W.1.valuation (a - algebraMap Ω F e) < 1 := h
  have h2 : W.1.valuation (a' - algebraMap Ω F e') < 1 := h'
  rw [map_add, show a + a' - (algebraMap Ω F e + algebraMap Ω F e') =
    (a - algebraMap Ω F e) + (a' - algebraMap Ω F e') by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem val_place_neg {W : HPlace Ω F} {a : F} {e : Ω} (h : Val W a e) : Val W (-a) (-e) := by
  show W.1.valuation (-a - algebraMap Ω F (-e)) < 1
  have h1 : W.1.valuation (a - algebraMap Ω F e) < 1 := h
  rw [map_neg, show -a - -algebraMap Ω F e = -(a - algebraMap Ω F e) by ring, Valuation.map_neg]
  exact h1

variable (Q : HPlace Ω F) (O : ValuationSubring Ω) (hd : ∀ a ∈ Q.1, ∃ c, Val Q a c)

def CompositeValuationSubring₃ : ValuationSubring F where
  carrier := {x | ∃ c ∈ O, Val Q x c}
  zero_mem' := ⟨0, O.zero_mem, by simpa using val_place_algebraMap Q (0 : Ω)⟩
  one_mem' := ⟨1, O.one_mem, by simpa using val_place_algebraMap Q (1 : Ω)⟩
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd', hy⟩; exact ⟨c + d, O.add_mem _ _ hc hd', val_place_add hx hy⟩
  mul_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd', hy⟩; exact ⟨c * d, O.mul_mem _ _ hc hd', val_place_mul hx hy⟩
  neg_mem' := by
    rintro x ⟨c, hc, hx⟩; exact ⟨-c, O.neg_mem _ hc, val_place_neg hx⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hxQ : x ∈ Q.1
    · obtain ⟨c, hc⟩ := hd x hxQ
      by_cases hcO : c ∈ O
      · exact Or.inl ⟨c, hcO, hc⟩
      · right
        have hc0 : c ≠ 0 := fun h => hcO (h ▸ O.zero_mem)
        refine ⟨c⁻¹, (O.mem_or_inv_mem c).resolve_left hcO, ?_⟩
        have h1 : Q.1.valuation (x - algebraMap Ω F c) < 1 := hc
        have hvc : Q.1.valuation (algebraMap Ω F c) = 1 := valuation_algebraMap_eq_one_of_const_mem Q.1 Q.2.1 hc0
        have hvx : Q.1.valuation x = 1 := by
          rw [show x = algebraMap Ω F c + (x - algebraMap Ω F c) by ring,
            Valuation.map_add_eq_of_lt_left, hvc]; rw [hvc]; exact h1
        have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hvx; exact zero_ne_one hvx
        show Q.1.valuation (x⁻¹ - algebraMap Ω F c⁻¹) < 1
        rw [map_inv₀, show x⁻¹ - (algebraMap Ω F c)⁻¹ =
          -(x - algebraMap Ω F c) * (x⁻¹ * (algebraMap Ω F c)⁻¹) by
            field_simp [(map_ne_zero (algebraMap Ω F)).2 hc0]; ring]
        rw [map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hvx, hvc]; simpa using h1
    · right
      have h1 : x⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem x).resolve_left hxQ
      refine ⟨0, O.zero_mem, ?_⟩
      show Q.1.valuation (x⁻¹ - algebraMap Ω F 0) < 1
      rw [map_zero, sub_zero]
      by_contra hge; push Not at hge
      have h2 : Q.1.valuation x⁻¹ = 1 := le_antisymm ((Q.1.valuation_le_one_iff _).2 h1) hge
      apply hxQ
      rw [← Q.1.valuation_le_one_iff]
      rw [map_inv₀] at h2
      rw [inv_eq_one.1 h2]

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ}

theorem algebraMap_mem_compositeValuationSubring_iff (Q : HPlace Ω F) (O : ValuationSubring Ω) (hd : ∀ a ∈ Q.1, ∃ c, Val Q a c)
    (c : Ω) : algebraMap Ω F c ∈ CompositeValuationSubring₃ Q O hd ↔ c ∈ O := by
  constructor
  · rintro ⟨c', hc', h⟩; rw [eq_of_val_algebraMap h]; exact hc'
  · intro h; exact ⟨c, h, val_place_algebraMap Q c⟩

theorem mem_and_inv_mem_of_valuation_eq_one₄ (V : ValuationSubring F) {x : F} (hV : V.valuation x = 1) :
    x ∈ V ∧ x⁻¹ ∈ V := by
  refine ⟨(V.valuation_le_one_iff _).1 hV.le, (V.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, hV, inv_one]

theorem valuation_div_eq_one_of_valuation_eq (V : ValuationSubring F) {x y : F} (hx : x ≠ 0)
    (h : V.valuation x = V.valuation y) : y ≠ 0 ∧ V.valuation (x / y) = 1 := by
  have hy : y ≠ 0 := by
    intro h0; rw [h0, map_zero, Valuation.zero_iff] at h; exact hx h
  refine ⟨hy, ?_⟩
  rw [map_div₀, h, div_self]; rw [Valuation.ne_zero_iff]; exact hy

theorem exists_const_isUnitOfValueOneAt_of_composite (hDm : GaussModelUnitStatement) (hM2 : M2) (M : GaussModel b F) {w : M.SpecialFibrePlace} {Q : HPlace Ω F}
    (hQ : M.PlaceReducesTo₂ Q w) (hd : ∀ a ∈ Q.1, ∃ c, Val Q a c) {x : F} (hx : x ≠ 0)
    (hV : (CompositeValuationSubring₃ Q b.O hd).valuation x = 1)
    (hG : ∀ V, LiesOverGaussPoint₂ b x V ∨ LiesOverGaussPoint₂ b x⁻¹ V → V ∈ Set.range M.V) :
    ∃ c0 : Ω, c0 ≠ 0 ∧ IsUnitOfValueOneAt M w (x * algebraMap Ω F c0) := by
  obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_valuation_eq_one₄ _ hV
  obtain ⟨c, hc, hxc⟩ := h1
  obtain ⟨c', hc', hxc'⟩ := h2
  have A := hDm l Ω κ F b M x w Q ⟨c, hc⟩ (fun V hV => hG V (Or.inl hV)) hQ hxc
  have B := hDm l Ω κ F b M x⁻¹ w Q ⟨c', hc'⟩ (fun V hV => hG V (Or.inr hV)) hQ hxc'
  exact exists_const_isUnitOfValueOneAt_of_integral hM2 hx (fun Q' h => ⟨A.1 Q' h, B.1 Q' h⟩) (fun w' h => ⟨A.2 w' h, B.2 w' h⟩)

end
end PadicSections.G.LocalCurveModels
