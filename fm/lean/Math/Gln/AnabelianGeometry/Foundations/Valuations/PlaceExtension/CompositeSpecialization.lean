import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeValuationRing

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace SpecializationComposition

open CompositeValuationRing₂

variable {Ω : Type} [Field Ω]

def comp (a b : Sp Ω) : Sp Ω where
  w := compositeValuationSubring₄ a b
  ρ :=
    { toFun := fun x => b.ρ ⟨a.ρ ⟨x.1, x.2.fst⟩, x.2.snd⟩
      map_one' := by
        show b.ρ ⟨a.ρ ⟨1, _⟩, _⟩ = 1
        have e1 : (⟨1, a.w.one_mem⟩ : a.w) = 1 := rfl
        have e2 : (⟨a.ρ ⟨1, a.w.one_mem⟩, by rw [e1, map_one]; exact b.w.one_mem⟩ : b.w) = 1 :=
          Subtype.ext (show a.ρ ⟨1, a.w.one_mem⟩ = (1 : Ω) by rw [e1, map_one])
        rw [e2, map_one]
      map_mul' := by
        intro x y
        show b.ρ ⟨a.ρ ⟨x.1 * y.1, _⟩, _⟩ = b.ρ ⟨a.ρ ⟨x.1, _⟩, _⟩ * b.ρ ⟨a.ρ ⟨y.1, _⟩, _⟩
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        show a.ρ ⟨x.1 * y.1, _⟩ = a.ρ ⟨x.1, _⟩ * a.ρ ⟨y.1, _⟩
        rw [← map_mul]
        rfl
      map_zero' := by
        show b.ρ ⟨a.ρ ⟨0, _⟩, _⟩ = 0
        have e1 : (⟨0, a.w.zero_mem⟩ : a.w) = 0 := rfl
        have e2 : (⟨a.ρ ⟨0, a.w.zero_mem⟩, by rw [e1, map_zero]; exact b.w.zero_mem⟩ : b.w) = 0 :=
          Subtype.ext (show a.ρ ⟨0, a.w.zero_mem⟩ = (0 : Ω) by rw [e1, map_zero])
        rw [e2, map_zero]
      map_add' := by
        intro x y
        show b.ρ ⟨a.ρ ⟨x.1 + y.1, _⟩, _⟩ = b.ρ ⟨a.ρ ⟨x.1, _⟩, _⟩ + b.ρ ⟨a.ρ ⟨y.1, _⟩, _⟩
        rw [← map_add]
        congr 1
        apply Subtype.ext
        show a.ρ ⟨x.1 + y.1, _⟩ = a.ρ ⟨x.1, _⟩ + a.ρ ⟨y.1, _⟩
        rw [← map_add]
        rfl }
  loc := by
    constructor
    rintro ⟨x, hx, hx'⟩ hu
    have hub : IsUnit (⟨a.ρ ⟨x, hx⟩, hx'⟩ : b.w) := by
      have := b.loc
      exact isUnit_of_map_unit b.ρ _ hu
    have hne : a.ρ ⟨x, hx⟩ ≠ 0 := fun h0 => hub.ne_zero (Subtype.ext h0)
    have hua := unit_of_rho_ne a hx hne
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      apply hne
      have e : (⟨0, hx⟩ : a.w) = 0 := rfl
      rw [e, map_zero]
    have hxi := inv_mem_of_unit a.w hx hua
    have hbi := inv_mem_of_unit b.w hx' hub
    have hmem : x⁻¹ ∈ compositeValuationSubring₄ a b := ⟨hxi, by rw [rho_inv a hx hxi hx0]; exact hbi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem to_comp {a b : Sp Ω} {x y z : Ω} (h1 : a.SpecializesTo₂ x y) (h2 : b.SpecializesTo₂ y z) : (comp a b).SpecializesTo₂ x z := by
  obtain ⟨hx, rfl⟩ := h1
  obtain ⟨hy, rfl⟩ := h2
  exact ⟨⟨hx, hy⟩, rfl⟩

theorem specializationOver_comp {K : Type} [Field K] [Algebra K Ω] {L : IntermediateField K Ω} {a b : Sp Ω}
    (ha : a.IsSpecializationOver L) (hb : b.IsSpecializationOver L) : (comp a b).IsSpecializationOver L :=
  fun c hc => to_comp (ha c hc) (hb c hc)

theorem to_unique (s : Sp Ω) {x y y' : Ω} (h1 : s.SpecializesTo₂ x y) (h2 : s.SpecializesTo₂ x y') : y = y' := by
  obtain ⟨hx, rfl⟩ := h1
  obtain ⟨hx', rfl⟩ := h2
  rfl

theorem to_inv (s : Sp Ω) {x y : Ω} (h : s.SpecializesTo₂ x y) (hy : y ≠ 0) : s.SpecializesTo₂ x⁻¹ y⁻¹ := by
  obtain ⟨hx, rfl⟩ := h
  have hu := unit_of_rho_ne s hx hy
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    apply hy
    have e : (⟨0, hx⟩ : s.w) = 0 := rfl
    rw [e, map_zero]
  have hxi := inv_mem_of_unit s.w hx hu
  exact ⟨hxi, rho_inv s hx hxi hx0⟩

theorem to_mul (s : Sp Ω) {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨mul_mem ha ha', by rw [← map_mul]; rfl⟩

theorem to_div (s : Sp Ω) {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') (hb : b' ≠ 0) :
    s.SpecializesTo₂ (a / a') (b / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact to_mul s h1 (to_inv s h2 hb)

end SpecializationComposition

end PadicSections.G.ThetaVarieties
