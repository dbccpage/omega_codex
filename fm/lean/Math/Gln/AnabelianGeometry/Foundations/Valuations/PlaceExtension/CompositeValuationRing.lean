import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace CompositeValuationRing₂

variable {Ω : Type} [Field Ω]

theorem inv_mem_of_unit (A : ValuationSubring Ω) {x : Ω} (hx : x ∈ A) (hu : IsUnit (⟨x, hx⟩ : A)) :
    x⁻¹ ∈ A := by
  obtain ⟨u, hu⟩ := hu
  have h1 : ((((u⁻¹ : Aˣ) : A) : Ω)) * x = 1 := by
    have := congrArg Subtype.val (u.inv_mul)
    rw [hu] at this
    exact this
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact (((u⁻¹ : Aˣ) : A)).2

theorem rho_inv (s : Sp Ω) {x : Ω} (hx : x ∈ s.w) (hx' : x⁻¹ ∈ s.w) (h0 : x ≠ 0) :
    s.ρ ⟨x⁻¹, hx'⟩ = (s.ρ ⟨x, hx⟩)⁻¹ := by
  have : s.ρ ⟨x⁻¹, hx'⟩ * s.ρ ⟨x, hx⟩ = 1 := by
    rw [← map_mul]
    have e : (⟨x⁻¹, hx'⟩ : s.w) * ⟨x, hx⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    rw [e, map_one]
  exact eq_inv_of_mul_eq_one_left this

theorem unit_of_rho_ne (s : Sp Ω) {x : Ω} (hx : x ∈ s.w) (h : s.ρ ⟨x, hx⟩ ≠ 0) :
    IsUnit (⟨x, hx⟩ : s.w) := by
  have := s.loc
  exact isUnit_of_map_unit s.ρ _ (IsUnit.mk0 _ h)

theorem rho_eq_zero_of_not_unit (s : Sp Ω) {x : Ω} (hx : x ∈ s.w) (h : ¬ IsUnit (⟨x, hx⟩ : s.w)) :
    s.ρ ⟨x, hx⟩ = 0 := by
  by_contra h'
  exact h (unit_of_rho_ne s hx h')

def compositeValuationSubring₄ (a b : Sp Ω) : ValuationSubring Ω where
  carrier := {x | ∃ hx : x ∈ a.w, a.ρ ⟨x, hx⟩ ∈ b.w}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have e : (⟨x * y, mul_mem hx hy⟩ : a.w) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul]
    exact mul_mem hx' hy'
  one_mem' := by
    refine ⟨a.w.one_mem, ?_⟩
    have e : (⟨1, a.w.one_mem⟩ : a.w) = 1 := rfl
    rw [e, map_one]
    exact b.w.one_mem
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, ?_⟩
    have e : (⟨x + y, add_mem hx hy⟩ : a.w) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add]
    exact add_mem hx' hy'
  zero_mem' := by
    refine ⟨a.w.zero_mem, ?_⟩
    have e : (⟨0, a.w.zero_mem⟩ : a.w) = 0 := rfl
    rw [e, map_zero]
    exact b.w.zero_mem
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨neg_mem hx, ?_⟩
    have e : (⟨-x, neg_mem hx⟩ : a.w) = -⟨x, hx⟩ := rfl
    rw [e, map_neg]
    exact neg_mem hx'
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ a.w
    · by_cases hb : a.ρ ⟨x, hx⟩ ∈ b.w
      · exact Or.inl ⟨hx, hb⟩
      · right
        have hne : a.ρ ⟨x, hx⟩ ≠ 0 := fun h0 => hb (h0 ▸ b.w.zero_mem)
        have hu := unit_of_rho_ne a hx hne
        have hx0 : x ≠ 0 := by
          intro h0
          subst h0
          apply hne
          have e : (⟨0, hx⟩ : a.w) = 0 := rfl
          rw [e, map_zero]
        have hxi := inv_mem_of_unit a.w hx hu
        refine ⟨hxi, ?_⟩
        rw [rho_inv a hx hxi hx0]
        exact (b.w.mem_or_inv_mem _).resolve_left hb
    · right
      have hxi : x⁻¹ ∈ a.w := (a.w.mem_or_inv_mem x).resolve_left hx
      have hnu : ¬ IsUnit (⟨x⁻¹, hxi⟩ : a.w) := by
        intro hu
        have := inv_mem_of_unit a.w hxi hu
        rw [inv_inv] at this
        exact hx this
      refine ⟨hxi, ?_⟩
      rw [rho_eq_zero_of_not_unit a hxi hnu]
      exact b.w.zero_mem

end CompositeValuationRing₂

end PadicSections.G.ThetaVarieties
