import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDifferInertia

theorem fr_inv_mul_inert {C : Type} [Field C] (p : ℕ) (hp : p.Prime) [CharP (HE.Cl C) p]
    {g h : HE.GK C} {u : ValuationSubring (HE.Cl C)} {d : ℕ}
    (hg : HE.Fr p g u d) (hh : HE.Fr p h u d) : HE.InertAt (g⁻¹ * h) u := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hgu, hgv⟩ := hg
  obtain ⟨_, hhu, hhv⟩ := hh
  have hgg : ∀ b, g (g⁻¹ b) = b := fun b => by
    rw [AlgEquiv.aut_inv]; exact AlgEquiv.apply_symm_apply g b
  have hgi : ∀ b, g⁻¹ b ∈ u ↔ b ∈ u := fun b => by
    have := hgu (g⁻¹ b); rw [hgg] at this; exact this.symm
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hgi, hhu], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  set b := g⁻¹ (h a) with hbdef
  have hb : b ∈ u := (hgi _).2 ((hhu a).2 ha)
  have gb : g b = h a := hgg _
  have e1 := hgv b hb
  have e2 := hhv a ha
  rw [gb] at e1
  have key : (b - a) ^ (p ^ d) = (h a - a ^ (p ^ d)) - (h a - b ^ (p ^ d)) := by
    rw [sub_pow_char_pow]; ring
  have hlt : u.valuation ((b - a) ^ (p ^ d)) < 1 := by
    rw [key]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 e1)
  rw [map_pow] at hlt
  by_contra hc
  push_neg at hc
  exact absurd hlt (not_lt.2 (one_le_pow_of_one_le' hc _))

end FrobeniusDifferInertia
end G
end PadicSections
