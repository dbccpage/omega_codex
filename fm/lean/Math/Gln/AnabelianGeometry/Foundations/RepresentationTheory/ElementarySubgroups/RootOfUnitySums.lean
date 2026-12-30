import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem inducedClassFunction₂_sum {G : Type} [Group G] [Finite G] (E : Subgroup G) {n : ℕ}
    (a : Fin n → ℂ) (φ : Fin n → E → ℂ) (y : G) :
    inducedClassFunction₂ E (fun h => ∑ i, a i * φ i h) y = ∑ i, a i * inducedClassFunction₂ E (φ i) y := by
  classical
  unfold inducedClassFunction₂
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

theorem vc_hom {E : Type} [Group E] (χ : E →* ℂˣ) : IsVirtualCharacter₂ (fun h => (χ h : ℂ)) := by
  refine ⟨1, 0, (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).comp χ,
    1, fun g => ?_⟩
  simp

theorem vc_pow {E : Type} [Group E] (χ : E →* ℂˣ) (j : ℕ) :
    IsVirtualCharacter₂ (fun h => (χ h : ℂ) ^ j) := by
  obtain ⟨a, b, r1, r2, h⟩ := vc_hom ((powMonoidHom j).comp χ)
  exact ⟨a, b, r1, r2, fun g => by rw [← h g]; simp⟩

theorem sum_pow_fin_of_pow_eq_one (w : ℂ) (m : ℕ) (hm : 0 < m) (hw : w ^ m = 1) :
    ∑ j : Fin m, w ^ (j : ℕ) = if w = 1 then (m : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) m]
  split_ifs with h1
  · simp [h1]
  · have h2 := geom_sum_mul w m
    rw [hw, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1)

end GreenBrauerCharacters
end G
end PadicSections
