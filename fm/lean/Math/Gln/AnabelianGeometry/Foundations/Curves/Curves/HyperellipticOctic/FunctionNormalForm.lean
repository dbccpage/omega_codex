import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.CoordinateIndependence

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

def isLinearInYFraction (C : KCurve K F f) (h : F) : Prop :=
  ∃ P Q S : K[X], aeval C.x S ≠ 0 ∧ h = (aeval C.x P + aeval C.x Q * C.y) / aeval C.x S

theorem isLinearInYFraction_add (C : KCurve K F f) {a b : F} (ha : isLinearInYFraction C a) (hb : isLinearInYFraction C b) :
    isLinearInYFraction C (a + b) := by
  obtain ⟨P1, Q1, S1, h1, rfl⟩ := ha
  obtain ⟨P2, Q2, S2, h2, rfl⟩ := hb
  refine ⟨P1 * S2 + P2 * S1, Q1 * S2 + Q2 * S1, S1 * S2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
  rw [div_add_div _ _ h1 h2]
  simp only [map_add, map_mul]
  ring

theorem isLinearInYFraction_mul (C : KCurve K F f) {a b : F} (ha : isLinearInYFraction C a) (hb : isLinearInYFraction C b) :
    isLinearInYFraction C (a * b) := by
  obtain ⟨P1, Q1, S1, h1, rfl⟩ := ha
  obtain ⟨P2, Q2, S2, h2, rfl⟩ := hb
  refine ⟨P1 * P2 + Q1 * Q2 * f, P1 * Q2 + P2 * Q1, S1 * S2,
    by rw [map_mul]; exact mul_ne_zero h1 h2, ?_⟩
  rw [div_mul_div_comm, ← map_mul]
  congr 1
  simp only [map_add, map_mul]
  linear_combination (aeval C.x Q1 * aeval C.x Q2) * C.eq

theorem isLinearInYFraction_inv (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a : F} (ha : isLinearInYFraction C a) :
    isLinearInYFraction C a⁻¹ := by
  obtain ⟨P, Q, S, hS, rfl⟩ := ha
  by_cases hN : aeval C.x P + aeval C.x Q * C.y = 0
  · refine ⟨0, 0, 1, by simp, ?_⟩
    rw [hN]; simp
  · have hM : aeval C.x P + aeval C.x (-Q) * C.y ≠ 0 := by
      intro e
      obtain ⟨hP, hQ⟩ := eq_zero_of_aeval_add_aeval_mul_y C hy e
      apply hN; rw [hP, neg_eq_zero.1 hQ]; simp
    refine ⟨S * P, -(S * Q), P ^ 2 - Q ^ 2 * f, ?_, ?_⟩
    · have e : aeval C.x (P ^ 2 - Q ^ 2 * f) =
          (aeval C.x P + aeval C.x Q * C.y) * (aeval C.x P + aeval C.x (-Q) * C.y) := by
        simp only [map_sub, map_mul, map_pow, map_neg]
        linear_combination (aeval C.x Q) ^ 2 * C.eq
      rw [e]; exact mul_ne_zero hN hM
    · rw [inv_div, div_eq_div_iff hN]
      · simp only [map_sub, map_mul, map_pow, map_neg]
        linear_combination (aeval C.x S * aeval C.x Q ^ 2) * C.eq
      · intro e
        apply hN
        have e2 : aeval C.x (P ^ 2 - Q ^ 2 * f) =
            (aeval C.x P + aeval C.x Q * C.y) * (aeval C.x P + aeval C.x (-Q) * C.y) := by
          simp only [map_sub, map_mul, map_pow, map_neg]
          linear_combination (aeval C.x Q) ^ 2 * C.eq
        rw [e2] at e
        exact (mul_eq_zero.1 e).resolve_right hM

theorem isLinearInYFraction_of_y_notMem (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) (h : F) : isLinearInYFraction C h := by
  let E : IntermediateField K F :=
    { carrier := {h | isLinearInYFraction C h}
      mul_mem' := fun ha hb => isLinearInYFraction_mul C ha hb
      add_mem' := fun ha hb => isLinearInYFraction_add C ha hb
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 0, 1, by simp, by simp⟩
      inv_mem' := fun _ ha => isLinearInYFraction_inv C hy ha }
  have hle : adjoin K ({C.x, C.y} : Set F) ≤ E := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  rw [C.gen] at hle
  exact hle (mem_top (x := h))

end K
end PadicSections

end
