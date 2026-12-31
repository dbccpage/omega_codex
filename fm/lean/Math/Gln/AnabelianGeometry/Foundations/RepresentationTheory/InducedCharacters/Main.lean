import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.BlockSum
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.NormalizedMatrix

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

theorem inducedClassFunction_sub {G : Type} [Group G] [Finite G] (H : Subgroup G) (f k : H → ℂ) (g : G) :
    inducedClassFunction₂ H (fun h => f h - k h) g = inducedClassFunction₂ H f g - inducedClassFunction₂ H k g := by
  classical
  simp only [inducedClassFunction₂]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem sub_add_eq_neg_add_add_of_eq (A B C D : ℂ) (h : A = B) : A - C + D = -C + D + B := by
  rw [h]; ring

theorem exists_rep_trace_eq_induced_add_const {G : Type} [Group G] [Finite G] (H : Subgroup G) {a : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin a) ℂ) :
    ∃ (c m : ℕ) (R : G →* Matrix.GeneralLinearGroup (Fin m) ℂ), ∀ g,
      trace ((R g).1 : Matrix _ _ ℂ) =
        inducedClassFunction₂ H (fun h => trace ((ρ h).1 : Matrix (Fin a) (Fin a) ℂ)) g + c := by
  classical
  have := Fintype.ofFinite G
  let ρm : H →* Matrix (Fin a) (Fin a) ℂ := (Units.coeHom _).comp ρ
  obtain ⟨R, hR⟩ := exists_generalLinearGroup_rep_trace_eq (CompletedInducedMatrixRep H ρm)
  have hidx := H.card_mul_index
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle : H.index * a ≤ Fintype.card G * a := by
    apply Nat.mul_le_mul_right
    rw [← Nat.card_eq_fintype_card, ← hidx]
    exact Nat.le_mul_of_pos_left _ hpos
  refine ⟨Fintype.card G * a - H.index * a, _, R, fun g => ?_⟩
  rw [hR, completedInducedMatrixRep_trace]
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hG : (Fintype.card G : ℂ) = (Nat.card H : ℂ) * H.index := by
    rw [← Nat.card_eq_fintype_card, ← hidx]; push_cast; ring
  rw [Nat.cast_sub hle]
  simp only [inducedClassFunction₂, Fintype.card_fin]
  have hs : (∑ x : G, if h : x⁻¹ * g * x ∈ H then trace (ρm ⟨_, h⟩) else 0) =
      ∑ x : G, if h : x⁻¹ * g * x ∈ H then trace ((ρ ⟨_, h⟩).1 : Matrix (Fin a) (Fin a) ℂ) else 0 :=
    rfl
  rw [hs]
  push_cast
  rw [hG]
  field_simp
  congr 1
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun x _ => ?_; split_ifs <;> rfl

theorem inductionPreservesVirtualCharacters_holds : InductionPreservesVirtualCharacters := by
  intro G _ _ H φ hφ
  classical
  obtain ⟨a, b, ρ₁, ρ₂, hρ⟩ := hφ
  obtain ⟨c₁, m₁, R₁, hR₁⟩ := exists_rep_trace_eq_induced_add_const H ρ₁
  obtain ⟨c₂, m₂, R₂, hR₂⟩ := exists_rep_trace_eq_induced_add_const H ρ₂
  let A := MatrixRepBlockSum ((Units.coeHom _).comp R₁) (1 : G →* Matrix (Fin c₂) (Fin c₂) ℂ)
  let B := MatrixRepBlockSum ((Units.coeHom _).comp R₂) (1 : G →* Matrix (Fin c₁) (Fin c₁) ℂ)
  obtain ⟨A', hA⟩ := exists_generalLinearGroup_rep_trace_eq A
  obtain ⟨B', hB⟩ := exists_generalLinearGroup_rep_trace_eq B
  refine ⟨_, _, A', B', fun g => ?_⟩
  have hf : φ = fun h => trace ((ρ₁ h).1 : Matrix (Fin a) (Fin a) ℂ) -
      trace ((ρ₂ h).1 : Matrix (Fin b) (Fin b) ℂ) := funext hρ
  rw [hA, hB, matrixRepBlockSum_trace, matrixRepBlockSum_trace, hf, inducedClassFunction_sub]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, MonoidHom.one_apply,
    trace_one, Fintype.card_fin]
  rw [hR₁, hR₂]
  ring

end GreenBrauerCharacters
end G
end PadicSections
