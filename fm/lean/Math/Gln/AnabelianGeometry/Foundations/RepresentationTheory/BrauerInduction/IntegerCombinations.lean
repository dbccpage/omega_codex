import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.VirtualCharacters

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace DescMain

open PadicSections.G.GreenBrauerCharacters.BrauerInductionSpan PadicSections.G.GreenBrauerCharacters.DescChar

theorem inducedClassFunction_const_mul {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : H → ℂ) (s : ℂ) (g : G) :
    inducedClassFunction₂ H (fun h => s * φ h) g = s * inducedClassFunction₂ H φ g := by
  classical
  simp only [inducedClassFunction₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem BV_of_eq_sum_intCast_mul_indF {G : Type} [Group G] [Finite G] (n : ℕ) (c : Fin n → ℤ)
    (E : Fin n → Subgroup G) (φ : (i : Fin n) → E i → ℂ)
    (hE : ∀ i, Group.IsNilpotent (E i)) (hφ : ∀ i, IsVirtualCharacter₂ (φ i)) (f : G → ℂ)
    (hf : ∀ g, f g = ∑ i, (c i : ℂ) * inducedClassFunction₂ (E i) (φ i) g) : IsSumOfNilpotentInduced G f := by
  classical
  let T := Σ i : Fin n, Fin (c i).natAbs
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let sg : Fin n → ℂ := fun i => if 0 ≤ c i then 1 else -1
  refine ⟨Fintype.card T, fun j => E (e j).1, fun j h => sg (e j).1 * φ (e j).1 h,
    fun j => hE _, fun j => ?_, fun g => ?_⟩
  · by_cases h0 : 0 ≤ c (e j).1
    · simpa [sg, h0] using hφ (e j).1
    · simpa [sg, h0] using virtualCharacter_neg₂ _ (hφ (e j).1)
  · rw [hf g]
    rw [Equiv.sum_comp e (fun t => inducedClassFunction₂ (E t.1) (fun h => sg t.1 * φ t.1 h) g)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inducedClassFunction_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    congr 1
    by_cases h0 : 0 ≤ c i
    · simp only [sg, h0, if_true, mul_one]
      have : ((c i).natAbs : ℤ) = c i := by rw [Int.natCast_natAbs, abs_of_nonneg h0]
      rw [← Int.cast_natCast, this]
    · simp only [sg, h0, if_false]
      have : ((c i).natAbs : ℤ) = - c i := by rw [Int.natCast_natAbs, abs_of_neg (by omega)]
      have h2 : (((c i).natAbs : ℕ) : ℂ) = - (c i : ℂ) := by rw [← Int.cast_natCast, this, Int.cast_neg]
      rw [h2]; ring

end DescMain
end GreenBrauerCharacters
end G
end PadicSections
