import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.DoubleCosetCard

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem indFun_pow_eq_sum_mackey {Q E : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field E] [CharZero E]
    (C : Subgroup Q) [DecidablePred (· ∈ C)] (η : C →* Eˣ) (F : Q) {I : Type} (s : Finset I)
    (h : I → Q) (f : I → ℕ) (hf1 : ∀ i ∈ s, 1 ≤ f i) (hfC : ∀ i ∈ s, h i * F ^ f i * (h i)⁻¹ ∈ C)
    (hmin : ∀ i ∈ s, ∀ f', 1 ≤ f' → f' < f i → h i * F ^ f' * (h i)⁻¹ ∉ C)
    (hcov : ∀ q : Q, ∃ i ∈ s, ∃ c ∈ C, ∃ a : ℕ, q = c * h i * F ^ a)
    (hdis : ∀ i ∈ s, ∀ i' ∈ s, ∀ c ∈ C, ∀ c' ∈ C, ∀ a a' : ℕ,
      c * h i * F ^ a = c' * h i' * F ^ a' → i = i') (k : ℕ) :
    indFun C η (F ^ k) =
      ∑ i ∈ s with f i ∣ k, (f i : E) * extendCharByOne C η (h i * F ^ f i * (h i)⁻¹) ^ (k / f i) := by
  classical
  let idx : Q → I := fun q => Classical.choose (hcov q)
  have hidx : ∀ q, idx q ∈ s ∧ ∃ c ∈ C, ∃ a : ℕ, q = c * h (idx q) * F ^ a :=
    fun q => Classical.choose_spec (hcov q)
  have exists_place_above₆ : ∀ i ∈ s, ∀ x, idx x = i ↔ ∃ c ∈ C, ∃ a : ℕ, x = c * h i * F ^ a := by
    intro i hi x
    constructor
    · rintro rfl
      exact (hidx x).2
    · rintro ⟨c, hc, a, hx⟩
      obtain ⟨c', hc', a', hx'⟩ := (hidx x).2
      exact hdis _ (hidx x).1 i hi c' hc' c hc a' a (hx'.symm.trans hx)
  have hC0 : (Fintype.card C : E) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold indFun
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := idx)
    (fun x _ => (hidx x).1), Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hT : ∀ x ∈ Finset.univ.filter (fun x => idx x = i),
      (if hx : x * F ^ k * x⁻¹ ∈ C then ((η ⟨x * F ^ k * x⁻¹, hx⟩ : Eˣ) : E) else 0) =
        if f i ∣ k then extendCharByOne C η (h i * F ^ f i * (h i)⁻¹) ^ (k / f i) else 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨c, hc, a, rfl⟩ := (exists_place_above₆ i hi x).1 hx.2
    exact indFun_summand_doubleCoset_eq_ite C η (h i) F (f i) (hf1 i hi) (hfC i hi) (hmin i hi) c hc a k
  rw [Finset.sum_congr rfl hT, Finset.sum_const,
    card_doubleCoset_powers_eq_card_mul C (h i) F (f i) (hf1 i hi) (hfC i hi) (hmin i hi) _ (exists_place_above₆ i hi), nsmul_eq_mul,
    Nat.cast_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  split_ifs <;> simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
