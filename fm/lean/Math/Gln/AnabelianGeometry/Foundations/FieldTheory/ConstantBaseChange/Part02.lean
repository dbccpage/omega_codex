import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.NonzeroRoots
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.FiniteFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

section K3

variable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
  [Algebra k K2] (p n : ℕ)

abbrev constantExtensionInclusion₂ : K2 →+* constantExtensionInClosure K2 p n :=
  (IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom

def extraPlacesOfRoots (y : K2) (Q : k[X]) : Set (ValuationSubring (constantExtensionInClosure K2 p n)) :=
  {w | w ≠ ⊤ ∧ (w.valuation (constantExtensionInclusion₂ K2 p n y) ≠ 1 ∨
    ∃ a ∈ nonzeroRootsInExtension K2 k p n Q, w.valuation (constantExtensionInclusion₂ K2 p n y - a) ≠ 1)}

theorem mem_extraPlacesOfRoots_of_valuation_lt_one [Finite k] (hp : p.Prime) (hn : 1 ≤ n) (Q : k[X]) (hQ : Q ≠ 0)
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (y : K2) (w : ValuationSubring (constantExtensionInClosure K2 p n)) (hw : w ≠ ⊤)
    (hu : (w.comap (constantExtensionInclusion₂ K2 p n)).valuation (aeval y Q) < 1) :
    w ∈ extraPlacesOfRoots K2 k p n y Q := by
  refine ⟨hw, ?_⟩
  by_cases h : w.valuation (constantExtensionInclusion₂ K2 p n y) = 1
  · right
    have hyw : constantExtensionInclusion₂ K2 p n y ∈ w := (w.valuation_le_one_iff _).1 h.le
    rw [valuation_comap_lt_one_iff₁₈] at hu
    have hu' : w.valuation ((Q.map (constantsToConstantExtension K2 k p n)).eval (constantExtensionInclusion₂ K2 p n y)) < 1 := by
      rw [eval_incl]; exact hu
    obtain ⟨b, hb, -, hyb⟩ := exists_root_near_of_valuation_lt_one K2 k p n hp hn Q hQ hpow w _ hyw hu'
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [sub_zero, h] at hyb
      exact lt_irrefl _ hyb
    exact ⟨b, ⟨hb0, hb⟩, ne_of_lt hyb⟩
  · exact Or.inl h

theorem comap_ne_top_and_valuation_ne_one [Finite k] (hp : p.Prime) (hn : 1 ≤ n) (Q : k[X])
    (hpow : ∀ a : Cl K', Q.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (y : K2) (hy : y ≠ 0) (hQy : aeval y Q ≠ 0) (w : ValuationSubring (constantExtensionInClosure K2 p n))
    (hw : w ∈ extraPlacesOfRoots K2 k p n y Q) :
    w.comap (constantExtensionInclusion₂ K2 p n) ≠ ⊤ ∧ ((w.comap (constantExtensionInclusion₂ K2 p n)).valuation y ≠ 1 ∨
      (w.comap (constantExtensionInclusion₂ K2 p n)).valuation (aeval y Q) ≠ 1) := by
  have key : (w.comap (constantExtensionInclusion₂ K2 p n)).valuation y ≠ 1 ∨
      (w.comap (constantExtensionInclusion₂ K2 p n)).valuation (aeval y Q) ≠ 1 := by
    rcases hw.2 with h | ⟨a, ha, hv⟩
    · left; rwa [Ne, valuation_comap_eq_one_iff₄]
    · by_cases h : w.valuation (constantExtensionInclusion₂ K2 p n y) = 1
      · right
        have hyw : constantExtensionInclusion₂ K2 p n y ∈ w := (w.valuation_le_one_iff _).1 h.le
        have hap : (a : Cl K') ^ (p ^ n) = a := hpow _ ha.2
        have haw : a ∈ w := mem_of_pow_eq_self_of_two_le w a (p ^ n) (two_le_prime_pow₂ hp hn)
          (Subtype.val_injective (by simpa using hap))
        have hle : w.valuation (constantExtensionInclusion₂ K2 p n y - a) ≤ 1 :=
          (w.valuation_le_one_iff _).2 (w.sub_mem hyw haw)
        have hlt := valuation_eval_lt_one_of_near_root K2 k p n hp hn Q w _ a hyw ha.2 hap (lt_of_le_of_ne hle hv)
        rw [eval_incl] at hlt
        rw [Ne, valuation_comap_eq_one_iff₄]
        exact ne_of_lt hlt
      · left; rwa [Ne, valuation_comap_eq_one_iff₄]
  refine ⟨?_, key⟩
  intro htop
  rw [htop] at key
  rcases key with h | h
  · exact h (valuation_top_eq_one₂ _ y hy)
  · exact h (valuation_top_eq_one₂ _ _ hQy)

end K3

end KummerReductionSourceData
end G
end PadicSections
