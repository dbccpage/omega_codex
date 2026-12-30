import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.CharacterEvaluation

noncomputable section

namespace PadicSections
namespace G
namespace TwistValuationUniqueness

open HE

variable {K : Type} [Field K] {p : ℕ}

theorem val_uniq [Fact p.Prime] [CharP (Cl K) p] {v : Cl K → ℚ}
    (hm : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    (hu : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b))
    (hc : ∀ a ∈ kSet (K := K) p, a ≠ 0 → v a = 0) {y : Cl K} (hy : y ∉ kSet (K := K) p)
    (hy0 : 0 ≤ v y) {e₁ e₂ : Cl K} (he₁ : e₁ ∈ kSet (K := K) p) (he₂ : e₂ ∈ kSet (K := K) p)
    (hne : e₁ ≠ e₂) (h₁ : v (y - e₁) ≠ 0) (h₂ : v (y - e₂) ≠ 0) : False := by
  have k1 : (-1 : Cl K) ∈ kSet (K := K) p := by
    have := (constants_closed_add_mul p (⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩ : (0 : Cl K) ∈ kSet (K := K) p)
      (⟨1, le_rfl, by simp⟩ : (1 : Cl K) ∈ kSet (K := K) p)).2.2
    simpa using this
  have hneg : ∀ a : Cl K, a ≠ 0 → v (-a) = v a := by
    intro a ha
    have := hm (-1) a (by simp) ha
    rw [neg_one_mul] at this
    rw [this, hc (-1) k1 (by simp), zero_add]
  have hy0' : y ≠ 0 := fun h => hy (h ▸ ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩)
  have hpos : ∀ e ∈ kSet (K := K) p, v (y - e) ≠ 0 → 0 < v (y - e) := by
    intro e he h
    have hye : y - e ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact he)
    rcases eq_or_ne e 0 with rfl | he0
    · rw [sub_zero] at h ⊢; exact lt_of_le_of_ne hy0 (Ne.symm h)
    have := hu y (-e) hy0' (neg_ne_zero.2 he0) (by rwa [← sub_eq_add_neg])
    rw [hneg e he0, hc e he he0, ← sub_eq_add_neg] at this
    exact lt_of_le_of_ne (le_trans (le_min hy0 le_rfl) this) (Ne.symm h)
  have p1 := hpos e₁ he₁ h₁
  have p2 := hpos e₂ he₂ h₂
  have hd : e₂ - e₁ ∈ kSet (K := K) p := (constants_closed_add_mul p he₂ he₁).2.2
  have hd0 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hy1 : y - e₁ ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact he₁)
  have hy2 : y - e₂ ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact he₂)
  have := hu (y - e₁) (-(y - e₂)) hy1 (neg_ne_zero.2 hy2) (by
    rw [show y - e₁ + -(y - e₂) = e₂ - e₁ by ring]; exact hd0)
  rw [hneg _ hy2, show y - e₁ + -(y - e₂) = e₂ - e₁ by ring, hc _ hd hd0] at this
  have := lt_min p1 p2
  linarith

end TwistValuationUniqueness
end G
end PadicSections
