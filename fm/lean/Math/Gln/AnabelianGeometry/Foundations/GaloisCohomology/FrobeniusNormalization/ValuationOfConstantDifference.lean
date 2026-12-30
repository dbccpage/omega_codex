import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.CharacterRelations

noncomputable section

namespace PadicSections
namespace G
namespace ValuationAtOtherZero

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem val_other [Fact p.Prime] [CharP (Cl K) p] {v : Cl K → ℚ}
    (hm : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b)
    (hu : ∀ a b : Cl K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b))
    (hc : ∀ a ∈ kSet (K := K) p, a ≠ 0 → v a = 0) {y : Cl K} (hy : y ∉ kSet (K := K) p)
    {e₁ e₂ : Cl K} (he₁ : e₁ ∈ kSet (K := K) p) (he₂ : e₂ ∈ kSet (K := K) p)
    (hne : e₁ ≠ e₂) (hpos : 0 < v (y - e₁)) : v (y - e₂) = 0 := by
  have k1 : (-1 : Cl K) ∈ kSet (K := K) p := by
    have := (constants_closed_add_mul p (⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩ :
      (0 : Cl K) ∈ kSet (K := K) p) (⟨1, le_rfl, by simp⟩ : (1 : Cl K) ∈ kSet (K := K) p)).2.2
    simpa using this
  have hneg : ∀ a : Cl K, a ≠ 0 → v (-a) = v a := by
    intro a ha
    have := hm (-1) a (by simp) ha
    rw [neg_one_mul] at this
    rw [this, hc (-1) k1 (by simp), zero_add]
  have hy1 : y - e₁ ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact he₁)
  have hy2 : y - e₂ ≠ 0 := fun h' => hy (by rw [sub_eq_zero.1 h']; exact he₂)
  have hd : e₁ - e₂ ∈ kSet (K := K) p := (constants_closed_add_mul p he₁ he₂).2.2
  have hd0 : e₁ - e₂ ≠ 0 := sub_ne_zero.2 hne
  have hd' : e₂ - e₁ ∈ kSet (K := K) p := (constants_closed_add_mul p he₂ he₁).2.2
  have hd0' : e₂ - e₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have ge : 0 ≤ v (y - e₂) := by
    have := hu (y - e₁) (e₁ - e₂) hy1 hd0 (by rw [show y - e₁ + (e₁ - e₂) = y - e₂ by ring]; exact hy2)
    rw [show y - e₁ + (e₁ - e₂) = y - e₂ by ring, hc _ hd hd0] at this
    exact le_trans (le_min hpos.le le_rfl) this
  by_contra hne2
  have hp2 : 0 < v (y - e₂) := lt_of_le_of_ne ge (Ne.symm hne2)
  have := hu (y - e₁) (-(y - e₂)) hy1 (neg_ne_zero.2 hy2) (by
    rw [show y - e₁ + -(y - e₂) = e₂ - e₁ by ring]; exact hd0')
  rw [hneg _ hy2, show y - e₁ + -(y - e₂) = e₂ - e₁ by ring, hc _ hd' hd0'] at this
  have := lt_min hpos hp2
  linarith

end ValuationAtOtherZero
end G
end PadicSections
