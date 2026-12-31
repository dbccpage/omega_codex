import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.DifferentialOfPower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem towerComponent_differential {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) {f : F}
    (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (ha : 1 ≤ a) (hy0 : c.y ≠ 0)
    (hn : ((l ^ a : ℕ) : F) ≠ 0) (u : F) (j : ℕ) :
    dd (k := k) (algebraMap E₁ E (algebraMap F E₁ u) * c.y ^ j) =
      c.y ^ j • pull E (pull E₁ (dd (k := k) u +
        (u * (j : F) / (((l ^ a : ℕ) : F) * f)) • dd (k := k) f)) := by
  have hnE : ((l ^ a : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap E₁ E), ← map_natCast (algebraMap F E₁)]
    exact (map_ne_zero _).2 ((map_ne_zero _).2 hn)
  rw [differential_mul_root_pow (kummerTower_root_pow c hf ha) hy0 hnE, map_add, map_add, pull_pull_smul, pull_pull_dd,
    pull_pull_dd]
  congr 3
  simp only [map_div₀, map_mul, map_natCast]

theorem differential_mul_root_pow_eq_pull {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)
    (G : ℕ → F) :
    ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ)) =
      (∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (G j)) * c.y ^ j) •
        pull E (pull E₁ θ) := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pull_pull_smul, smul_smul, mul_comm]

theorem tower_components_unique {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)
    (hP : pull E (pull E₁ θ) ≠ 0)
    (hind : ∀ u : ℕ → F,
      ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j = 0 →
        ∀ j < l ^ a, u j = 0)
    (G H : ℕ → F)
    (h : ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ)) =
      ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (H j • θ))) :
    ∀ j < l ^ a, G j = H j := by
  have h2 : ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ ((G j - H j) • θ)) = 0 := by
    simp only [sub_smul, map_sub, smul_sub, Finset.sum_sub_distrib, h, sub_self]
  rw [differential_mul_root_pow_eq_pull] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_right hP
  intro j hj
  exact sub_eq_zero.1 (hind (fun j => G j - H j) h3 j hj)

end G
end PadicSections

end
