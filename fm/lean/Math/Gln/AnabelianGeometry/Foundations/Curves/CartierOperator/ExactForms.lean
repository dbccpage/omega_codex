import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.NewFormsDecomposition

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

variable {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)

theorem exists_components_of_exact_form {f : F} (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (ha : 1 ≤ a)
    (hy0 : c.y ≠ 0) (hn : ((l ^ a : ℕ) : F) ≠ 0)
    (hdec : ∀ w : E, ∃ u : ℕ → F,
      w = ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j)
    (hline : ∀ η : KaehlerDifferential k F, ∃ g : F, η = g • θ) (w : E) :
    ∃ (u G : ℕ → F), (∀ j, G j • θ = dd (k := k) (u j) +
        (u j * (j : F) / (((l ^ a : ℕ) : F) * f)) • dd (k := k) f) ∧
      dd (k := k) w = ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ)) := by
  obtain ⟨u, rfl⟩ := hdec w
  choose G hG using fun j => hline (dd (k := k) (u j) +
    (u j * (j : F) / (((l ^ a : ℕ) : F) * f)) • dd (k := k) f)
  refine ⟨u, G, fun j => (hG j).symm, ?_⟩
  rw [dd, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← dd, towerComponent_differential c hf ha hy0 hn, hG j]

theorem exact_of_pull_pull_exact {f : F} (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (ha : 1 ≤ a)
    (hy0 : c.y ≠ 0) (hn : ((l ^ a : ℕ) : F) ≠ 0) (hn0 : 0 < l ^ a)
    (hdec : ∀ w : E, ∃ u : ℕ → F,
      w = ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j)
    (hind : ∀ u : ℕ → F,
      ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j = 0 →
        ∀ j < l ^ a, u j = 0)
    (hline : ∀ η : KaehlerDifferential k F, ∃ g : F, η = g • θ)
    (hP : pull E (pull E₁ θ) ≠ 0) (η : KaehlerDifferential k F) (w : E)
    (hw : pull E (pull E₁ η) = dd (k := k) w) : ∃ g : F, η = dd (k := k) g := by
  obtain ⟨u, G, hG, hd⟩ := exists_components_of_exact_form c θ hf ha hy0 hn hdec hline w
  obtain ⟨H, rfl⟩ := hline η
  refine ⟨u 0, ?_⟩
  have e : ∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ)) =
      ∑ j ∈ Finset.range (l ^ a), c.y ^ j •
        pull E (pull E₁ ((if j = 0 then H else 0) • θ)) := by
    rw [← hd, ← hw, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.2 hn0) h
  have h0 := tower_components_unique c θ hP hind G _ e 0 hn0
  simp only [if_true] at h0
  rw [← h0, hG 0]
  simp

end G
end PadicSections

end
