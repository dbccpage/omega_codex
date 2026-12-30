import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ExactComponentVanishes

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

theorem cartier_injective_on_newForms {p l a : ℕ} [CharP k p] (c : KummerCyclicCover (k := k) (F := E₁) l E)
    (θ : KaehlerDifferential k F) {f : F} {A B D Z : HDiv k F}
    (hcop : Nat.Coprime p (l ^ a)) (hl : l.Prime) (ha : 1 ≤ a)
    (hf : c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f) (hy0 : c.y ≠ 0)
    (hn : ((l ^ a : ℕ) : F) ≠ 0) (hf0 : f ≠ 0)
    (hdec1 : ∀ h : E₁, ∃ u : ℕ → F,
      h = ∑ m ∈ Finset.range (l ^ (a - 1)), algebraMap F E₁ (u m) * c.f ^ m)
    (hdec : ∀ w : E, ∃ u : ℕ → F,
      w = ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j)
    (hind : ∀ u : ℕ → F,
      ∑ j ∈ Finset.range (l ^ a), algebraMap E₁ E (algebraMap F E₁ (u j)) * c.y ^ j = 0 →
        ∀ j < l ^ a, u j = 0)
    (hline : ∀ η : KaehlerDifferential k F, ∃ g : F, η = g • θ)
    (hline1 : ∀ η : KaehlerDifferential k E₁, ∃ h : E₁, η = h • pull E₁ θ)
    (hP : pull E (pull E₁ θ) ≠ 0)
    (CE : KaehlerDifferential k E →+ KaehlerDifferential k E) (hCE : IsCartier p CE)
    (hKer : ∀ ω, CE ω = 0 ↔ ∃ w : E, ω = dd (k := k) w)
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hDv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    (hDf : IsDivOf k F f (A - B + ((l ^ a : ℕ) : ℤ) • D)) (hAB : IsReducedPair A B)
    (hRegOut : ∀ j < l ^ a, ∀ g : F, g ≠ 0 → c.y ^ j • pull E (pull E₁ (g • θ)) ∈ holo k E →
      ∀ V : HPlace k F, 0 ≤ ((l ^ a : ℕ) : ℤ) * (PadicSections.V.PlaceOrder₂ V g + Z V) +
        (j : ℤ) * (A - B + ((l ^ a : ℕ) : ℤ) • D) V + (((l ^ a : ℕ) : ℤ) - 1))
    (hForm : ∀ g : F, g ≠ 0 → ∀ G : HDiv k F,
      (FormIn G (g • θ) ↔ ∀ V : HPlace k F, -G V ≤ PadicSections.V.PlaceOrder₂ V g + Z V))
    (hAvg : ∀ G : ℕ → F,
      (∑ j ∈ Finset.range (l ^ a), c.y ^ j • pull E (pull E₁ (G j • θ))) ∈ holo k E →
      ∀ j < l ^ a, c.y ^ j • pull E (pull E₁ (G j • θ)) ∈ holo k E)
    (hGood : NoExactFormTriple p l (l ^ a) A B D) : Set.InjOn CE c.newHolo := by
  intro ω1 h1 ω2 h2 hC
  rw [← sub_eq_zero]
  have hm : ω1 - ω2 ∈ c.newHolo := sub_mem h1 h2
  have hC0 : CE (ω1 - ω2) = 0 := by rw [map_sub, hC, sub_self]
  obtain ⟨w, hw⟩ := (hKer _).1 hC0
  obtain ⟨u, G, hG, hd⟩ := exists_components_of_exact_form c θ hf ha hy0 hn hdec hline w
  obtain ⟨hmH, hmN⟩ := Submodule.mem_inf.1 hm
  obtain ⟨G', hG', hrep⟩ := isNewFormSum_of_mem_newForms c θ hl ha hdec1 hline1 hmN
  have heq : ∀ j < l ^ a, G j = G' j :=
    tower_components_unique c θ hP hind G G' (by rw [← hd, ← hw, ← hrep])
  have hcomp := hAvg G (by rw [← hd, ← hw]; exact hmH)
  have hall : ∀ j < l ^ a, G j = 0 := by
    intro j hj
    by_cases hlj : l ∣ j
    · rw [heq j hj]; exact hG' j hj hlj
    · exact regular_exact_component_eq_zero c θ hcop hl ha hf hy0 hn hf0 hdec hind hline hP CE hCE hKer hU hDv hDf
        hAB hRegOut hForm hGood j hj hlj (G j) (u j) (hG j) (hcomp j hj)
  rw [hw, hd]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [hall j (Finset.mem_range.1 hj)]
  simp

end G
end PadicSections

end
