import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.FunctionFieldMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ValuationPullbackPrincipal
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.FunctionFieldMap

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) [IsDomain (ArtinSchreierRing l k)]

theorem le_iff (V : HPlace k F) (x y : ArtinSchreierFunctionField l k) :
    (pb hA V).1.valuation x ≤ (pb hA V).1.valuation y ↔ V.1.valuation (Phi hA x) ≤ V.1.valuation (Phi hA y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact ⟨fun h => by rw [h, map_zero], fun h => (Phi hA).injective (by rw [h, map_zero])⟩
  · have hy' : Phi hA y ≠ 0 := by rw [Ne, map_eq_zero]; exact hy
    have e1 : (pb hA V).1.valuation x ≤ (pb hA V).1.valuation y ↔ (pb hA V).1.valuation (x / y) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy)]
    have e2 : V.1.valuation (Phi hA x) ≤ V.1.valuation (Phi hA y) ↔ V.1.valuation (Phi hA x / Phi hA y) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy')]
    rw [e1, e2, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← map_div₀]
    rfl

theorem lt_iff (V : HPlace k F) (x y : ArtinSchreierFunctionField l k) :
    (pb hA V).1.valuation x < (pb hA V).1.valuation y ↔ V.1.valuation (Phi hA x) < V.1.valuation (Phi hA y) := by
  rw [← not_le, ← not_le, le_iff]

theorem unif_iff (V : HPlace k F) (t : ArtinSchreierFunctionField l k) : IsUnif (pb hA V) t ↔ IsUnif V (Phi hA t) := by
  unfold IsUnif
  have h1 : ∀ z : ArtinSchreierFunctionField l k, (pb hA V).1.valuation z < 1 ↔ V.1.valuation (Phi hA z) < 1 := fun z => by
    have := lt_iff hA V z 1; rwa [map_one, map_one, map_one] at this
  constructor
  · rintro ⟨ht, hall⟩
    refine ⟨(h1 t).1 ht, fun a ha => ?_⟩
    obtain ⟨b, rfl⟩ := Phi_surj hA a
    exact (le_iff hA V b t).1 (hall b ((h1 b).2 ha))
  · rintro ⟨ht, hall⟩
    exact ⟨(h1 t).2 ht, fun b hb => (le_iff hA V b t).2 (hall _ ((h1 b).1 hb))⟩

theorem eq_iff (V : HPlace k F) (x t : ArtinSchreierFunctionField l k) (ht : t ≠ 0) (n : ℤ) :
    (pb hA V).1.valuation x = (pb hA V).1.valuation t ^ n ↔ V.1.valuation (Phi hA x) = V.1.valuation (Phi hA t) ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀ (Phi hA), le_antisymm_iff, le_antisymm_iff, le_iff, le_iff]

theorem pullback_place_difference_mem_prin (V V' : HPlace k F) (hVV : V ≠ V') (a : ℤ)
    (h : Finsupp.single V a - Finsupp.single V' a ∈ Prin k F) :
    Finsupp.single (pb hA V) a - Finsupp.single (pb hA V') a ∈ Prin k (ArtinSchreierFunctionField l k) := by
  obtain ⟨g, hg, hD⟩ := h
  obtain ⟨x, rfl⟩ := Phi_surj hA g
  refine ⟨x, fun h0 => hg (by rw [h0, map_zero]), fun P t ht => ?_⟩
  have hP : P = pb hA (pf hA P) := (pullback_pushforward_place_eq hA P).symm
  have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by rw [h0, map_zero])
  rw [hP] at ht ⊢
  have hinj : Function.Injective (pb hA) := fun U U' h => pb_injective₂ hA U U' h
  have hval : ∀ U : HPlace k F, (Finsupp.single (pb hA V) a - Finsupp.single (pb hA V') a) (pb hA U) =
      (Finsupp.single V a - Finsupp.single V' a) U := fun U => by
    simp only [Finsupp.sub_apply, Finsupp.single_apply, hinj.eq_iff]
  rw [hval, eq_iff hA _ x t ht0]
  exact hD _ _ ((unif_iff hA _ t).1 ht)
end PadicSections.G.ArtinSchreierPicard.ValuationPullbackPrincipal
