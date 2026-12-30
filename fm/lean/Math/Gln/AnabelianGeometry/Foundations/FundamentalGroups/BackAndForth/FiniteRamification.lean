import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.FiniteRamificationStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

private def minpolyNonintegralPlaces (k L : Type) [Field k] [Field L] [Algebra k L] {E : Type} [Field E]
    [Algebra L E] (y : E) : Set (HPlace k L) :=
  {P | ∃ i ∈ Finset.range ((minpoly L y).natDegree + 1), (minpoly L y).coeff i ∉ P.1}

private theorem minpolyNonintegralPlaces_finite {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (hL : IsFunField k L) {E : Type} [Field E] [Algebra L E] (y : E) :
    (minpolyNonintegralPlaces k L y).Finite := by
  have : minpolyNonintegralPlaces k L y = ⋃ i ∈ Finset.range ((minpoly L y).natDegree + 1),
      {P : HPlace k L | (minpoly L y).coeff i ∉ P.1} := by
    ext P; simp [minpolyNonintegralPlaces]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => OOpMvB_fin_pole hL _

private theorem mem_of_not_mem_minpolyNonintegralPlaces {k L : Type} [Field k] [Field L] [Algebra k L] {E : Type} [Field E]
    [Algebra L E] [FiniteDimensional L E] (W : ValuationSubring E)
    (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) (y : E)
    (hy : ∀ P : HPlace k L, W.comap (algebraMap L E) = P.1 → P ∉ minpolyNonintegralPlaces k L y) : y ∈ W := by
  have hc : ∀ i, (minpoly L y).coeff i ∈ W.comap (algebraMap L E) := by
    intro i
    by_cases htop : W.comap (algebraMap L E) = ⊤
    · rw [htop]; exact ValuationSubring.mem_top _
    · by_cases hi : i ≤ (minpoly L y).natDegree
      · have h := hy ⟨W.comap (algebraMap L E), fun c => hk c, htop⟩ rfl
        by_contra hn
        exact h ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hn⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
        exact ValuationSubring.zero_mem _
  have hint : IsIntegral L y := IsIntegral.of_finite L y
  refine mem_valuationSubring_of_monic_root₂ W ((minpoly L y).map (algebraMap L E))
    ((minpoly.monic hint).map _) (fun i => ?_) y ?_
  · rw [Polynomial.coeff_map]; exact hc i
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval L y

theorem finiteRamification_holds : GaloisLayerFiniteRamification := by
  intro k L A _ _ _ _ _ hk hL E hfin hgal
  classical
  have hx : ∀ σ : E ≃ₐ[L] E, ∃ x : E, σ ≠ 1 → σ x ≠ x := by
    intro σ
    by_cases h1 : σ = 1
    · exact ⟨0, fun h => absurd h1 h⟩
    · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra hne
        push Not at hne
        exact h1 (AlgEquiv.ext hne)
      exact ⟨x, fun _ => hx⟩
  choose x hx using hx
  let e : (E ≃ₐ[L] E) → E := fun σ => (σ (x σ) - x σ)⁻¹
  refine ⟨⋃ σ : E ≃ₐ[L] E, (minpolyNonintegralPlaces k L (x σ) ∪ minpolyNonintegralPlaces k L (e σ)), ?_, ?_⟩
  · exact Set.finite_iUnion fun σ =>
      (minpolyNonintegralPlaces_finite hL (x σ)).union (minpolyNonintegralPlaces_finite hL (e σ))
  · intro W _ hkW hnot
    have hgood : ∀ σ : E ≃ₐ[L] E, x σ ∈ W ∧ e σ ∈ W := by
      intro σ
      constructor
      · refine mem_of_not_mem_minpolyNonintegralPlaces W hkW (x σ) fun P hP hb => hnot ⟨P, ?_, hP⟩
        exact Set.mem_iUnion.2 ⟨σ, Or.inl hb⟩
      · refine mem_of_not_mem_minpolyNonintegralPlaces W hkW (e σ) fun P hP hb => hnot ⟨P, ?_, hP⟩
        exact Set.mem_iUnion.2 ⟨σ, Or.inr hb⟩
    ext σ
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hkeep, hsmall⟩
      by_contra h1
      have hd : σ (x σ) - x σ ≠ 0 := sub_ne_zero.2 (hx σ h1)
      have hlt := hsmall (x σ) (hgood σ).1
      have hle : W.valuation (e σ) ≤ 1 := (W.valuation_le_one_iff _).2 (hgood σ).2
      have h1' : W.valuation ((σ (x σ) - x σ) * e σ) = 1 := by
        simp only [e]; rw [mul_inv_cancel₀ hd, map_one]
      rw [map_mul] at h1'
      have : W.valuation (σ (x σ) - x σ) * W.valuation (e σ) ≤ W.valuation (σ (x σ) - x σ) :=
        mul_le_of_le_one_right' hle
      rw [h1'] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · rintro rfl
      refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
      simp

end G
end PadicSections

end
