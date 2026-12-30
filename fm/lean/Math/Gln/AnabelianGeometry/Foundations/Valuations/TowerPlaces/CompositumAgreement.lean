import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.IndependentSumUnitKey

noncomputable section

namespace PadicSections
namespace G

section
variable {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]
  {α : A →+* M} {io : T →+* M} {κ : k →+* T}

theorem exists_eq_mul_valuation_eq_one (hκ : ∀ c, α (algebraMap k A c) = io (κ c)) (V : ValuationSubring T)
    (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - κ c) < 1) {r : M} (hr : r ∈ SumsOfProducts α io)
    (hr0 : r ≠ 0) : ∃ y : T, y ≠ 0 ∧ ∃ u : M, r = io y * u ∧
      ∀ P : ValuationSubring M, (∀ a, α a ∈ P) → P.comap io = V → P.valuation u = 1 := by
  obtain ⟨n, b, y, rfl⟩ := hr
  obtain ⟨m, e, z, he, hsum⟩ := exists_linearIndependent_sum_eq_key α io κ hκ b y
  rw [hsum] at hr0 ⊢
  have hne : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    apply hr0
    simp [h]
  obtain ⟨j1, hj1⟩ := hne
  have hnon : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j1, Finset.mem_univ _⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => V.valuation (z j)) hnon
  have hz0 : z j0 ≠ 0 := by
    intro h
    have h2 := hj0 j1 (Finset.mem_univ _)
    rw [h, map_zero] at h2
    exact hj1 ((Valuation.zero_iff _).1 (le_antisymm h2 zero_le))
  have hv0 : 0 < V.valuation (z j0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0)
  refine ⟨z j0, hz0, ∑ j, α (e j) * io (z j / z j0), ?_, fun P hA hPV => ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : io (z j0) ≠ 0 := (map_ne_zero io).2 hz0
    rw [map_div₀]
    field_simp
  · refine valuation_independent_sum_eq_one_key hκ V hres P hA hPV e he (fun j => z j / z j0) (fun j => ?_) j0
      (div_self hz0)
    rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hv0]
    exact hj0 j (Finset.mem_univ _)

theorem mem_iff_mem_of_comap_eq_compositum (hκ : ∀ c, α (algebraMap k A c) = io (κ c)) (V : ValuationSubring T)
    (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - κ c) < 1) (P P' : ValuationSubring M)
    (hA : ∀ a, α a ∈ P) (hA' : ∀ a, α a ∈ P') (hPV : P.comap io = V) (hPV' : P'.comap io = V)
    {e : M} (he : e ∈ Subfield.closure (Set.range α ∪ Set.range io)) : e ∈ P ↔ e ∈ P' := by
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_div_sumsOfProducts_eq α io he
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases hr0 : r = 0
  · simp [hr0]
  obtain ⟨yr, hyr, ur, rfl, hur⟩ := exists_eq_mul_valuation_eq_one hκ V hres hr hr0
  obtain ⟨ys, hys, us, rfl, hus⟩ := exists_eq_mul_valuation_eq_one hκ V hres hs hs0
  have key : ∀ Q : ValuationSubring M, (∀ a, α a ∈ Q) → Q.comap io = V →
      (io yr * ur / (io ys * us) ∈ Q ↔ yr / ys ∈ V) := fun Q hQ hQV => by
    rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, hur Q hQ hQV, hus Q hQ hQV,
      mul_one, mul_one, ← map_div₀, ← map_div₀, Q.valuation_le_one_iff, map_mem_iff_of_comap_eq io hQV]
  rw [key P hA hPV, key P' hA' hPV']

end

end G
end PadicSections
