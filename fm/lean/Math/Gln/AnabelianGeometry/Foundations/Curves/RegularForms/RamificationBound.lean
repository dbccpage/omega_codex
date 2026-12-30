import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.PlacesInExtensions

namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E]

theorem ramificationFactor_le_finrank (hU' : ∀ V : HPlace k E, ∃ t, IsUnif V t)
    (hD' : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D)
    (W : HPlace k E) (e : ℕ)
    (he : ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F E a) = e * PlaceOrder₂ (PlaceRestriction₄ W) a) :
    e ≤ Module.finrank F E := by
  classical
  obtain ⟨s, hs⟩ := hU' W
  have hs0 : s ≠ 0 := ne_zero_of_isUnif₁₄ hs
  have hv0 : 0 < W.1.valuation s := isUnif_valuation_pos₃ hs
  set b : Fin e → E := fun i => s ^ (i : ℕ) with hb
  suffices hli : LinearIndependent F b by
    simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨i0, hi0⟩ := hne
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hS
  have hSne : S.Nonempty := ⟨i0, by simp [hS, hi0]⟩
  let o : Fin e → ℤ := fun i => (i : ℤ) + e * PlaceOrder₂ (PlaceRestriction₄ W) (g i)
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image o hSne
  have hgj : g j ≠ 0 := by simpa [hS] using hjS
  have hval : ∀ i, g i ≠ 0 → W.1.valuation (g i • b i) = W.1.valuation s ^ o i := by
    intro i hi
    have hι : algebraMap F E (g i) ≠ 0 := (map_ne_zero _).2 hi
    rw [Algebra.smul_def, map_mul, valuation_eq_zpow_placeOrder₂ hU' hD' hι W hs, he _ hi, hb]
    simp only [map_pow]
    rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hv0)]
    congr 1
    simp only [o]; ring
  have hdist : ∀ i, g i ≠ 0 → i ≠ j → o j < o i := by
    intro i hi hij
    have h1 : o j ≤ o i := hjmin i (by simp [hS, hi])
    refine lt_of_le_of_ne h1 (fun heq => hij ?_)
    have m1 : o i % e = (i : ℤ) := by
      simp only [o]
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)
    have m2 : o j % e = (j : ℤ) := by
      simp only [o]
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    apply Fin.ext
    have : (i : ℤ) = j := by rw [← m1, ← m2, heq]
    exact_mod_cast this
  have hsum := Valuation.map_sum_eq_of_lt W.1.valuation (s := Finset.univ)
    (f := fun i => g i • b i) (j := j) (Finset.mem_univ j) (by
      intro i hi
      have hij : i ≠ j := by simpa using hi
      rw [hval j hgj]
      by_cases hgi : g i = 0
      · simp [hgi, zpow_pos hv0]
      · rw [hval i hgi]
        exact (zpow_lt_zpow_iff_right_of_lt_one₀ hv0 hs.1).2 (hdist i hgi hij))
  rw [hg, map_zero, hval j hgj] at hsum
  exact (zpow_ne_zero _ (ne_of_gt hv0)) hsum.symm

end G
end PadicSections
