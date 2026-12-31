import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem exists_eq_bivariateAeval_div (z y : Y)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y)) (x : Y) :
    ∃ α β : k[X][X], BivariateAeval z y β ≠ 0 ∧
      x = BivariateAeval z y α / BivariateAeval z y β := by
  obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.mp (hgen x)
  obtain ⟨α, rfl⟩ := (mem_adjoin_pair_iff_exists_bivariateAeval z y r).mp hr
  obtain ⟨β, rfl⟩ := (mem_adjoin_pair_iff_exists_bivariateAeval z y s).mp hs
  by_cases h0 : BivariateAeval z y β = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hx, h0]; simp
  · exact ⟨α, β, h0, hx⟩

theorem isIntegral_bivariateAeval_of_artinSchreier (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (z y : Y)
    (hrel : y ^ p - y = aeval z f) (Q : k[X][X]) :
    IsIntegral (IntermediateField.adjoin k ({z} : Set Y)) (BivariateAeval z y Q) := by
  set F0 := IntermediateField.adjoin k ({z} : Set Y)
  have hzF : z ∈ F0 := IntermediateField.mem_adjoin_simple_self k z
  have hfF : aeval z f ∈ F0 := by
    have := Polynomial.aeval_mem_adjoin_singleton k z (p := f)
    exact (IntermediateField.algebra_adjoin_le_adjoin k ({z} : Set Y)) this
  have hz : IsIntegral F0 z := by
    have : (algebraMap F0 Y ⟨z, hzF⟩) = z := rfl
    rw [← this]; exact isIntegral_algebraMap
  have hy : IsIntegral F0 y := by
    refine ⟨X ^ p - X - C ⟨_, hfF⟩, ?_, ?_⟩
    · rw [sub_sub]; apply monic_X_pow_sub
      rw [degree_X_add_C]; exact_mod_cast (by omega : 1 < p)
    · simp [eval₂_sub, hrel]
  have hmem : BivariateAeval z y Q ∈ Algebra.adjoin k ({z, y} : Set Y) :=
    (mem_adjoin_pair_iff_exists_bivariateAeval z y _).mpr ⟨Q, rfl⟩
  have hle : Algebra.adjoin k ({z, y} : Set Y) ≤ (integralClosure F0 Y).restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    intro t ht
    rcases ht with h | h
    · rw [h]; exact hz
    · rw [Set.mem_singleton_iff.mp h]; exact hy
  exact hle hmem

end

end G
end PadicSections
