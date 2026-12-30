import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.GaussInversion
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ChoiceOfParameter

noncomputable section

namespace PadicSections
namespace G

open B

theorem mem_valuationSubring_of_monic_eq_zero {F : Type} [Field F] (V : ValuationSubring F) (b : F) (m : ℕ)
    (s : Fin m → F) (hs : ∀ j, s j ∈ V) (h : b ^ m + ∑ j, s j * b ^ (j : ℕ) = 0) : b ∈ V := by
  by_contra hb
  have hb0 : b ≠ 0 := by rintro rfl; exact hb V.zero_mem
  have hi : V.valuation b⁻¹ < 1 := by
    have h1 : b⁻¹ ∈ V := (V.mem_or_inv_mem b).resolve_left hb
    rw [valuation_lt_one_iff_mem_and_not_inv_mem]
    refine ⟨h1, fun h2 => hb ?_⟩
    simpa using h2.2
  have key : (1 : F) + ∑ j, s j * b⁻¹ ^ (m - (j : ℕ)) = 0 := by
    have e : b⁻¹ ^ m * (b ^ m + ∑ j, s j * b ^ (j : ℕ)) = 0 := by rw [h, mul_zero]
    rw [mul_add, Finset.mul_sum] at e
    convert e using 2
    · rw [← mul_pow, inv_mul_cancel₀ hb0, one_pow]
    · apply Finset.sum_congr rfl
      intro j _
      have hj : (j : ℕ) ≤ m := j.2.le
      rw [show b⁻¹ ^ m = b⁻¹ ^ (m - (j : ℕ)) * b⁻¹ ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
      rw [inv_pow b (j : ℕ)]
      field_simp
  have hlt : V.valuation (∑ j, s j * b⁻¹ ^ (m - (j : ℕ))) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro j _
    rw [map_mul, map_pow]
    have hsj : V.valuation (s j) ≤ 1 := (V.valuation_le_one_iff _).2 (hs j)
    have hp : V.valuation b⁻¹ ^ (m - (j : ℕ)) < 1 :=
      pow_lt_one' hi (by have := j.2; omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hsj) hp
  have : (∑ j, s j * b⁻¹ ^ (m - (j : ℕ))) = -1 := by linear_combination key
  rw [this, Valuation.map_neg, map_one] at hlt
  exact lt_irrefl _ hlt

theorem mem_of_mem_valuationRingAdjoinSubring {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F]
    (O : ValuationSubring k₁) (t : F) (V : ValuationSubring F) (hO : V.comap (algebraMap k₁ F) = O)
    (ht : t ∈ V) : ∀ x ∈ valuationRingAdjoinSubring O t, x ∈ V := by
  intro x hx
  have : valuationRingAdjoinSubring O t ≤ V.toSubring := by
    unfold valuationRingAdjoinSubring
    rw [Subring.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · have : (c : k₁) ∈ V.comap (algebraMap k₁ F) := by rw [hO]; exact c.2
      exact this
    · rw [Set.mem_singleton_iff.1 hy]; exact ht
  exact this hx

theorem mem_point_of_finite {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ}
    (O : ValuationSubring k₁) (z : F) (hS : GrdSet (k₁ := k₁) p z) (u : ValuationSubring F)
    (hO : u.comap (algebraMap k₁ F) = O) (hz : z ∈ u) : ∀ b ∈ gaussIntegralClosure O z, b ∈ u := by
  intro b hb
  obtain ⟨m, s, hs, h⟩ := GrdNineBIntD_int GrdGaussEx_holds k₁ F p O z hS b hb
  exact mem_valuationSubring_of_monic_eq_zero u b m s (fun j => mem_of_mem_valuationRingAdjoinSubring O z u hO hz _ (hs j)) h

theorem mem_point_of_infinite {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ}
    (O : ValuationSubring k₁) (z : F) (hS : GrdSet (k₁ := k₁) p z) (u : ValuationSubring F)
    (hO : u.comap (algebraMap k₁ F) = O) (hz : z ∉ u) : ∀ b ∈ gaussIntegralClosureInv O z, b ∈ u := by
  intro b hb
  obtain ⟨m, s, hs, h⟩ := GrdNineBIntD_int' GrdGaussEx_holds k₁ F p O z hS b hb
  have hz' : z⁻¹ ∈ u := (u.mem_or_inv_mem z).resolve_left hz
  exact mem_valuationSubring_of_monic_eq_zero u b m s (fun j => mem_of_mem_valuationRingAdjoinSubring O z⁻¹ u hO hz' _ (hs j)) h

end G
end PadicSections
