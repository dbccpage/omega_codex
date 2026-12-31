import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

section
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]

theorem BOrdRegOutD_le [FiniteDimensional F E] (hU : ∀ V : HPlace k E, ∃ t, IsUnif V t)
    (hD : ∀ f : E, f ≠ 0 → ∃ D : HDiv k E, IsDivOf k E f D) (W : HPlace k E) (V : HPlace k F)
    {e : ℤ} (he : 0 < e)
    (hram : ∀ a : F, a ≠ 0 → PlaceOrder₂ W (algebraMap F E a) = e * PlaceOrder₂ V a)
    {s : E} (hs : IsUnif W s) : e ≤ Module.finrank F E := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Module.finrank F E with hn
  have hs0 : s ≠ 0 := ne_zero_of_isUnif₁₄ hs
  have hnli : ¬ LinearIndependent F (fun i : Fin (n + 1) => s ^ (i : ℕ)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [← hn] at this
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  set τ : Fin (n + 1) → E := fun i => g i • s ^ (i : ℕ) with hτ
  have hτe : ∀ i, τ i = algebraMap F E (g i) * s ^ (i : ℕ) := fun i => Algebra.smul_def _ _
  have hτ0 : ∀ i, g i ≠ 0 → τ i ≠ 0 := fun i hi => by
    rw [hτe]; exact mul_ne_zero ((map_ne_zero _).2 hi) (pow_ne_zero _ hs0)
  have hord : ∀ i, g i ≠ 0 → PlaceOrder₂ W (τ i) = e * PlaceOrder₂ V (g i) + (i : ℕ) := fun i hi => by
    rw [hτe, placeOrder_mul₂ hU hD ((map_ne_zero _).2 hi) (pow_ne_zero _ hs0), hram _ hi,
      placeOrder_pow hU hD hs0, placeOrder_of_isUnif hU hD hs, mul_one]
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hS
  have hSne : S.Nonempty := ⟨j0, by simp [hS, hj0]⟩
  obtain ⟨j, hjS, hjmin⟩ := S.exists_min_image (fun i => PlaceOrder₂ W (τ i)) hSne
  have hgj : g j ≠ 0 := by simpa [hS] using hjS
  have hvt := fun x (hx : x ≠ 0) => valuation_eq_zpow_placeOrder₂ hU hD hx W hs
  have hlt' : ∀ i ∈ Finset.univ.erase j, W.1.valuation (τ i) < W.1.valuation (τ j) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hgi : g i = 0
    · have : τ i = 0 := by rw [hτe, hgi, map_zero, zero_mul]
      rw [this, map_zero]
      exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hτ0 j hgj))
    · have hle := hjmin i (by simp [hS, hgi])
      have hne : PlaceOrder₂ W (τ j) ≠ PlaceOrder₂ W (τ i) := by
        rw [hord i hgi, hord j hgj]
        intro heq
        have hi1 := i.isLt
        have hj1 := j.isLt
        have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        rcases lt_trichotomy (PlaceOrder₂ V (g i)) (PlaceOrder₂ V (g j)) with h | h | h
        · nlinarith
        · rw [h] at heq; omega
        · nlinarith
      rw [hvt _ (hτ0 i hgi), hvt _ (hτ0 j hgj),
        zpow_lt_zpow_iff_right_of_lt_one₀ (isUnif_valuation_pos₃ hs) hs.1]
      exact lt_of_le_of_ne hle hne
  have hsum : ∑ i, τ i = τ j + ∑ i ∈ Finset.univ.erase j, τ i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hv := Valuation.map_add_eq_of_lt_left W.1.valuation
    (Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 (hτ0 j hgj)) hlt')
  rw [← hsum] at hv
  have : ∑ i, τ i = 0 := hg
  rw [this, map_zero] at hv
  exact (Valuation.ne_zero_iff _).2 (hτ0 j hgj) hv.symm

end
end G
end PadicSections
