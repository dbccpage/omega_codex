import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension

namespace PadicSections
namespace G

variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem valuation_pow_sub_pow_le (W : ValuationSubring M) {x y : M} (hx : x ∈ W) (hy : y ∈ W) (i : ℕ) :
    W.valuation (x ^ i - y ^ i) ≤ W.valuation (x - y) := by
  have hg := geom_sum₂_mul x y i
  have hS : W.valuation (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) ≤ 1 :=
    (W.valuation_le_one_iff _).2
      (sum_mem fun j _ => W.mul_mem _ _ (W.pow_mem hx _) (W.pow_mem hy _))
  rw [← hg, map_mul]
  calc W.valuation (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) * W.valuation (x - y)
      ≤ 1 * W.valuation (x - y) := by gcongr
    _ = _ := one_mul _

theorem exists_valuation_eq_zpow_of_approx [Algebra.IsAlgebraic F M] {V : ValuationSubring F} {W : ValuationSubring M}
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) {t : F} (ht0 : t ≠ 0)
    (ht1 : V.valuation t < 1)
    (hval : ∀ c : F, c ≠ 0 → ∃ n : ℤ, V.valuation c = V.valuation t ^ n) (w : M) (hwW : w ∈ W)
    (hgen : Algebra.adjoin F ({w} : Set M) = ⊤)
    (happ : ∀ N : ℕ, ∃ z : F, algebraMap F M z ∈ W ∧
      W.valuation (w - algebraMap F M z) ≤ W.valuation (algebraMap F M t) ^ N)
    (a : M) (ha : a ≠ 0) : ∃ n : ℤ, W.valuation a = W.valuation (algebraMap F M t) ^ n := by
  classical
  have hA := PadicSections.K.ArchimedeanValueGroup.arch V W hW t hval
  have ha' : a ∈ Algebra.adjoin F ({w} : Set M) := by rw [hgen]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨P, hP⟩ := ha'
  set s := Finset.range (P.natDegree + 1)
  have hsum : a = ∑ i ∈ s, algebraMap F M (P.coeff i) * w ^ i := by
    rw [← hP]
    change Polynomial.aeval w P = _
    rw [Polynomial.aeval_eq_sum_range]
    simp [s, Algebra.smul_def]
  set B := s.sup fun i => W.valuation (algebraMap F M (P.coeff i))
  set B' := max B 1
  have hB'0 : B' ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hva : W.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have htW : W.valuation (algebraMap F M t) < 1 := (valuation_lt_one_iff_algebraMap hW t).1 ht1
  obtain ⟨n, hn⟩ := hA _ _ htW (mul_ne_zero hva (inv_ne_zero hB'0))
  obtain ⟨z, hzW, hz⟩ := happ n
  set e := ∑ i ∈ s, P.coeff i * z ^ i
  have hdiff : a - algebraMap F M e =
      ∑ i ∈ s, algebraMap F M (P.coeff i) * (w ^ i - (algebraMap F M z) ^ i) := by
    rw [hsum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; ring
  have hlt : B' * W.valuation (algebraMap F M t) ^ n < W.valuation a := by
    have hpos : (0 : W.ValueGroup) < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 := mul_lt_mul_of_pos_left hn hpos
    rwa [mul_comm (W.valuation a), ← mul_assoc, mul_inv_cancel₀ hB'0, one_mul] at h1
  have hbound : W.valuation (a - algebraMap F M e) ≤ B' * W.valuation (algebraMap F M t) ^ n := by
    rw [hdiff]
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul]
    exact mul_le_mul'
      (le_trans (Finset.le_sup (f := fun i => W.valuation (algebraMap F M (P.coeff i))) hi)
        (le_max_left _ _))
      (le_trans (valuation_pow_sub_pow_le W hwW hzW i) hz)
  have hE : W.valuation (algebraMap F M e) = W.valuation a := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt hbound hlt
  have he0 : e ≠ 0 := by
    rintro he
    rw [he, map_zero, map_zero] at hE
    exact hva hE.symm
  obtain ⟨m, hm⟩ := hval e he0
  exact ⟨m, hE ▸ valuation_algebraMap_eq_zpow hW ht0 hm⟩

end G
end PadicSections
