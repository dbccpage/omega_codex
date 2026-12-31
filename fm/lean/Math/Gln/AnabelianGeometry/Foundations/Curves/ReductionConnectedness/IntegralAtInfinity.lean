import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralityStatements
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.PlacesAndIntegrality

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineCShift_bound {L : Type} [Field L] (V : ValuationSubring L) (x : L) (m : ℕ)
    (a : Fin m → L) (heq : x ^ m + ∑ j, a j * x ^ (j : ℕ) = 0) (B : V.ValueGroup) (hB : 1 ≤ B)
    (ha : ∀ j, V.valuation (a j) ≤ B) : V.valuation x ≤ B := by
  by_contra hlt
  push Not at hlt
  have hx1 : 1 < V.valuation x := lt_of_le_of_lt hB hlt
  have hx0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
  have hterm : ∀ j : Fin m, V.valuation (a j * x ^ (j : ℕ)) < V.valuation x ^ m := by
    intro j
    rw [map_mul, map_pow]
    calc V.valuation (a j) * V.valuation x ^ (j : ℕ) ≤ B * V.valuation x ^ (j : ℕ) :=
          mul_le_mul' (ha j) le_rfl
      _ < V.valuation x * V.valuation x ^ (j : ℕ) :=
          mul_lt_mul_of_pos_right hlt (pow_pos (lt_trans zero_lt_one hx1) _)
      _ = V.valuation x ^ ((j : ℕ) + 1) := by rw [pow_succ, mul_comm]
      _ ≤ V.valuation x ^ m := pow_le_pow_right₀ hx1.le j.2
  have hs : V.valuation (∑ j, a j * x ^ (j : ℕ)) < V.valuation x ^ m :=
    Valuation.map_sum_lt _ (pow_ne_zero _ hx0) (fun j _ => hterm j)
  have e : x ^ m = -∑ j, a j * x ^ (j : ℕ) := eq_neg_of_add_eq_zero_left heq
  have h2 : V.valuation (x ^ m) = V.valuation (∑ j, a j * x ^ (j : ℕ)) := by
    rw [e, Valuation.map_neg]
  rw [map_pow] at h2
  rw [h2] at hs
  exact lt_irrefl _ hs

theorem GrdNineCShift_holds : IntegralMulInvPowIntegral := by
  intro k₁ L _ _ _ z hz b hb
  obtain ⟨p, hpm, hp⟩ := hb
  have key : ∀ w ∈ Algebra.adjoin k₁ ({z} : Set L), ∃ q : k₁[X], aeval z q = w := by
    intro w hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨q, hq⟩ := hw
    exact ⟨q, hq⟩
  have hq : ∀ n, ∃ q : k₁[X], aeval z q = ((p.coeff n : Algebra.adjoin k₁ ({z} : Set L)) : L) :=
    fun n => key _ (p.coeff n).2
  choose q hq using hq
  set m := p.natDegree with hm
  let D := (Finset.range m).sup (fun n => (q n).natDegree)
  refine ⟨D, grdNineDInt_holds k₁ L z⁻¹ _ (fun V hk hzi => ?_)⟩
  have hz0' : V.valuation z ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hzv : 1 ≤ V.valuation z := by
    have h := (V.valuation_le_one_iff _).2 hzi
    rw [map_inv₀] at h
    have h2 := mul_le_mul' (le_refl (V.valuation z)) h
    rwa [mul_inv_cancel₀ hz0', mul_one] at h2
  have hcb : ∀ n, n < m → V.valuation (aeval z (q n)) ≤ V.valuation z ^ D := by
    intro n hn
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro k hkr
    rw [Algebra.smul_def, map_mul, map_pow]
    have hk' : k ≤ D := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hkr))
      (Finset.le_sup (f := fun n => (q n).natDegree) (Finset.mem_range.2 hn))
    calc V.valuation (algebraMap k₁ L ((q n).coeff k)) * V.valuation z ^ k ≤ 1 * V.valuation z ^ k :=
          mul_le_mul' ((V.valuation_le_one_iff _).2 (hk _)) le_rfl
      _ ≤ V.valuation z ^ D := by rw [one_mul]; exact pow_le_pow_right₀ hzv hk'
  have hco : ∀ i, algebraMap (Algebra.adjoin k₁ ({z} : Set L)) L (p.coeff i) = aeval z (q i) :=
    fun i => by rw [hq]; rfl
  have hrel : b ^ m + ∑ j : Fin m, aeval z (q j) * b ^ (j : ℕ) = 0 := by
    have h := hp
    rw [hpm.as_sum, eval₂_add, eval₂_X_pow, eval₂_finset_sum] at h
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, hco] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => aeval z (q j) * b ^ j)]
    exact h
  have hbv := GrdNineCShift_bound V b m (fun j => aeval z (q j)) hrel (V.valuation z ^ D)
    (one_le_pow₀ hzv) (fun j => hcb j j.2)
  apply (V.valuation_le_one_iff _).1
  rw [map_mul, map_pow, map_inv₀]
  calc V.valuation b * (V.valuation z)⁻¹ ^ D ≤ V.valuation z ^ D * (V.valuation z)⁻¹ ^ D :=
        mul_le_mul' hbv le_rfl
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0', one_pow]
