import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.CoefficientRingsStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]

theorem boundedLaurentRing_ext (L : Lr r S K) {x y : K} (h : L.co x = L.co y) : x = y := by
  have : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).mpr fun j i => by rw [map_sub, h, sub_self]; simp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem boundedLaurentRing_coeff_of (L : Lr r S K) (f : LaurentCoefficientFamily r S) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) :
    L.co (L.of f) = f :=
  Classical.epsilon_spec ((L.rg f).mpr ⟨hb, ht⟩)

theorem boundedLaurentRing_coeff_one (L : Lr r S K) (j : Fin (r + 1)) (n : ℤ) : L.co 1 j n = if n = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]

theorem tendsto_atBot_zero_of_neg_eq_zero (g : ℤ → S) (h : ∀ n < 0, g n = 0) : Tendsto g atBot (nhds 0) :=
  tendsto_const_nhds.congr' (Filter.eventually_atBot.mpr ⟨-1, fun n hn => (h n (by omega)).symm⟩)

theorem norm_coeff_invOfUnit_le_one (T : Subring S) (hU : IsUltrametricDist S) (φ : PowerSeries T) (u : Tˣ) (hφ : ∀ n, ‖((PowerSeries.coeff n φ : T) : S)‖ ≤ 1)
    (hu : ‖(((u⁻¹ : Tˣ) : T) : S)‖ ≤ 1) (n : ℕ) : ‖((PowerSeries.coeff n (PowerSeries.invOfUnit φ u) : T) : S)‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with h0
    · exact hu
    · push_cast
      rw [neg_mul, norm_neg]
      refine (norm_mul_le _ _).trans (mul_le_one₀ hu (norm_nonneg _) ?_)
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
      split_ifs with h2
      · push_cast
        exact (norm_mul_le _ _).trans (mul_le_one₀ (hφ _) (norm_nonneg _) (ih _ h2))
      · simp
end

section
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]
theorem exists_inv_power_series_coeff_mem (L : Lr r S K) (T : Subring S) (Q : LaurentCoefficientFamily r S) (hneg : ∀ j n, n < 0 → Q j n = 0) (hQ1 : ∀ j n, ‖Q j n‖ ≤ 1)
    (hQT : ∀ j n, Q j n ∈ T) (hu : ∀ j, ∃ v ∈ T, Q j 0 * v = 1 ∧ ‖v‖ ≤ 1) :
    ∃ y : K, L.of Q * y = 1 ∧ ‖y‖ ≤ 1 ∧ ∀ j n, L.co y j n ∈ T := by
  have hU : IsUltrametricDist S := L.ul.1
  choose v hvT hv1 hvn using hu
  let φ : Fin (r + 1) → PowerSeries T := fun j => PowerSeries.mk fun n => ⟨Q j n, hQT j n⟩
  let u : Fin (r + 1) → Tˣ := fun j => ⟨⟨Q j 0, hQT j 0⟩, ⟨v j, hvT j⟩, Subtype.ext (by simpa using hv1 j),
    Subtype.ext (by simpa [mul_comm] using hv1 j)⟩
  have hcφ : ∀ j, PowerSeries.constantCoeff (φ j) = ((u j : Tˣ) : T) := fun j => by
    simp [φ, u]
  let V : LaurentCoefficientFamily r S := fun j n => if 0 ≤ n then ((PowerSeries.coeff n.toNat (PowerSeries.invOfUnit (φ j) (u j)) : T) : S) else 0
  have hV1 : ∀ j n, ‖V j n‖ ≤ 1 := by
    intro j n
    simp only [V]
    split_ifs
    · exact norm_coeff_invOfUnit_le_one T hU (φ j) (u j) (fun m => by simpa [φ] using hQ1 j m) (by simpa [u] using hvn j) _
    · simp
  have hcoQ : L.co (L.of Q) = Q := boundedLaurentRing_coeff_of L Q ⟨1, hQ1⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ (hneg j)
  have hcoV : L.co (L.of V) = V := boundedLaurentRing_coeff_of L V ⟨1, hV1⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ fun n hn => by simp [V, not_le.mpr hn]
  refine ⟨L.of V, ?_, (L.nr _ 1 zero_le_one).mpr fun j i => by rw [hcoV]; exact hV1 j i, fun j n => by
    rw [hcoV]; simp only [V]; split_ifs
    · exact Subtype.property _
    · exact T.zero_mem⟩
  apply boundedLaurentRing_ext L
  funext j n
  rw [boundedLaurentRing_coeff_one]
  have hs := L.mu (L.of Q) (L.of V) j n
  rw [hcoQ, hcoV] at hs
  refine hs.unique ?_
  by_cases hn : n < 0
  · rw [if_neg (by omega)]
    have : (fun i => Q j i * V j (n - i)) = fun _ => 0 := by
      funext i
      by_cases hi : i < 0
      · rw [hneg j i hi, zero_mul]
      · have h' : ¬ (0 ≤ n - i) := by omega
        simp only [V, if_neg h', mul_zero]
    rw [this]; exact hasSum_zero
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    have hsum : HasSum (fun i => Q j i * V j ((N : ℤ) - i))
        (∑ i ∈ (Finset.range (N + 1)).map Nat.castEmbedding, Q j i * V j ((N : ℤ) - i)) := hasSum_sum_of_ne_finset_zero (by
        intro i hi
        simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hi
        by_cases h0 : i < 0
        · simp [hneg j i h0]
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
          have : N < k := by by_contra hk; exact hi k (by omega) rfl
          have h' : ¬ (0 ≤ (N : ℤ) - k) := by omega
          simp only [V, if_neg h', mul_zero])
    convert hsum using 1
    rw [Finset.sum_map]
    have key := congrArg (fun p => ((PowerSeries.coeff N p : T) : S)) (PowerSeries.mul_invOfUnit (φ j) (u j) (hcφ j))
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at key
    have key' : (∑ x ∈ Finset.range N.succ, ((PowerSeries.coeff x (φ j) : T) : S) *
        ((PowerSeries.coeff (N - x) (PowerSeries.invOfUnit (φ j) (u j)) : T) : S)) = if N = 0 then 1 else 0 := by
      have k2 := key
      push_cast at k2
      rw [k2]; split_ifs <;> simp
    simp only [Nat.cast_eq_zero]
    rw [← key']
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.castEmbedding_apply]
    have hk' : k ≤ N := by simp at hk; omega
    have e : ((N : ℤ) - (k : ℤ)) = ((N - k : ℕ) : ℤ) := by push_cast [Nat.cast_sub hk']; ring
    simp [V, φ, e]
end
end PadicSections.G.LocalCurveModels
