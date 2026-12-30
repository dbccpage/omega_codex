import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.CoefficientPower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def HasPowerCoefficients {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K) (q : ℕ) (δ : ℝ)
    (u u' : K) : Prop := ∀ j i, ‖C.co u' j i - C.co u j i ^ q‖ ≤ δ

theorem norm_add_pow_prime_pow_sub_le₂ (l m : ℕ) [Fact l.Prime] {x y : ℂ_[l]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ l ^ m - x ^ l ^ m - y ^ l ^ m‖ ≤ ‖(l : ℂ_[l])‖ := by
  have hp : l.Prime := Fact.out
  obtain ⟨q', hq'⟩ : ∃ q', l ^ m = q' + 1 := ⟨l ^ m - 1, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos m)).symm⟩
  have e : (x + y) ^ (q' + 1) - x ^ (q' + 1) - y ^ (q' + 1) =
      ∑ k ∈ Finset.range q', x ^ (k + 1) * y ^ (q' + 1 - (k + 1)) * ((q' + 1).choose (k + 1) : ℂ_[l]) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  rw [hq', e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro k hk
  have hk' : k < q' := Finset.mem_range.1 hk
  obtain ⟨t, ht⟩ := hp.dvd_choose_pow (n := m) (k := k + 1) (by omega) (by omega)
  rw [hq'] at ht
  rw [ht, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h3 := IsUltrametricDist.norm_natCast_le_one ℂ_[l] t
  have a1 : ‖x‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
  have a2 : ‖y‖ ^ (q' + 1 - (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  calc _ ≤ 1 * 1 * (‖(l : ℂ_[l])‖ * 1) := by gcongr
    _ = _ := by ring

theorem norm_sum_pow_prime_pow_sub_le (l m : ℕ) [Fact l.Prime] {ι : Type} (s : Finset ι) (c : ι → ℂ_[l]) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    ‖(∑ i ∈ s, c i) ^ l ^ m - ∑ i ∈ s, c i ^ l ^ m‖ ≤ ‖(l : ℂ_[l])‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_pos (Fact.out : l.Prime).pos m).ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ‖∑ i ∈ s, c i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have e : (c a + ∑ i ∈ s, c i) ^ l ^ m - (c a ^ l ^ m + ∑ i ∈ s, c i ^ l ^ m) =
        ((c a + ∑ i ∈ s, c i) ^ l ^ m - c a ^ l ^ m - (∑ i ∈ s, c i) ^ l ^ m) + ((∑ i ∈ s, c i) ^ l ^ m - ∑ i ∈ s, c i ^ l ^ m) := by
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_add_pow_prime_pow_sub_le₂ l m (hc a (Finset.mem_insert_self a s)) hs)
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi)))

theorem hasPowerCoefficients_mul {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) {u v u' v' : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ‖u'‖ ≤ 1) (h1 : HasPowerCoefficients C (l ^ m) δ u u') (h2 : HasPowerCoefficients C (l ^ m) δ v v') :
    HasPowerCoefficients C (l ^ m) δ (u * v) (u' * v') := by
  intro j n
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hl
  have b : ∀ x : K, ‖x‖ ≤ 1 → ∀ j i, ‖C.co x j i‖ ≤ 1 := fun x hx => (C.nr x 1 zero_le_one).1 hx
  have hc1 : ∀ i, ‖C.co u j i * C.co v j (n - i)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (b u hu j i) (norm_nonneg _) (b v hv j _)
  have hcc : ∀ i, ‖C.co u' j i * C.co v' j (n - i) - (C.co u j i * C.co v j (n - i)) ^ l ^ m‖ ≤ δ := by
    intro i
    rw [mul_pow]
    have e : C.co u' j i * C.co v' j (n - i) - C.co u j i ^ l ^ m * C.co v j (n - i) ^ l ^ m =
        C.co u' j i * (C.co v' j (n - i) - C.co v j (n - i) ^ l ^ m) + (C.co u' j i - C.co u j i ^ l ^ m) * C.co v j (n - i) ^ l ^ m := by
      ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b u' hu' j i)).trans (h2 j (n - i))
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (b v hv j _))).trans (h1 j i)
  have hfin : ∀ s : Finset ℤ, ‖∑ i ∈ s, C.co u' j i * C.co v' j (n - i) - (∑ i ∈ s, C.co u j i * C.co v j (n - i)) ^ l ^ m‖ ≤ δ := by
    intro s
    have e : ∑ i ∈ s, C.co u' j i * C.co v' j (n - i) - (∑ i ∈ s, C.co u j i * C.co v j (n - i)) ^ l ^ m =
        ∑ i ∈ s, (C.co u' j i * C.co v' j (n - i) - (C.co u j i * C.co v j (n - i)) ^ l ^ m) +
          (∑ i ∈ s, (C.co u j i * C.co v j (n - i)) ^ l ^ m - (∑ i ∈ s, C.co u j i * C.co v j (n - i)) ^ l ^ m) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ0 fun i _ => hcc i
    · rw [norm_sub_rev]; exact (norm_sum_pow_prime_pow_sub_le l m s _ fun i _ => hc1 i).trans hl
  have t1 : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, C.co u j i * C.co v j (n - i)) atTop (nhds (C.co (u * v) j n)) := C.mu u v j n
  have t2 : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, C.co u' j i * C.co v' j (n - i)) atTop (nhds (C.co (u' * v') j n)) :=
    C.mu u' v' j n
  exact le_of_tendsto' (t2.sub (t1.pow (l ^ m))).norm hfin

end PadicSections.G.LocalCurveModels
