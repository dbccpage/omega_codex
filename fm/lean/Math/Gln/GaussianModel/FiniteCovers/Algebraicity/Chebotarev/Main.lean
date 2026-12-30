import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.WeilInequality
import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.SplittingField
import Gln.GaussianModel.FiniteCovers.AmbientClosure

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory MulAction Polynomial
open Integers (placesOver primesIn eventually_primesIn weight_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {H : Subgroup Z} [H.Normal] {Split : ℕ → Prop}

namespace DivisibilityMarkings.ChebotarevSplittingField
variable (T : SlidingFunctions.Tower D Z) (o : IsOpen (H : Set Z)) {F : ℤ[X]}

variable (H) in
def rootStabilizer₂ (x : F.rootSet Qbar) : Subgroup Z := H ⊓ (stabilizer GalQ x).comap T.galois

include o

omit [H.Normal] in
theorem isOpen_fixer (x : F.rootSet Qbar) : IsOpen (rootStabilizer₂ H T x : Set Z) := o.inter ((isOpen_stabilizer x).preimage T.galois.2)

theorem le_sum_rootStabilizer₂ {p : Nat.Primes} {n : ℕ} (i : T.inertia p ≤ H) (good : ¬(p.1 : ℤ) ∣ disc F)
    (roots : T.cls p ∈ H → n ≤ Nat.card {z : ZMod p // F.aeval z = 0}) :
    n * (placesOver D p).real {v | T.θ (p, v) ∈ H} ≤ ∑ x : F.rootSet Qbar, (placesOver D p).real {v | T.θ (p, v) ∈ rootStabilizer₂ H T x} := by
  have m {U : Subgroup Z} (o : IsOpen (U : Set Z)) : MeasurableSet {v | T.θ (p, v) ∈ U} := T.measurable_θ.comp measurable_prodMk_left o.measurableSet
  have int {U : Subgroup Z} (o) : Integrable ({v | T.θ (p, v) ∈ U}.indicator (1 : L.Place → ℝ)) (placesOver D p) := (integrable_const 1).indicator (m o)
  simp only [← integral_indicator_one (m o), ← integral_indicator_one (m (isOpen_fixer T o _))]
  rw [← integral_const_mul, ← integral_finsetSum _ fun x _ => int (isOpen_fixer T o x)]
  refine integral_mono_ae ((int o).const_mul _) (integrable_finsetSum _ fun x _ => int (isOpen_fixer T o x)) ?_
  filter_upwards [SlidingFunctions.Packets.ae_inClass T p, T.isFrobenius p] with v ⟨g, c⟩ frob
  classical
  by_cases h : T.θ (p, v) ∈ H
  · have : T.cls p ∈ H := by simpa using ‹H.Normal›.mem_comm (H.inv_mem_iff.1 ((H.mul_mem_cancel_right h).1 (i c)))
    have := (roots this).trans (card_roots_le p.2 good frob)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    simpa [Set.indicator_apply, rootStabilizer₂, h] using this
  · simp [rootStabilizer₂, h]

omit [H.Normal] in
theorem index_rootStabilizer₂ (i : Irreducible F) (d : 0 < F.natDegree) {z} (e : T.galois z = 1) (n : z ∉ H) (x : F.rootSet Qbar) :
    (rootStabilizer₂ H T x).index ∈ Set.Icc (2 * Fintype.card (F.rootSet Qbar)) (H.index * Fintype.card (F.rootSet Qbar)) := by
  rw [← index_stabilizer i d x, ← Subgroup.index_comap_of_surjective _ (f := (T.galois : Z →* GalQ)) T.surjective]
  refine ⟨?_, Subgroup.index_inf_le⟩
  have fin := (finiteIndex (isOpen_fixer T o x)).1
  rw [rootStabilizer₂, ← Subgroup.relIndex_mul_index inf_le_right] at fin ⊢
  exact Nat.mul_le_mul_right _ ((Nat.two_le_iff _).2 ⟨left_ne_zero_of_mul fin, fun h => n (Subgroup.relIndex_eq_one.1 h (x := z) (by simp [e])).1⟩)

theorem mem_of_hasRoots [SlidingFunctions.HasCurves T] (split : ∀ᶠ p : Nat.Primes in cofinite, T.cls p ∈ H → Split p) (roots : HasRoots H.index Split) (z)
    (e : T.galois z = 1) : z ∈ H := by
  classical
  by_contra out
  obtain ⟨K, k, upper⟩ := exists_weight_le T.old o
  have N := one_le_index o
  have : Tendsto (fun P : ℝ => H.index * (7 * K + 5) * (P ^ 4 * Real.exp (P / 4) * Real.exp (-(P / 2)))) atTop (𝓝 0) := by
    convert ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.atTop_div_const four_pos)).const_mul (H.index * (7 * K + 5) * 4 ^ 4) using 2
    · rw [mul_assoc (_ ^ 4), ← Real.exp_add]; dsimp; ring_nf
    · simp
  obtain ⟨P₀, large⟩ := eventually_atTop.1 <| (this.eventually_le_const (u := 100⁻¹) (by norm_num)).and <|
    (le_weight T.equidistributed T.pos_θ T.measurable_θ o (ι := 2 / 5) (c := 1 / 3 / H.index) (by norm_num) (by gcongr ?_ / _; norm_num)).and <|
    weight_le_share.and <| (eventually_ge_atTop 40).and <|
    eventually_primesIn (split.and (SlidingFunctions.Packets.inertia_small T (o.mem_nhds H.one_mem))) (2 / 5)
  obtain ⟨κ, l, big⟩ := exists_ge_ge P₀ (2 ^ 8 * 100 * H.index)
  obtain ⟨P, F, l', irr, pos, deg, coeff, few⟩ := roots κ (by linarith)
  obtain ⟨error, lower, ⟨window, share⟩, large, good⟩ := large P (l.trans l')
  have one : 1 ≤ Real.exp (P / 4) := Real.one_le_exp (by positivity)
  replace coeff (j) : |(F.coeff j : ℝ)| ≤ Real.exp (Real.exp (P / 4)) := (coeff j).trans (by gcongr; linarith)
  obtain ⟨E, _, _, fix, genus⟩ := exists_field pos one coeff
  let Bad (p : Nat.Primes) := (p.1 : ℤ) ∣ disc F
  let Few (p : ℕ) := Split p ∧ Nat.card {z : ZMod p // F.aeval z = 0} < H.index
  have h₁ : ∑ p ∈ primesIn (2 / 5) P with Bad p, Real.log p / p ≤ 5 * Real.exp (P / 4) * P ^ 4 * Real.exp (-(P / 2)) := calc
    _ ≤ ∑ p ∈ primesIn (2 / 5) P with Bad p, Real.log p * Real.exp (-(P / 2)) := Finset.sum_le_sum fun p m => by
      rw [Real.exp_neg, ← div_eq_mul_inv]; gcongr; exact le_trans (by gcongr; linarith) (exp_le_prime (Finset.mem_filter.1 m).1)
    _ ≤ (∑ p ∈ (disc F).natAbs.primeFactors, Real.log p) * Real.exp (-(P / 2)) := by
      rw [← Finset.sum_mul, ← Finset.sum_image (f := fun p : ℕ => Real.log p) (g := fun p : Nat.Primes => p.1) Nat.Primes.coe_nat_injective.injOn]
      gcongr
      exact Finset.image_subset_iff.2 fun p m => Nat.mem_primeFactors.2
        ⟨p.2, Int.natCast_dvd.1 (Finset.mem_filter.1 m).2, Int.natAbs_ne_zero.2 (disc_ne_zero irr.ne_zero)⟩
    _ ≤ _ := by grw [sum_bad_le pos one coeff, deg]; gcongr <;> linarith
  have h₂ : H.index * ∑ p ∈ primesIn (2 / 5) P with Few p.1, Real.log p / p ≤ 100⁻¹ := by
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 window)
    grw [mul_assoc, share _ (by norm_num) Few, ← few, ← big]
    exact le_of_eq (by simp only [Few]; ring)
  have h₃ : ∑ x : F.rootSet Qbar, ∑ p ∈ primesIn (2 / 5) P with ¬Bad p, Real.log p / p * (placesOver D p).real {v | T.θ (p, v) ∈ rootStabilizer₂ H T x} ≤
      3 / 10 + P * (K * (H.index * P) * (7 * Real.exp (P / 4) * P ^ 2) * Real.exp (-(P / 2))) := by
    have card : (Fintype.card (F.rootSet Qbar) : ℝ) ≤ P := (Nat.cast_le.2 card_rootSet_le).trans deg
    calc _ ≤ ∑ _ : F.rootSet Qbar, (3 / 5 / (2 * Fintype.card (F.rootSet Qbar)) + K * (H.index * P) * (7 * Real.exp (P / 4) * P ^ 2) * Real.exp (-(P / 2))) := by
          refine Finset.sum_le_sum fun x _ => (upper E _ (fix ▸ iInf_le _ x) P large _ (Finset.filter_subset ..) fun p m =>
            ⟨(good p (Finset.mem_filter.1 m).1).2, fix ▸ le_iInf (inertia_le_stabilizer p.2 (Finset.mem_filter.1 m).2)⟩).trans ?_
          have : Nonempty _ := ⟨x⟩
          obtain ⟨lo, hi⟩ := index_rootStabilizer₂ T o irr pos e out x
          grw [genus, deg]
          gcongr
          exacts [mod_cast lo, by grw [← card]; exact mod_cast hi]
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
          gcongr
          exact le_trans (le_of_eq (by ring)) (mul_le_of_le_one_right (by norm_num) (div_self_le_one (Fintype.card (F.rootSet Qbar) : ℝ)))
  have : H.index * ∑ p ∈ primesIn (2 / 5) P, Real.log p / p * (placesOver D p).real {v | T.θ (p, v) ∈ H} ≤ _ :=
    le_trans ?_ (add_le_add_three (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans N)) h₂ h₃)
  · linarith [(div_le_iff₀' (by positivity)).1 lower]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p m => ?_
  have w := weight_pos p
  have crude : H.index * (Real.log p / p * (placesOver D p).real {v | T.θ (p, v) ∈ H}) ≤ H.index * (Real.log p / p) := by
    grw [measureReal_le_one, mul_one]
  by_cases bad : Bad p
  · rw [ite_eq_left bad, add_assoc]; exact le_add_of_le_of_nonneg crude (by positivity)
  by_cases few : Few p
  · rw [ite_eq_left few]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) crude) (by positivity)
  rw [ite_eq_left bad, mul_left_comm]
  exact le_add_of_nonneg_of_le (by positivity) <| mul_le_mul_of_nonneg_left
    (le_sum_rootStabilizer₂ T o (good p m).2 bad fun c => not_lt.1 fun l => few ⟨(good p m).1 c, l⟩) w.le

end DivisibilityMarkings.ChebotarevSplittingField

theorem Stage.mem_of_hasRoots (S : Stage L Z) (o : IsOpen (H : Set Z)) : (∀ᶠ p : Nat.Primes in cofinite, S.T.cls p ∈ H → Split p) →
    DivisibilityMarkings.HasRoots H.index Split → ∀ z, S.T.galois z = 1 → z ∈ H := DivisibilityMarkings.ChebotarevSplittingField.mem_of_hasRoots S.T o

end FiniteCoverTheory
