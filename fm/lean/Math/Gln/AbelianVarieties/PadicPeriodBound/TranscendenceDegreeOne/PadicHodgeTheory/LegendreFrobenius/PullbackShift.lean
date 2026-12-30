import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.PadicHodgeTheory.LegendreFrobenius.FunctionalPullback

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime] {Q E : (O p)[X]} {ρ : FunctionalSequence p} {ϖ : O p}

theorem dvd_of_loc (m : Q.Monic) (N D : ℕ) (F : (O p)[X]) (H : ∀ (S : Type) [CommRing S] (φ : (O p)[X] →+* S) (z : S),
    φ Q * z = 1 → φ (C ϖ) ^ N = 0 → φ F * z ^ D = 0) : C ϖ ^ N ∣ F := by
  let r := Ideal.Quotient.mk (Ideal.span {ϖ ^ N})
  let S := Localization.Away (Q.map r)
  have inj : Function.Injective (algebraMap (O p ⧸ Ideal.span {ϖ ^ N})[X] S) := IsLocalization.injective S
    (Submonoid.powers_le.2 (m.map r).mem_nonZeroDivisors)
  have z := IsLocalization.Away.mul_invSelf (S := S) (Q.map r)
  have := H S ((algebraMap (O p ⧸ Ideal.span {ϖ ^ N})[X] S).comp (mapRingHom r)) _ z (by
    rw [← map_pow, ← C_pow, RingHom.comp_apply, coe_mapRingHom, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), C_0, map_zero])
  rw [((IsUnit.of_mul_eq_one_right _ z).pow D).mul_left_eq_zero] at this
  have e : F.map r = 0 := inj (this.trans (map_zero _).symm)
  rw [← C_pow, C_dvd_iff_dvd_coeff]; intro i
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, e, coeff_zero]

def IsControlledFamily (ϖ : O p) (c : ℕ) (n : ℕ × ℕ → ℕ) (R : ℕ × ℕ → (O p)[X]) : Prop :=
  ∀ i, C ϖ ^ (i.1 + i.2) ∣ R i ∧ n i ≤ c * (i.1 + i.2 + 1) ∧ (R i).natDegree ≤ c * (i.1 + i.2 + 1)
variable {c : ℕ} {n n' : ℕ × ℕ → ℕ} {R R' : ℕ × ℕ → (O p)[X]}
theorem IsControlledFamily.summable_of_controlled_family (o : IsControlledFamily ϖ c n R) (f : IsFn Q ρ) (b : Bd ρ) (l : ‖(ϖ : ℂ_[p])‖ < 1) : Summable fun i => ρ (n i) (R i) := by
  refine f.summable_functional_of_dvd b l (fun i : ℕ × ℕ => i.1 + i.2) (tendsto_atTop.2 fun N => eventually_cofinite.2 ?_) n R c fun i => o i
  exact (range N ×ˢ range N).finite_toSet.subset fun i hi => by simp at hi ⊢; omega
theorem IsControlledFamily.box (o : IsControlledFamily ϖ c n R) (f : IsFn Q ρ) (N : ℕ) : ∃ F : (O p)[X], F.natDegree ≤ (Q.natDegree + 1) * (2 * c * (N + 1)) ∧
    ∑ i ∈ range N ×ˢ range N, ρ (n i) (R i) = ρ (2 * c * (N + 1)) F ∧ ∀ (S : Type) [CommRing S] (φ : (O p)[X] →+* S) (z : S),
    φ Q * z = 1 → φ F * z ^ (2 * c * (N + 1)) = ∑ i ∈ range N ×ˢ range N, φ (R i) * z ^ n i := by
  have l : ∀ i ∈ range N ×ˢ range N, c * (i.1 + i.2 + 1) ≤ 2 * c * (N + 1) := fun i hi => by
    simp at hi; rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  generalize 2 * c * (N + 1) = D at *
  refine ⟨∑ i ∈ range N ×ˢ range N, Q ^ (D - n i) * R i, natDegree_sum_le_of_forall_le _ _ fun i hi => ?_, ?_, fun S _ φ z hz => ?_⟩
  · refine natDegree_mul_le.trans ((add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      ((o i).2.2.trans (l i hi))).trans_eq (by ring))
  · rw [f.sum]; refine sum_congr rfl fun i hi => ?_
    rw [← f.functional_add_pow_mul _ (D - n i), Nat.add_sub_cancel' ((o i).2.1.trans (l i hi))]
  · rw [map_sum, sum_mul]; refine sum_congr rfl fun i hi => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((o i).2.1.trans (l i hi))
    rw [hd, Nat.add_sub_cancel_left, map_mul, map_pow, pow_add]
    have e : φ Q ^ d * z ^ d = 1 := by rw [← mul_pow, hz, one_pow]
    linear_combination φ (R i) * z ^ n i * e
theorem IsControlledFamily.two (o : IsControlledFamily ϖ c n R) (o' : IsControlledFamily ϖ c n' R') (f : IsFn Q ρ) (b : Bd ρ) (l : ‖(ϖ : ℂ_[p])‖ < 1) (m : Q.Monic)
    (H : ∀ (N : ℕ) (S : Type) [CommRing S] (φ : (O p)[X] →+* S) (z : S), φ Q * z = 1 → φ (C ϖ) ^ N = 0 →
      ∑ i ∈ range N ×ˢ range N, φ (R i) * z ^ n i = ∑ i ∈ range N ×ˢ range N, φ (R' i) * z ^ n' i) :
    ∑' i, ρ (n i) (R i) = ∑' i, ρ (n' i) (R' i) := by
  have t : Tendsto (fun N : ℕ => range N ×ˢ range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun a b ab => product_subset_product (range_mono ab) (range_mono ab))
      fun i => ⟨i.1 + i.2 + 1, by simp⟩
  have s := (Tendsto.comp (o.summable_of_controlled_family f b l).hasSum t).sub (Tendsto.comp (o'.summable_of_controlled_family f b l).hasSum t)
  obtain ⟨M, -, b⟩ := b
  refine sub_eq_zero.1 (tendsto_nhds_unique s (squeeze_zero_norm (fun N => ?_) (lim l M ((Q.natDegree + 1) * (2 * c)))))
  obtain ⟨F, d, e, k⟩ := o.box f N
  obtain ⟨F', d', e', k'⟩ := o'.box f N
  simp only [Function.comp, e, e', ← f.sub, mul_assoc (Q.natDegree + 1)]
  exact f.small b (dvd_of_loc m N _ _ fun S _ φ z hz hN => by rw [map_sub, sub_mul, k S φ z hz, k' S φ z hz, H N S φ z hz hN, sub_self])
    (Nat.le_mul_of_pos_left _ (by omega)) ((natDegree_sub_le _ _).trans (max_le d d'))
theorem controlled_family_of_dvd {c : ℕ} {A B P : (O p)[X]} (a : C ϖ ∣ A) (b : C ϖ ∣ B) (hA : A.natDegree ≤ c) (hB : B.natDegree ≤ c)
    (hP : P.natDegree ≤ c) (u : ℕ × ℕ → O p) {n : ℕ × ℕ → ℕ} (hn : ∀ i, n i ≤ c * (i.1 + i.2 + 1)) :
    IsControlledFamily ϖ c n fun i => C (u i) * (P * A ^ i.1 * B ^ i.2) := fun i => by
  refine ⟨Dvd.dvd.mul_left ?_ _, hn i, (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ((add_le_add
    (natDegree_mul_le.trans (add_le_add hP (natDegree_pow_le_of_le _ hA))) (natDegree_pow_le_of_le _ hB)).trans_eq (by ring)))⟩
  rw [pow_add, mul_assoc]; exact (mul_dvd_mul (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd b _)).mul_left _

theorem pull_sh (f : IsFn Q ρ) (b : Bd ρ) (mo : Q.Monic) (h2 : p ≠ 2) {m : ℕ} {Q' E' u : (O p)[X]} (hE : HasSmallCoefficients E) (hE' : HasSmallCoefficients E')
    (hF : HasSmallCoefficients (Q'.comp u - Q ^ (2 * m + 1))) (hF' : HasSmallCoefficients ((Q' + E').comp u - (Q + E) ^ (2 * m + 1))) (R : (O p)[X]) :
    pull m (Q + E) (Q' + E') u (sh E ρ) 0 R = sh E' (pull m Q Q' u ρ) 0 R := by
  replace hE' := hE'.comp u
  simp only [pull, sh, pw, zero_add, mul_comp, pow_comp, add_comp, ← tsum_mul_left, ← mul_assoc] at *
  generalize derivative u * R.comp u = P
  generalize Q'.comp u = Q' at *
  generalize E'.comp u = E' at *
  obtain ⟨ϖ, l, d⟩ := exists_common_divisor_of_small_list [E, E', Q' - Q ^ (2 * m + 1), Q' + E' - (Q + E) ^ (2 * m + 1)] (by simp [hE, hE', hF, hF'])
  simp only [List.forall_mem_cons] at d
  obtain ⟨hE, hE', hF, hF', -⟩ := d
  obtain ⟨c, c0, c1, c2, c3, c4, c5⟩ : ∃ c, 2 * m + 1 ≤ c ∧ (Q' + E' - (Q + E) ^ (2 * m + 1)).natDegree ≤ c ∧ E.natDegree ≤ c ∧ P.natDegree ≤ c ∧
    E'.natDegree ≤ c ∧ (Q' - Q ^ (2 * m + 1)).natDegree ≤ c :=
    ⟨2 * m + 1 + (Q' + E' - (Q + E) ^ (2 * m + 1)).natDegree + E.natDegree + P.natDegree + E'.natDegree + (Q' - Q ^ (2 * m + 1)).natDegree, by omega⟩
  have o := controlled_family_of_dvd hF' hE c1 c2 c3 (fun i => bo 0 i.1 * bo ((2 * m + 1) * i.1 + m) i.2) (n := fun i => (2 * m + 1) * i.1 + m + i.2) fun i => by
    nlinarith [Nat.mul_le_mul_right i.1 c0, Nat.mul_le_mul_right i.2 (show 1 ≤ c by omega)]
  have o' := controlled_family_of_dvd hE' hF c4 c5 c3 (fun i => bo 0 i.1 * bo i.1 i.2) (n := fun i => (2 * m + 1) * (i.1 + i.2) + m) fun i => by
    nlinarith [Nat.mul_le_mul_right (i.1 + i.2) c0]
  have := o.two o' f b l mo fun N S _ φ z hz hN => by
    have := Ke.truncatedBinomialSeries_double_sum ((φ.comp C).comp ι) (hf_eq h2) hN m (P := φ P) (Q' := φ Q') hz (map_dvd φ hE) (map_dvd φ hE')
    simpa only [bo, sum_product, map_mul, map_pow, map_sub, map_add, RingHom.comp_apply] using
      this (by simpa using map_dvd φ hF) (by simpa using map_dvd φ hF')
  rw [(o.summable_of_controlled_family f b l).tsum_prod, (o'.summable_of_controlled_family f b l).tsum_prod] at this
  simpa only [f.smul, Subring.coe_mul] using this

end MumfordTateTateForms.LG.Sd.K
