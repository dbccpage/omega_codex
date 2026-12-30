import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.FrobeniusLift

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {p : ℕ} [hp : Fact p.Prime] {Q E : ℤ_[p][X]} {ρ : KedlayaClassFunctional p} {h : ℤ_[p]}

theorem dvd_of_loc (m : Q.Monic) (N D : ℕ) (F : ℤ_[p][X]) (H : ∀ (S : Type) [CommRing S] (φ : ℤ_[p][X] →+* S) (z : S),
    φ Q * z = 1 → (p : S) ^ N = 0 → φ F * z ^ D = 0) : (p : ℤ_[p][X]) ^ N ∣ F := by
  let r := PadicInt.toZModPow (p := p) N
  let S := Localization.Away (Q.map r)
  have inj : Function.Injective (algebraMap (ZMod (p ^ N))[X] S) := IsLocalization.injective S
    (Submonoid.powers_le.2 (m.map r).mem_nonZeroDivisors)
  have z := IsLocalization.Away.mul_invSelf (S := S) (Q.map r)
  have := H S ((algebraMap (ZMod (p ^ N))[X] S).comp (mapRingHom r)) _ z (by
    rw [← Nat.cast_pow, ← map_natCast ((algebraMap (ZMod (p ^ N))[X] S).comp C), ZMod.natCast_self, map_zero])
  rw [((IsUnit.of_mul_eq_one_right _ z).pow D).mul_left_eq_zero] at this
  have e : F.map r = 0 := inj (this.trans (map_zero _).symm)
  rw [← map_natCast C, ← C_pow, C_dvd_iff_dvd_coeff]; intro i
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← coeff_map, e, coeff_zero]

def IsControlledDoubleSequence (c : ℕ) (n : ℕ × ℕ → ℕ) (R : ℕ × ℕ → ℤ_[p][X]) : Prop :=
  ∀ i, (p : ℤ_[p][X]) ^ (i.1 + i.2) ∣ R i ∧ n i ≤ c * (i.1 + i.2 + 1) ∧ (R i).natDegree ≤ c * (i.1 + i.2 + 1)
variable {c : ℕ} {n n' : ℕ × ℕ → ℕ} {R R' : ℕ × ℕ → ℤ_[p][X]}
theorem IsControlledDoubleSequence.summable_of_controlled (o : IsControlledDoubleSequence c n R) (f : IsFn Q ρ) (b : Bd ρ) : Summable fun i => ρ (n i) (R i) := by
  refine f.summable_of_dvd_of_degree_le b (fun i : ℕ × ℕ => i.1 + i.2) (tendsto_atTop.2 fun N => eventually_cofinite.2 ?_) n R c fun i => o i
  exact (range N ×ˢ range N).finite_toSet.subset fun i hi => by simp at hi ⊢; omega
theorem IsControlledDoubleSequence.box (o : IsControlledDoubleSequence c n R) (f : IsFn Q ρ) (N : ℕ) : ∃ F : ℤ_[p][X], F.natDegree ≤ (Q.natDegree + 1) * (2 * c * (N + 1)) ∧
    ∑ i ∈ range N ×ˢ range N, ρ (n i) (R i) = ρ (2 * c * (N + 1)) F ∧ ∀ (S : Type) [CommRing S] (φ : ℤ_[p][X] →+* S) (z : S),
    φ Q * z = 1 → φ F * z ^ (2 * c * (N + 1)) = ∑ i ∈ range N ×ˢ range N, φ (R i) * z ^ n i := by
  have l : ∀ i ∈ range N ×ˢ range N, c * (i.1 + i.2 + 1) ≤ 2 * c * (N + 1) := fun i hi => by
    simp at hi; rw [mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  generalize 2 * c * (N + 1) = D at *
  refine ⟨∑ i ∈ range N ×ˢ range N, Q ^ (D - n i) * R i, natDegree_sum_le_of_forall_le _ _ fun i hi => ?_, ?_, fun S _ φ z hz => ?_⟩
  · refine natDegree_mul_le.trans ((add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      ((o i).2.2.trans (l i hi))).trans_eq (by ring))
  · rw [f.sum]; refine sum_congr rfl fun i hi => ?_
    rw [← f.apply_add_pow_mul _ (D - n i), Nat.add_sub_cancel' ((o i).2.1.trans (l i hi))]
  · rw [map_sum, sum_mul]; refine sum_congr rfl fun i hi => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((o i).2.1.trans (l i hi))
    rw [hd, Nat.add_sub_cancel_left, map_mul, map_pow, pow_add]
    have e : φ Q ^ d * z ^ d = 1 := by rw [← mul_pow, hz, one_pow]
    linear_combination φ (R i) * z ^ n i * e
theorem IsControlledDoubleSequence.two (o : IsControlledDoubleSequence c n R) (o' : IsControlledDoubleSequence c n' R') (f : IsFn Q ρ) (b : Bd ρ) (m : Q.Monic)
    (H : ∀ (N : ℕ) (S : Type) [CommRing S] (φ : ℤ_[p][X] →+* S) (z : S), φ Q * z = 1 → (p : S) ^ N = 0 →
      ∑ i ∈ range N ×ˢ range N, φ (R i) * z ^ n i = ∑ i ∈ range N ×ˢ range N, φ (R' i) * z ^ n' i) :
    ∑' i, ρ (n i) (R i) = ∑' i, ρ (n' i) (R' i) := by
  have t : Tendsto (fun N : ℕ => range N ×ˢ range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun a b ab => product_subset_product (range_mono ab) (range_mono ab))
      fun i => ⟨i.1 + i.2 + 1, by simp⟩
  have s := (Tendsto.comp (o.summable_of_controlled f b).hasSum t).sub (Tendsto.comp (o'.summable_of_controlled f b).hasSum t)
  obtain ⟨M, -, b⟩ := b
  refine sub_eq_zero.1 (tendsto_nhds_unique s (squeeze_zero_norm (fun N => ?_) (lim (p := p) M ((Q.natDegree + 1) * (2 * c)))))
  obtain ⟨F, d, e, k⟩ := o.box f N
  obtain ⟨F', d', e', k'⟩ := o'.box f N
  simp only [Function.comp, e, e', ← f.sub, mul_assoc (Q.natDegree + 1)]
  exact f.small b (dvd_of_loc m N _ _ fun S _ φ z hz hN => by rw [map_sub, sub_mul, k S φ z hz, k' S φ z hz, H N S φ z hz hN, sub_self])
    (Nat.le_mul_of_pos_left _ (by omega)) ((natDegree_sub_le _ _).trans (max_le d d'))
theorem controlled_mul_pow_mul_pow {c : ℕ} {A B P : ℤ_[p][X]} (a : (p : ℤ_[p][X]) ∣ A) (b : (p : ℤ_[p][X]) ∣ B) (hA : A.natDegree ≤ c) (hB : B.natDegree ≤ c)
    (hP : P.natDegree ≤ c) (u : ℕ × ℕ → ℤ_[p]) {n : ℕ × ℕ → ℕ} (hn : ∀ i, n i ≤ c * (i.1 + i.2 + 1)) :
    IsControlledDoubleSequence c n fun i => C (u i) * (P * A ^ i.1 * B ^ i.2) := fun i => by
  refine ⟨Dvd.dvd.mul_left ?_ _, hn i, (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ((add_le_add
    (natDegree_mul_le.trans (add_le_add hP (natDegree_pow_le_of_le _ hA))) (natDegree_pow_le_of_le _ hB)).trans_eq (by ring)))⟩
  rw [pow_add, mul_assoc]; exact (mul_dvd_mul (pow_dvd_pow_of_dvd a _) (pow_dvd_pow_of_dvd b _)).mul_left _

theorem fr_sh (f : IsFn Q ρ) (b : Bd ρ) (m : Q.Monic) (hE : (p : ℤ_[p][X]) ∣ E) (h2 : p ≠ 2) (hh : 2 * h = 1) (R : ℤ_[p][X]) :
    fr h (Q + E) (sh h E ρ) 0 R = sh h E (fr h Q ρ) 0 R := by
  have hE' : (p : ℤ_[p][X]) ∣ expand _ p E := by simpa using map_dvd (expand ℤ_[p] p) hE
  have hF := frob_dvd Q
  have hF' := frob_dvd (Q + E)
  simp only [fr, sh, pw, zero_add, map_mul, map_pow, map_add, ← tsum_mul_left, ← mul_assoc] at *
  generalize (p : ℤ_[p][X]) * X ^ (p - 1) * expand _ p R = P
  generalize expand _ p Q = Q' at *
  generalize expand _ p E = E' at *
  have q := Nat.div_le_self p 2
  have q0 := hp.out.pos
  obtain ⟨c, c0, c1, c2, c3, c4, c5⟩ : ∃ c, p ≤ c ∧ (Q' + E' - (Q + E) ^ p).natDegree ≤ c ∧ E.natDegree ≤ c ∧ P.natDegree ≤ c ∧
    E'.natDegree ≤ c ∧ (Q' - Q ^ p).natDegree ≤ c :=
    ⟨p + (Q' + E' - (Q + E) ^ p).natDegree + E.natDegree + P.natDegree + E'.natDegree + (Q' - Q ^ p).natDegree, by omega⟩
  have o := controlled_mul_pow_mul_pow hF' hE c1 c2 c3 (fun i => bz h 0 i.1 * bz h (p * i.1 + p / 2) i.2) (n := fun i => p * i.1 + p / 2 + i.2) fun i => by
    nlinarith [Nat.mul_le_mul_right i.1 c0, Nat.mul_le_mul_right i.2 (q0.trans_le c0)]
  have o' := controlled_mul_pow_mul_pow hE' hF c4 c5 c3 (fun i => bz h 0 i.1 * bz h i.1 i.2) (n := fun i => p * (i.1 + i.2) + p / 2) fun i => by
    nlinarith [Nat.mul_le_mul_right (i.1 + i.2) c0]
  have := o.two o' f b m fun N S _ φ z hz hN => by
    have d : ∀ {A}, (p : ℤ_[p][X]) ∣ A → (p : S) ∣ φ A := fun a => by simpa using map_dvd φ a
    have := truncatedBinomialSeries_double_sum (φ.comp C) hh hN (p / 2) (P := φ P) (Q' := φ Q') hz (d hE) (d hE')
    rw [← odd_p h2] at this
    simpa only [sum_product, map_mul, map_pow, map_sub, map_add, RingHom.comp_apply] using
      this (by simpa using d hF) (by simpa using d hF')
  rw [(o.summable_of_controlled f b).tsum_prod, (o'.summable_of_controlled f b).tsum_prod] at this
  simpa only [f.smul, PadicInt.coe_mul] using this

end MumfordTateTateForms.LG.Ke
