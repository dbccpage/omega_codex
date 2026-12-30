import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ModuleProjectorStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ProjectorNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentialSumProjector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteDifferences.PeriodicDivisibility

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Polynomial Finset

section

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {V : Type*} [AddCommGroup V] [Module C V] (N : V → ℝ)

theorem ultrametric_seminorm_sum_le (hN0 : ∀ x, 0 ≤ N x) (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : C) x, N (c • x) ≤ ‖c‖ * N x) {ι : Type*} (s : Finset ι) (f : ι → V)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, N (f i) ≤ B) : N (∑ i ∈ s, f i) ≤ B := by
  classical
  have hN00 : N 0 ≤ 0 := by
    have := hNsmul 0 (0 : V); simpa using this
  induction s using Finset.induction_on with
  | empty => simpa using hN00.trans hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hNadd _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem gauss_seminorm_coeff_mul_pow_le_of_sum_le (hN0 : ∀ x, 0 ≤ N x) (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : C) x, N (c • x) ≤ ‖c‖ * N x)
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (K : ℕ) (D : ℕ → V) (c : C) (hc : c ≠ 0) (M : ℝ)
    (hM : ∀ z : C, ‖z‖ ≤ ‖c‖ → N (∑ l ∈ range (K + 1), z ^ l • D l) ≤ M) :
    ∀ j ≤ K, N (D j) * ‖c‖ ^ j ≤ M := by
  classical
  intro j hj
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hM0 : 0 ≤ M := (hN0 _).trans (hM 0 (by simp))
  obtain ⟨T, hcard, hle, hsep⟩ := exists_finset_unit_ball_one_le_norm_sub hres (K + 1)
  set v : C → C := fun t => c * t with hv
  have hinj : Set.InjOn v T := fun t _ t' _ h => mul_left_cancel₀ hc h
  set b : C → ℕ → C := fun i j => (Lagrange.basis T v i).coeff j with hb
  have hmono : ∀ l ≤ K, (if j = l then (1 : C) else 0) = ∑ i ∈ T, v i ^ l * b i j := by
    intro l hl
    have hdeg : (X ^ l : C[X]).degree < T.card := by
      rw [hcard, degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hl
    have h := congrArg (fun P : C[X] => P.coeff j) (Lagrange.eq_interpolate hinj hdeg)
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
      coeff_X_pow] at h
    rw [h]
  have hDj : D j = ∑ i ∈ T, b i j • ∑ l ∈ range (K + 1), v i ^ l • D l := by
    have h1 : D j = ∑ l ∈ range (K + 1), (if j = l then (1 : C) else 0) • D l := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
    rw [h1]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hmono l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)), Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  have hWb : ∀ i ∈ T, weightedCoeffLeOne ‖c‖ (Lagrange.basis T v i) := by
    intro i hi
    unfold Lagrange.basis
    refine weightedCoeffLeOne_prod hr _ _ fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkT : k ∈ T := Finset.mem_of_mem_erase hk
    refine weightedCoeffLeOne_basisDivisor hr _ _ ?_ ?_
    · have : v i - v k = c * (i - k) := by simp [hv, mul_sub]
      rw [this, norm_mul]
      have := hsep i hi k hkT (Ne.symm hki)
      nlinarith [norm_nonneg (i - k)]
    · simp only [hv, norm_mul]; nlinarith [hle k hkT, norm_nonneg k]
  have hck : 0 < ‖c‖ ^ j := pow_pos hr j
  rw [← le_div_iff₀ hck, hDj]
  refine ultrametric_seminorm_sum_le N hN0 hNadd hNsmul _ _ _ (div_nonneg hM0 hck.le) ?_
  intro i hi
  refine (hNsmul _ _).trans ?_
  have h1 := hM (v i) (by simp only [hv, norm_mul]; nlinarith [hle i hi, norm_nonneg c])
  have h2 : ‖b i j‖ ≤ 1 / ‖c‖ ^ j := by rw [le_div_iff₀ hck]; exact hWb i hi j
  calc ‖b i j‖ * N (∑ l ∈ range (K + 1), v i ^ l • D l) ≤ (1 / ‖c‖ ^ j) * M :=
        mul_le_mul h2 h1 (hN0 _) (by positivity)
    _ = M / ‖c‖ ^ j := by ring

end

section Proj

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {V : Type*} [AddCommGroup V] [Module C V] (N : V → ℝ)

theorem seminorm_sum_filter_dvd_sub_le_prime_mul (hN0 : ∀ x, 0 ≤ N x) (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : C) x, N (c • x) ≤ ‖c‖ * N x)
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (p : ℕ) (hp : p.Prime) (hpn : ‖(p : C)‖ = (p : ℝ)⁻¹) (k : ℕ) (c : C) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hcq : (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k))
    {ι : Type*} (S : Finset ι) (e : ι → ℤ) (ψ : ι → V) (M : ℝ)
    (hM : ∀ y : C, ‖y - 1‖ ≤ ‖c‖ → N (∑ x ∈ S, (y ^ e x) • ψ x) ≤ M) (a : ℤ) :
    N (∑ x ∈ S with ((p ^ k : ℕ) : ℤ) ∣ e x - a, ψ x) ≤ p * M := by
  classical
  set q := p ^ k with hqdef
  have hq : 0 < q := pow_pos hp.pos k
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hM0 : 0 ≤ M := (hN0 _).trans (hM 1 (by simp [hr.le]))
  set Nn : ℕ := ∑ x ∈ S, (e x).natAbs with hNn
  have hNge : ∀ x ∈ S, 0 ≤ e x + Nn := by
    intro x hx
    have h1 : (e x).natAbs ≤ Nn := Finset.single_le_sum (f := fun x => (e x).natAbs)
      (fun _ _ => Nat.zero_le _) hx
    have h2 : -e x ≤ ((e x).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs (e x)
    have h3 : ((e x).natAbs : ℤ) ≤ (Nn : ℤ) := by exact_mod_cast h1
    linarith
  set n : ι → ℕ := fun x => (e x + Nn).toNat with hn
  have hncast : ∀ x ∈ S, ((n x : ℕ) : ℤ) = e x + Nn :=
    fun x hx => Int.toNat_of_nonneg (hNge x hx)
  set B : ℕ := ∑ x ∈ S, n x with hB
  have hnB : ∀ x ∈ S, n x ≤ B := fun x hx =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hx
  set D : ℕ → V := fun j => ∑ x ∈ S, ((n x).choose j : C) • ψ x with hD
  have hval : ∀ z : C, ‖z‖ ≤ ‖c‖ → N (∑ l ∈ range (B + 1), z ^ l • D l) ≤ M := by
    intro z hz
    have hz1 : ‖z + 1‖ = 1 := by
      have hne : ‖z‖ ≠ ‖(1 : C)‖ := by rw [norm_one]; exact (hz.trans_lt hc1).ne
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one]
      exact max_eq_right (hz.trans hc1.le)
    have hz0 : z + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
    have hsum : ∑ l ∈ range (B + 1), z ^ l • D l =
        (z + 1) ^ Nn • ∑ x ∈ S, ((z + 1) ^ e x) • ψ x := by
      simp_rw [hD, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_smul]
      congr 1
      have hpow : (z + 1) ^ (n x) = ∑ l ∈ range (B + 1), z ^ l * ((n x).choose l : C) := by
        rw [add_pow]
        have hsub : range (n x + 1) ⊆ range (B + 1) :=
          Finset.range_subset_range.mpr (by have := hnB x hx; omega)
        rw [Finset.sum_subset hsub (fun l _ hl => by
          rw [Finset.mem_range, not_lt] at hl
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero])]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [one_pow, mul_one]
      rw [← hpow, ← zpow_natCast, hncast x hx, zpow_add₀ hz0, zpow_natCast, mul_comm]
    rw [hsum]
    refine (hNsmul _ _).trans ?_
    rw [norm_pow, hz1, one_pow, one_mul]
    exact hM (z + 1) (by simpa using hz)
  have hcoef : ∀ j ≤ B, N (D j) * ‖c‖ ^ j ≤ M :=
    gauss_seminorm_coeff_mul_pow_le_of_sum_le N hN0 hNadd hNsmul hres B D c hc M hval
  set δ : ℤ → ℤ := fun t => if (q : ℤ) ∣ t - (a + Nn) then 1 else 0 with hδ
  set cc : ℕ → ℤ := fun j => (fwdDiff (1 : ℤ))^[j] δ 0 with hcc
  have hmahler : ∀ x ∈ S, (δ (n x) : C) = ∑ j ∈ range (B + 1), ((n x).choose j : C) * (cc j : C) := by
    intro x hx
    have h := shift_eq_sum_fwdDiff_iter (1 : ℤ) δ (n x) 0
    simp only [zero_add, nsmul_eq_mul, mul_one] at h
    have h2 : (δ (n x) : C) = ∑ j ∈ range (n x + 1), ((n x).choose j : C) * (cc j : C) := by
      rw [h]; push_cast; rfl
    rw [h2]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := hnB x hx; omega)) ?_
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hclass : ∑ x ∈ S with (q : ℤ) ∣ e x - a, ψ x =
      ∑ j ∈ range (B + 1), (cc j : C) • D j := by
    rw [Finset.sum_filter]
    have : ∀ x ∈ S, (if (q : ℤ) ∣ e x - a then ψ x else 0) = (δ (n x) : C) • ψ x := by
      intro x hx
      have hiff : ((q : ℤ) ∣ (n x : ℤ) - (a + Nn)) ↔ (q : ℤ) ∣ e x - a := by
        rw [hncast x hx]; ring_nf
      simp only [hδ, hiff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this]
    simp_rw [hD, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hmahler x hx, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [hqdef] at hclass
  rw [hclass]
  refine ultrametric_seminorm_sum_le N hN0 hNadd hNsmul _ _ _ (mul_nonneg hp0.le hM0) ?_
  intro j hj
  have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨t, ht⟩ : (p : ℤ) ^ (j / q) ∣ cc j := by
    refine AbsoluteGrothendieck.key_pow_div_dvd_fwdDiff_iterate_of_periodic (p : ℤ) q hq ?_ δ ?_ j 0
    · intro i hi hiq
      exact Nat.cast_dvd_cast (hp.dvd_choose_pow hi.ne' hiq.ne)
    · intro x
      have : x + (q : ℤ) - (a + Nn) = (x - (a + Nn)) + (q : ℤ) := by ring
      simp only [hδ, this, dvd_add_self_right]
  have hcj : ‖(cc j : C)‖ ≤ ((p : ℝ) ^ (j / q))⁻¹ := by
    rw [ht]; push_cast
    rw [norm_mul, norm_pow, hpn, inv_pow]
    calc ((p : ℝ) ^ (j / q))⁻¹ * ‖(t : C)‖ ≤ ((p : ℝ) ^ (j / q))⁻¹ * 1 := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one C t
      _ = _ := mul_one _
  have hDj : N (D j) ≤ M / ‖c‖ ^ j := by
    rw [le_div_iff₀ (pow_pos hr j)]; exact hcoef j hjB
  have hs1 : 1 ≤ ‖c‖⁻¹ := by rw [le_inv_comm₀ one_pos hr, inv_one]; exact hc1.le
  have hsq : ‖c‖⁻¹ ^ q ≤ p := by
    rw [inv_pow]; rw [inv_le_comm₀ (pow_pos hr _) hp0]; exact hcq
  have hsj := pow_le_pow_one_add_div hq hs1 hsq j
  refine (hNsmul _ _).trans ?_
  calc ‖(cc j : C)‖ * N (D j) ≤ ((p : ℝ) ^ (j / q))⁻¹ * (M / ‖c‖ ^ j) :=
        mul_le_mul hcj hDj (hN0 _) (inv_nonneg.mpr (pow_pos hp0 _).le)
    _ = ((p : ℝ) ^ (j / q))⁻¹ * ‖c‖⁻¹ ^ j * M := by rw [inv_pow]; ring
    _ ≤ ((p : ℝ) ^ (j / q))⁻¹ * (p : ℝ) ^ (1 + j / q) * M := by gcongr
    _ = p * M := by
        rw [pow_add, pow_one]; field_simp

open Classical in
theorem seminorm_class_projection_le (hN0 : ∀ x, 0 ≤ N x) (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : C) x, N (c • x) ≤ ‖c‖ * N x)
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (p : ℕ) (hp : p.Prime) (hpn : ‖(p : C)‖ = (p : ℝ)⁻¹) (k : ℕ) (c : C) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hcq : (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k)) {g : ℕ}
    (S : Finset (Fin g → ℤ)) (φ : (Fin g → ℤ) → V) (M : ℝ)
    (hM : ∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) → N (∑ m ∈ S, (∏ i, Y i ^ m i) • φ m) ≤ M)
    (a : Fin g → ℤ) :
    ∀ U : Finset (Fin g), ∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
      N (∑ m ∈ S with congrOnCoords (p ^ k) a U m, (∏ i ∈ Uᶜ, Y i ^ m i) • φ m)
        ≤ (p : ℝ) ^ U.card * M := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro Y hY
    have hf : (S.filter fun m => congrOnCoords (p ^ k) a ∅ m) = S := by
      apply Finset.filter_true_of_mem; intro m _ i hi; simp at hi
    simpa [hf] using hM Y hY
  | insert j U hj ih =>
    intro Y hY
    have h1 := seminorm_sum_filter_dvd_sub_le_prime_mul N hN0 hNadd hNsmul hres p hp hpn k c hc hc1 hcq
      (S.filter fun m => congrOnCoords (p ^ k) a U m) (fun m => m j)
      (fun m => (∏ i ∈ (insert j U)ᶜ, Y i ^ m i) • φ m) ((p : ℝ) ^ U.card * M)
      (by
        intro y hy
        have hY' : ∀ i, ‖Function.update Y j y i - 1‖ ≤ ‖c‖ := by
          intro i
          by_cases hij : i = j
          · subst hij; simpa using hy
          · simpa [Function.update_of_ne hij] using hY i
        have h := ih (Function.update Y j y) hY'
        have hjU : j ∈ Uᶜ := by simpa using hj
        convert h using 3 with m _
        rw [smul_smul, ← Finset.mul_prod_erase Uᶜ _ hjU, Finset.compl_insert,
          Function.update_self]
        congr 2
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      (a j)
    have hfilt : ((S.filter fun m => congrOnCoords (p ^ k) a U m).filter
        fun m => ((p ^ k : ℕ) : ℤ) ∣ m j - a j) =
        S.filter fun m => congrOnCoords (p ^ k) a (insert j U) m := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro m _
      simp only [congrOnCoords, Finset.forall_mem_insert]
      tauto
    rw [hfilt] at h1
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    calc _ ≤ (p : ℝ) * ((p : ℝ) ^ U.card * M) := h1
      _ = (p : ℝ) ^ U.card * p * M := by ring

theorem classProjectorBoundModule_thm : classProjectorBoundModule := by
  classical
  intro C _ _ V _ _ N hN0 hNadd hNsmul hres p hp hpn k g c hc hc1 hcq S φ M hM a
  have h := seminorm_class_projection_le N hN0 hNadd hNsmul hres p hp hpn k c hc hc1 hcq S φ M hM a
    Finset.univ (fun _ => 1) (by intro i; simp [(norm_nonneg c)])
  simp only [Finset.compl_univ, Finset.prod_empty, one_smul, Finset.card_univ,
    Fintype.card_fin] at h
  convert h using 3
  ext m; simp [congrOnCoords]

end Proj

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
