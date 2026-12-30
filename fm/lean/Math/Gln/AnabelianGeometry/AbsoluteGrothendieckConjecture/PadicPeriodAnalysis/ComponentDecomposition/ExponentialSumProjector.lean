import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ProjectorNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteDifferences.PeriodicDivisibility

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Polynomial Finset

section

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {Φ : Type*} [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ]

theorem norm_sum_filter_dvd_sub_le_prime_mul
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (p : ℕ) (hp : p.Prime) (hpn : ‖(p : C)‖ = (p : ℝ)⁻¹) (k : ℕ) (c : C) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hcq : (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k))
    {ι : Type*} (S : Finset ι) (e : ι → ℤ) (ψ : ι → Φ) (M : ℝ)
    (hM : ∀ y : C, ‖y - 1‖ ≤ ‖c‖ → ‖∑ x ∈ S, ψ x * algebraMap C Φ (y ^ e x)‖ ≤ M) (a : ℤ) :
    ‖∑ x ∈ S with ((p ^ k : ℕ) : ℤ) ∣ e x - a, ψ x‖ ≤ p * M := by
  classical
  set q := p ^ k with hqdef
  have hq : 0 < q := pow_pos hp.pos k
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp [hr.le]))
  set N : ℕ := ∑ x ∈ S, (e x).natAbs with hN
  have hNge : ∀ x ∈ S, 0 ≤ e x + N := by
    intro x hx
    have h1 : (e x).natAbs ≤ N := Finset.single_le_sum (f := fun x => (e x).natAbs)
      (fun _ _ => Nat.zero_le _) hx
    have h2 : -e x ≤ ((e x).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs (e x)
    have h3 : ((e x).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
    linarith
  set n : ι → ℕ := fun x => (e x + N).toNat with hn
  have hncast : ∀ x ∈ S, ((n x : ℕ) : ℤ) = e x + N := fun x hx => Int.toNat_of_nonneg (hNge x hx)
  set Pol : Φ[X] := ∑ x ∈ S, Polynomial.C (ψ x) * (X + 1) ^ (n x) with hPol
  have hval : ∀ z : C, ‖z‖ ≤ ‖c‖ → ‖Pol.eval (algebraMap C Φ z)‖ ≤ M := by
    intro z hz
    have hz1 : ‖z + 1‖ = 1 := by
      have hne : ‖z‖ ≠ ‖(1 : C)‖ := by rw [norm_one]; exact (hz.trans_lt hc1).ne
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one]
      exact max_eq_right (hz.trans hc1.le)
    have hz0 : z + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
    have heval : Pol.eval (algebraMap C Φ z) =
        algebraMap C Φ ((z + 1) ^ N) * ∑ x ∈ S, ψ x * algebraMap C Φ ((z + 1) ^ e x) := by
      rw [hPol, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
      have : (z + 1) ^ (n x) = (z + 1) ^ N * (z + 1) ^ e x := by
        rw [← zpow_natCast, hncast x hx, zpow_add₀ hz0, zpow_natCast, mul_comm]
      rw [← map_one (algebraMap C Φ), ← map_add, ← map_pow, this, map_mul]
      ring
    rw [heval, norm_mul, norm_algebraMap', norm_pow, hz1, one_pow, one_mul]
    exact hM (z + 1) (by simpa using hz)
  have hcoef : ∀ j, ‖Pol.coeff j‖ * ‖c‖ ^ j ≤ M := norm_coeff_mul_pow_le_of_eval_le hres Pol c hc M hval
  have hPc : ∀ j, Pol.coeff j = ∑ x ∈ S, ψ x * ((n x).choose j : Φ) := by
    intro j
    rw [hPol, finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_C_mul, coeff_X_add_one_pow]
  set δ : ℤ → ℤ := fun t => if (q : ℤ) ∣ t - (a + N) then 1 else 0 with hδ
  set cc : ℕ → ℤ := fun j => (fwdDiff (1 : ℤ))^[j] δ 0 with hcc
  set B : ℕ := ∑ x ∈ S, n x with hB
  have hnB : ∀ x ∈ S, n x ≤ B := fun x hx =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hx
  have hmahler : ∀ x ∈ S, (δ (n x) : Φ) = ∑ j ∈ range (B + 1), ((n x).choose j : Φ) * (cc j : Φ) := by
    intro x hx
    have h := shift_eq_sum_fwdDiff_iter (1 : ℤ) δ (n x) 0
    simp only [zero_add, nsmul_eq_mul, mul_one] at h
    have h2 : (δ (n x) : Φ) = ∑ j ∈ range (n x + 1), ((n x).choose j : Φ) * (cc j : Φ) := by
      rw [h]; push_cast; rfl
    rw [h2]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := hnB x hx; omega)) ?_
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hclass : ∑ x ∈ S with (q : ℤ) ∣ e x - a, ψ x =
      ∑ j ∈ range (B + 1), (cc j : Φ) * Pol.coeff j := by
    rw [Finset.sum_filter]
    have : ∀ x ∈ S, (if (q : ℤ) ∣ e x - a then ψ x else 0) = ψ x * (δ (n x) : Φ) := by
      intro x hx
      have hiff : ((q : ℤ) ∣ (n x : ℤ) - (a + N)) ↔ (q : ℤ) ∣ e x - a := by
        rw [hncast x hx]; ring_nf
      simp only [hδ, hiff]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this]
    simp_rw [hPc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hmahler x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hqdef] at hclass
  rw [hclass]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hp0.le hM0) ?_
  intro j _
  obtain ⟨t, ht⟩ : (p : ℤ) ^ (j / q) ∣ cc j := by
    refine AbsoluteGrothendieck.key_pow_div_dvd_fwdDiff_iterate_of_periodic (p : ℤ) q hq ?_ δ ?_ j 0
    · intro i hi hiq
      exact Nat.cast_dvd_cast (hp.dvd_choose_pow hi.ne' hiq.ne)
    · intro x
      have : x + (q : ℤ) - (a + N) = (x - (a + N)) + (q : ℤ) := by ring
      simp only [hδ, this, dvd_add_self_right]
  have hpΦ : ‖(p : Φ)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap C Φ), norm_algebraMap', hpn]
  have hcj : ‖(cc j : Φ)‖ ≤ ((p : ℝ) ^ (j / q))⁻¹ := by
    rw [ht]; push_cast
    rw [norm_mul, norm_pow, hpΦ, inv_pow]
    calc ((p : ℝ) ^ (j / q))⁻¹ * ‖(t : Φ)‖ ≤ ((p : ℝ) ^ (j / q))⁻¹ * 1 := by
          gcongr; exact IsUltrametricDist.norm_intCast_le_one Φ t
      _ = _ := mul_one _
  have hD : ‖Pol.coeff j‖ ≤ M / ‖c‖ ^ j := by
    rw [le_div_iff₀ (pow_pos hr j)]; exact hcoef j
  have hs1 : 1 ≤ ‖c‖⁻¹ := by rw [le_inv_comm₀ one_pos hr, inv_one]; exact hc1.le
  have hsq : ‖c‖⁻¹ ^ q ≤ p := by
    rw [inv_pow]; rw [inv_le_comm₀ (pow_pos hr _) hp0]; exact hcq
  have hsj := pow_le_pow_one_add_div hq hs1 hsq j
  rw [norm_mul]
  calc ‖(cc j : Φ)‖ * ‖Pol.coeff j‖ ≤ ((p : ℝ) ^ (j / q))⁻¹ * (M / ‖c‖ ^ j) :=
        mul_le_mul hcj hD (norm_nonneg _) (inv_nonneg.mpr (pow_pos hp0 _).le)
    _ = ((p : ℝ) ^ (j / q))⁻¹ * ‖c‖⁻¹ ^ j * M := by rw [inv_pow]; ring
    _ ≤ ((p : ℝ) ^ (j / q))⁻¹ * (p : ℝ) ^ (1 + j / q) * M := by gcongr
    _ = p * M := by
        rw [pow_add, pow_one]; field_simp

end

section Multi

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {Φ : Type*} [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ]

def congrOnCoords (q : ℕ) {g : ℕ} (a : Fin g → ℤ) (U : Finset (Fin g)) (m : Fin g → ℤ) : Prop :=
  ∀ i ∈ U, (q : ℤ) ∣ m i - a i

open Classical in
theorem norm_sum_filter_congrOnCoords_le
    (hres : ∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖)
    (p : ℕ) (hp : p.Prime) (hpn : ‖(p : C)‖ = (p : ℝ)⁻¹) (k : ℕ) (c : C) (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) (hcq : (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k)) {g : ℕ}
    (S : Finset (Fin g → ℤ)) (φ : (Fin g → ℤ) → Φ) (M : ℝ)
    (hM : ∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
      ‖∑ m ∈ S, φ m * algebraMap C Φ (∏ i, Y i ^ m i)‖ ≤ M) (a : Fin g → ℤ) :
    ∀ U : Finset (Fin g), ∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
      ‖∑ m ∈ S with congrOnCoords (p ^ k) a U m, φ m * algebraMap C Φ (∏ i ∈ Uᶜ, Y i ^ m i)‖
        ≤ (p : ℝ) ^ U.card * M := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro Y hY
    have hf : (S.filter fun m => congrOnCoords (p ^ k) a ∅ m) = S := by
      apply Finset.filter_true_of_mem; intro m _ i hi; simp at hi
    simpa [hf] using hM Y hY
  | insert j U hj ih =>
    intro Y hY
    have h1 := norm_sum_filter_dvd_sub_le_prime_mul hres p hp hpn k c hc hc1 hcq
      (S.filter fun m => congrOnCoords (p ^ k) a U m) (fun m => m j)
      (fun m => φ m * algebraMap C Φ (∏ i ∈ (insert j U)ᶜ, Y i ^ m i)) ((p : ℝ) ^ U.card * M)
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
        rw [← Finset.mul_prod_erase Uᶜ _ hjU, Finset.compl_insert]
        rw [Function.update_self, mul_assoc, ← map_mul, mul_comm (y ^ m j)]
        congr 3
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

theorem classProjectorBound_thm : classProjectorBound := by
  classical
  intro C _ _ Φ _ _ _ hres p hp hpn k g c hc hc1 hcq S φ M hM a
  have h := norm_sum_filter_congrOnCoords_le hres p hp hpn k c hc hc1 hcq S φ M hM a Finset.univ (fun _ => 1)
    (by intro i; simp [(norm_nonneg c)])
  simp only [Finset.compl_univ, Finset.prod_empty, map_one, mul_one, Finset.card_univ,
    Fintype.card_fin] at h
  convert h using 3
  ext m; simp [congrOnCoords]

end Multi

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
