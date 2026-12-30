import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Polynomial PowerSeries
open PowerSeries

namespace ArtinAllFieldsProofs.ArcExistence

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_coeff_mul_le_geometric {f g : K⟦X⟧} {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (n : ℕ)
    (hf : ∀ i ≤ n, ‖coeff i f‖ ≤ A * a ^ i) (hg : ∀ i ≤ n, ‖coeff i g‖ ≤ B * a ^ i) :
    ∀ i ≤ n, ‖coeff i (f * g)‖ ≤ A * B * a ^ i := by
  intro i hi
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro x hx
  have hx' : x.1 + x.2 = i := by simpa using hx
  rw [norm_mul]
  have h1 := hf x.1 (by omega)
  have h2 := hg x.2 (by omega)
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ (A * a ^ x.1) * (B * a ^ x.2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = A * B * a ^ i := by rw [← hx', pow_add]; ring

theorem norm_coeff_pow_le_geometric {f : K⟦X⟧} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (n : ℕ)
    (hf : ∀ i ≤ n, ‖coeff i f‖ ≤ A * a ^ i) (k : ℕ) :
    ∀ i ≤ n, ‖coeff i (f ^ k)‖ ≤ A ^ k * a ^ i := by
  induction k with
  | zero =>
    intro i hi
    rw [pow_zero, pow_zero, one_mul, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp only [norm_zero]; positivity
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le_geometric (by positivity) hA ha n ih hf i hi

def pcS : Subring K⟦X⟧ where
  carrier := {f | ∃ M L : ℝ, 1 ≤ M ∧ 1 ≤ L ∧ ∀ n, ‖coeff n f‖ ≤ M * L ^ n}
  mul_mem' := by
    rintro f g ⟨M1, L1, hM1, hL1, h1⟩ ⟨M2, L2, hM2, hL2, h2⟩
    refine ⟨M1 * M2, max L1 L2, one_le_mul_of_one_le_of_one_le hM1 hM2, le_max_of_le_left hL1, fun n => ?_⟩
    refine norm_coeff_mul_le_geometric (by positivity) (by positivity) (by positivity) n (fun i _ => ?_) (fun i _ => ?_) n le_rfl
    · exact (h1 i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) i) (by positivity))
    · exact (h2 i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) i) (by positivity))
  one_mem' := ⟨1, 1, le_rfl, le_rfl, fun n => by
    rw [coeff_one]; split_ifs <;> simp⟩
  add_mem' := by
    rintro f g ⟨M1, L1, hM1, hL1, h1⟩ ⟨M2, L2, hM2, hL2, h2⟩
    refine ⟨max M1 M2, max L1 L2, le_max_of_le_left hM1, le_max_of_le_left hL1, fun n => ?_⟩
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (h1 n).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n) (by positivity) (by positivity))
    · exact (h2 n).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) (by positivity) (by positivity))
  zero_mem' := ⟨1, 1, le_rfl, le_rfl, fun n => by simp⟩
  neg_mem' := by
    rintro f ⟨M, L, hM, hL, h⟩
    exact ⟨M, L, hM, hL, fun n => by rw [map_neg, norm_neg]; exact h n⟩

theorem mem_convergentSubring_iff {f : K⟦X⟧} : f ∈ (pcS : Subring K⟦X⟧) ↔ ∃ M L : ℝ, 1 ≤ M ∧ 1 ≤ L ∧ ∀ n, ‖coeff n f‖ ≤ M * L ^ n :=
  Iff.rfl

theorem mem_geomGrowth_of_norm_coeff_le_one (f : K⟦X⟧) (h : ∀ n, ‖coeff n f‖ ≤ 1) : f ∈ (pcS : Subring K⟦X⟧) :=
  ⟨1, 1, le_rfl, le_rfl, fun n => by simpa using h n⟩

theorem C_mem_geomGrowth (c : K) : PowerSeries.C c ∈ (pcS : Subring K⟦X⟧) := by
  refine ⟨max 1 ‖c‖, 1, le_max_left _ _, le_rfl, fun n => ?_⟩
  rw [coeff_C]
  split_ifs
  · simp
  · simp

theorem X_mem_geomGrowth : (X : K⟦X⟧) ∈ (pcS : Subring K⟦X⟧) := by
  refine ⟨1, 1, le_rfl, le_rfl, fun n => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem trunc_mem_geomGrowth (f : K⟦X⟧) (m : ℕ) : ((trunc m f : K[X]) : K⟦X⟧) ∈ (pcS : Subring K⟦X⟧) := by
  refine ⟨1 + ∑ i ∈ Finset.range m, ‖coeff i f‖, 1, ?_, le_rfl, fun n => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range m, ‖coeff i f‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  · rw [Polynomial.coeff_coe, coeff_trunc, one_pow, mul_one]
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, ‖coeff i f‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    split_ifs with h
    · have := Finset.single_le_sum (f := fun i => ‖coeff i f‖) (fun i _ => norm_nonneg _)
        (Finset.mem_range.mpr h)
      linarith
    · simp only [norm_zero]; linarith

theorem mem_geomGrowth_of_X_pow_mul (j : ℕ) (f : K⟦X⟧) (h : X ^ j * f ∈ (pcS : Subring K⟦X⟧)) :
    f ∈ (pcS : Subring K⟦X⟧) := by
  obtain ⟨M, L, hM, hL, hb⟩ := h
  refine ⟨M * L ^ j, L, one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hL), hL, fun n => ?_⟩
  have := hb (n + j)
  rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel] at this
  calc ‖coeff n f‖ ≤ M * L ^ (n + j) := this
    _ = M * L ^ j * L ^ n := by rw [pow_add]; ring

theorem exists_uniform_geometric_bound {ι : Type} (s : Finset ι) (g : ι → K⟦X⟧) (hg : ∀ i ∈ s, g i ∈ (pcS : Subring K⟦X⟧)) :
    ∃ M L : ℝ, 1 ≤ M ∧ 1 ≤ L ∧ ∀ i ∈ s, ∀ n, ‖coeff n (g i)‖ ≤ M * L ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, le_rfl, le_rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨M1, L1, hM1, hL1, h1⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    obtain ⟨M2, L2, hM2, hL2, h2⟩ := hg a (Finset.mem_insert_self a s)
    refine ⟨max M1 M2, max L1 L2, le_max_of_le_left hM1, le_max_of_le_left hL1, fun i hi n => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (h2 n).trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) (by positivity) (by positivity))
    · exact (h1 i hi n).trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (le_max_left _ _) n) (by positivity) (by positivity))


theorem mem_geomGrowth_of_fixedPoint (u a : K⟦X⟧) (N k : ℕ) (b : ℕ → K⟦X⟧) (ha : a ∈ (pcS : Subring K⟦X⟧))
    (hb : ∀ i, b i ∈ (pcS : Subring K⟦X⟧))
    (hu : u = a + X * ∑ i ∈ Finset.range N, b i * u ^ (i + k)) : u ∈ (pcS : Subring K⟦X⟧) := by
  classical
  obtain ⟨M1, L1, hM1, hL1, h1⟩ := exists_uniform_geometric_bound (Finset.range N) b (fun i _ => hb i)
  obtain ⟨M2, L2, hM2, hL2, h2⟩ := ha
  obtain ⟨M, hMdef⟩ : ∃ M, M = max M1 M2 := ⟨_, rfl⟩
  obtain ⟨L0, hyp198⟩ : ∃ L0, L0 = max L1 L2 := ⟨_, rfl⟩
  have hM : 1 ≤ M := hMdef ▸ le_max_of_le_left hM1
  have hL0 : 1 ≤ L0 := hyp198 ▸ le_max_of_le_left hL1
  obtain ⟨L, hLdef⟩ : ∃ L, L = L0 * M ^ (N + k + 1) := ⟨_, rfl⟩
  have hML : 1 ≤ M ^ (N + k + 1) := one_le_pow₀ hM
  have hL : 1 ≤ L := hLdef ▸ one_le_mul_of_one_le_of_one_le hL0 hML
  have hL0L : L0 ≤ L := hLdef ▸ le_mul_of_one_le_right (by positivity) hML
  have hbB : ∀ i ∈ Finset.range N, ∀ n, ‖coeff n (b i)‖ ≤ M * L ^ n := fun i hi n =>
    (h1 i hi n).trans (mul_le_mul (hMdef ▸ le_max_left _ _)
      (pow_le_pow_left₀ (by positivity) ((hyp198 ▸ le_max_left _ _ : L1 ≤ L0).trans hL0L) n) (by positivity) (by positivity))
  have haB : ∀ n, ‖coeff n a‖ ≤ M * L ^ n := fun n =>
    (h2 n).trans (mul_le_mul (hMdef ▸ le_max_right _ _)
      (pow_le_pow_left₀ (by positivity) ((hyp198 ▸ le_max_right _ _ : L2 ≤ L0).trans hL0L) n) (by positivity) (by positivity))
  have hstep : M ^ (N + k + 1) ≤ M * L := by
    calc M ^ (N + k + 1) = 1 * 1 * M ^ (N + k + 1) := by ring
      _ ≤ M * L0 * M ^ (N + k + 1) := by gcongr
      _ = M * L := by rw [hLdef]; ring
  have key : ∀ n, ∀ j ≤ n, ‖coeff j u‖ ≤ M * L ^ j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [hu, map_add, coeff_zero_X_mul, add_zero]
      exact haB 0
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact ih j (by omega)
      obtain rfl : j = n + 1 := by omega
      rw [hu, map_add, coeff_succ_X_mul, map_sum]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (haB _) ?_)
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      have hi' : i < N := Finset.mem_range.mp hi
      have hp := norm_coeff_mul_le_geometric (by positivity) (by positivity) (by positivity) n
        (fun j _ => hbB i hi j) (norm_coeff_pow_le_geometric (by positivity) (by positivity) n ih (i + k)) n le_rfl
      refine hp.trans ?_
      calc M * M ^ (i + k) * L ^ n ≤ M ^ (N + k + 1) * L ^ n := by
            rw [← pow_succ']
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) (by positivity)
        _ ≤ (M * L) * L ^ n := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = M * L ^ (n + 1) := by ring
  exact ⟨M, L, hM, hL, fun n => key n n le_rfl⟩

theorem exists_inv_mem_geomGrowth (w : K⟦X⟧) (hw : w ∈ (pcS : Subring K⟦X⟧)) (h0 : constantCoeff w ≠ 0) :
    ∃ v ∈ (pcS : Subring K⟦X⟧), v * w = 1 := by
  have hX : X ∣ w - PowerSeries.C (constantCoeff w) := by
    rw [X_dvd_iff]; simp
  obtain ⟨w1, hw1⟩ := hX
  have hw1S : w1 ∈ (pcS : Subring K⟦X⟧) :=
    mem_geomGrowth_of_X_pow_mul 1 w1 (by rw [pow_one, ← hw1]; exact sub_mem hw (C_mem_geomGrowth _))
  have hinv : w⁻¹ * w = 1 := PowerSeries.inv_mul_cancel w h0
  refine ⟨w⁻¹, ?_, hinv⟩
  apply mem_geomGrowth_of_fixedPoint w⁻¹ (PowerSeries.C (constantCoeff w)⁻¹) 1 1 (fun _ => -(PowerSeries.C (constantCoeff w)⁻¹ * w1))
    (C_mem_geomGrowth _) (fun _ => neg_mem (mul_mem (C_mem_geomGrowth _) hw1S))
  simp only [Finset.sum_range_one, zero_add, pow_one]
  have hc : PowerSeries.C (constantCoeff w)⁻¹ * PowerSeries.C (constantCoeff w) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have hw' : w = PowerSeries.C (constantCoeff w) + X * w1 := by rw [← hw1]; ring
  linear_combination (PowerSeries.C (constantCoeff w)⁻¹) * hinv - w⁻¹ * hc - (PowerSeries.C (constantCoeff w)⁻¹ * w⁻¹) * hw'

theorem coe_eval_geomGrowth (P : (pcS : Subring K⟦X⟧)[X]) (r : (pcS : Subring K⟦X⟧)) :
    ((P.eval r : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = (P.map (pcS : Subring K⟦X⟧).subtype).eval (r : K⟦X⟧) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (pcS : Subring K⟦X⟧).subtype r).symm

theorem mem_geomGrowth_of_simple_root (y : K⟦X⟧) (Q : (pcS : Subring K⟦X⟧)[X])
    (hy : (Q.map (pcS : Subring K⟦X⟧).subtype).eval y = 0)
    (hd : (Q.map (pcS : Subring K⟦X⟧).subtype).derivative.eval y ≠ 0) : y ∈ (pcS : Subring K⟦X⟧) := by
  classical
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = (Q.map (pcS : Subring K⟦X⟧).subtype).derivative.eval y := ⟨_, rfl⟩
  have hex : ∃ n, coeff n F1 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hd (hF1 ▸ PowerSeries.ext fun n => by simpa using h n)
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hdvd : X ^ m ∣ F1 := X_pow_dvd_iff.mpr fun i hi => by
    by_contra h
    exact Nat.find_min hex (hm ▸ hi) h
  obtain ⟨w', hw'⟩ := hdvd
  have hw'0 : constantCoeff w' ≠ 0 := by
    have := Nat.find_spec hex
    rw [← hm, hw', coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at this
    exact this
  obtain ⟨y0, hyp523⟩ : ∃ y0 : K⟦X⟧, y0 = ((trunc (m + 1) y : K[X]) : K⟦X⟧) := ⟨_, rfl⟩
  have hy0 : y0 ∈ (pcS : Subring K⟦X⟧) := hyp523 ▸ trunc_mem_geomGrowth y (m + 1)
  have hdv : X ^ (m + 1) ∣ y - y0 := X_pow_dvd_iff.mpr fun i hi => by
    rw [map_sub, hyp523, coeff_coe_trunc_of_lt hi, sub_self]
  obtain ⟨u, hu⟩ := hdv
  have hyu : y = y0 + X ^ (m + 1) * u := by rw [← hu]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = Polynomial.taylor (⟨y0, hy0⟩ : (pcS : Subring K⟦X⟧)) Q := ⟨_, rfl⟩
  have hTexp : T = Polynomial.C (T.coeff 0) + Polynomial.C (T.coeff 1) * Polynomial.X
      + Polynomial.X ^ 2 * T.divX.divX := by
    have e1 := Polynomial.divX_mul_X_add T
    have e2 := Polynomial.divX_mul_X_add T.divX
    rw [Polynomial.coeff_divX, zero_add] at e2
    linear_combination (-1 : (pcS : Subring K⟦X⟧)[X]) * e1 + (-Polynomial.X) * e2
  have hTev : ∀ z, (T.map (pcS : Subring K⟦X⟧).subtype).eval z = (Q.map (pcS : Subring K⟦X⟧).subtype).eval (z + y0) := by
    intro z
    rw [hT, Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.eval_comp]
    simp
  have ht1 : ((T.coeff 1 : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = (Q.map (pcS : Subring K⟦X⟧).subtype).derivative.eval y0 := by
    rw [hT, Polynomial.taylor_coeff_one, coe_eval_geomGrowth, Polynomial.derivative_map]
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub y y0 (Q.map (pcS : Subring K⟦X⟧).subtype).derivative
  obtain ⟨w, hwdef⟩ : ∃ w, w = w' - X * u * q := ⟨_, rfl⟩
  have ht1w : ((T.coeff 1 : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = X ^ m * w := by
    rw [ht1, hwdef]
    rw [← hF1, hu, hw'] at hq
    linear_combination -hq
  have hw0 : constantCoeff w ≠ 0 := by
    rw [hwdef]; simpa using hw'0
  have hwS : w ∈ (pcS : Subring K⟦X⟧) := mem_geomGrowth_of_X_pow_mul m w (ht1w ▸ (T.coeff 1).2)
  obtain ⟨winv, hwinvS, hwinv⟩ := exists_inv_mem_geomGrowth w hwS hw0
  obtain ⟨z, hz⟩ : ∃ z, z = X ^ (m + 1) * u := ⟨_, rfl⟩
  obtain ⟨vz, hvzdef⟩ : ∃ vz, vz = (T.divX.divX.map (pcS : Subring K⟦X⟧).subtype).eval z := ⟨_, rfl⟩
  have h0 : ((T.coeff 0 : (pcS : Subring K⟦X⟧)) : K⟦X⟧) + ((T.coeff 1 : (pcS : Subring K⟦X⟧)) : K⟦X⟧) * z + z ^ 2 * vz = 0 := by
    have := hTev z
    rw [hz, add_comm (X ^ (m + 1) * u) y0, ← hyu, hy] at this
    rw [← this, hvzdef, hz]
    conv_rhs => rw [hTexp]
    simp
  obtain ⟨h, hhdef⟩ : ∃ h, h = -(w * u + X * u ^ 2 * vz) := ⟨_, rfl⟩
  have ht0 : ((T.coeff 0 : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = X ^ (2 * m + 1) * h := by
    rw [ht1w, hz] at h0
    rw [hhdef]
    linear_combination h0
  have hhS : h ∈ (pcS : Subring K⟦X⟧) := mem_geomGrowth_of_X_pow_mul (2 * m + 1) h (ht0 ▸ (T.coeff 0).2)
  have hvz : vz = ∑ i ∈ Finset.range (T.divX.divX.natDegree + 1),
      ((T.divX.divX.coeff i : (pcS : Subring K⟦X⟧)) : K⟦X⟧) * z ^ i := by
    rw [hvzdef, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  have huS : u ∈ (pcS : Subring K⟦X⟧) := by
    apply mem_geomGrowth_of_fixedPoint u (-winv * h) (T.divX.divX.natDegree + 1) 2
      (fun i => -winv * ((T.divX.divX.coeff i : (pcS : Subring K⟦X⟧)) : K⟦X⟧) * (X ^ (m + 1)) ^ i)
      (mul_mem (neg_mem hwinvS) hhS)
      (fun i => mul_mem (mul_mem (neg_mem hwinvS) (T.divX.divX.coeff i).2) (pow_mem (pow_mem X_mem_geomGrowth _) _))
    have hsum : ∑ i ∈ Finset.range (T.divX.divX.natDegree + 1),
        (-winv * ((T.divX.divX.coeff i : (pcS : Subring K⟦X⟧)) : K⟦X⟧) * (X ^ (m + 1)) ^ i) * u ^ (i + 2)
        = -winv * u ^ 2 * vz := by
      rw [hvz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hz, mul_pow]; ring
    rw [hsum]
    linear_combination (-u) * hwinv + winv * hhdef
  rw [hyu]
  exact add_mem hy0 (mul_mem (pow_mem X_mem_geomGrowth _) huS)

theorem mem_geomGrowth_of_monic_root [CharZero K] (y : K⟦X⟧) : ∀ (d : ℕ) (Q : (pcS : Subring K⟦X⟧)[X]), Q.natDegree = d → Q.Monic →
    (Q.map (pcS : Subring K⟦X⟧).subtype).eval y = 0 → y ∈ (pcS : Subring K⟦X⟧) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro Q hQd hQ hy
  by_cases hd : (Q.map (pcS : Subring K⟦X⟧).subtype).derivative.eval y = 0
  · rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ hQd
      subst this
      simp at hy
    · let ι : (pcS : Subring K⟦X⟧) := ⟨PowerSeries.C ((d : K)⁻¹), C_mem_geomGrowth _⟩
      have hdeg : (Polynomial.C ι * Polynomial.derivative Q).natDegree ≤ d - 1 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [← hQd]; exact Polynomial.natDegree_derivative_le Q
      have hc1 : Q.coeff d = 1 := hQd ▸ Polynomial.Monic.coeff_natDegree hQ
      have hcast : ((d - 1 : ℕ) : (pcS : Subring K⟦X⟧)) + 1 = (d : (pcS : Subring K⟦X⟧)) := by
        rw [← Nat.cast_succ]; congr 1; omega
      have hcoef : (Polynomial.C ι * Polynomial.derivative Q).coeff (d - 1) = 1 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, hc1, one_mul, hcast]
        apply Subtype.ext
        show PowerSeries.C ((d : K)⁻¹) * ((d : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = 1
        have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show ((d : (pcS : Subring K⟦X⟧)) : K⟦X⟧) = PowerSeries.C (d : K) by simp, ← map_mul,
          inv_mul_cancel₀ hd0, map_one]
      have hQ2 : (Polynomial.C ι * Polynomial.derivative Q).Monic :=
        Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoef
      apply ih _ (by omega) _ rfl hQ2
      rw [Polynomial.derivative_map] at hd
      simp [Polynomial.map_mul, hd]
  · exact mem_geomGrowth_of_simple_root y Q hy hd

theorem norm_root_le_one_of_monic (z : K) (P : K[X]) (hP : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) (hz : P.eval z = 0) :
    ‖z‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hd : P.natDegree ≠ 0 := by
    intro h0
    have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP h0
    subst this
    simp at hz
  rw [Polynomial.Monic.as_sum hP] at hz
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at hz
  have hb : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ ≤ ‖z‖ ^ (P.natDegree - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ P.natDegree - 1 := by
      have := Finset.mem_range.mp hi
      omega
    calc ‖P.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ (P.natDegree - 1) :=
          mul_le_mul (hc i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = _ := one_mul _
  have heq : z ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i :=
    eq_neg_of_add_eq_zero_left hz
  have h1 : ‖z‖ ^ P.natDegree ≤ ‖z‖ ^ (P.natDegree - 1) := by
    rw [← norm_pow, heq, norm_neg]; exact hb
  have h2 : ‖z‖ ^ (P.natDegree - 1) < ‖z‖ ^ P.natDegree := pow_lt_pow_right₀ hlt (by omega)
  linarith

def pcGood (θ : ℝ) (f : K⟦X⟧) : Prop := ∀ n, ‖coeff n f‖ ≤ 1 ∧ (1 ≤ n → ‖coeff n f‖ ≤ θ)

omit [IsUltrametricDist K] in
theorem coeffBound_zero {θ : ℝ} (hθ : 0 ≤ θ) : pcGood θ (0 : K⟦X⟧) := fun n => by simp [hθ]

theorem coeffBound_add {θ : ℝ} {f g : K⟦X⟧} (hf : pcGood θ f) (hg : pcGood θ g) : pcGood θ (f + g) := by
  intro n
  rw [map_add]
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf n).1 (hg n).1), fun hn => ?_⟩
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hf n).2 hn) ((hg n).2 hn))

theorem coeffBound_mul {θ : ℝ} (hθ : 0 ≤ θ) {f g : K⟦X⟧} (hf : pcGood θ f) (hg : pcGood θ g) :
    pcGood θ (f * g) := by
  intro n
  rw [coeff_mul]
  constructor
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro x _
    rw [norm_mul]
    calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ 1 * 1 :=
          mul_le_mul (hf _).1 (hg _).1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro hn
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hθ
    intro x hx
    have hx' : x.1 + x.2 = n := by simpa using hx
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ 1 * θ :=
            mul_le_mul (hf _).1 ((hg _).2 (by omega)) (norm_nonneg _) zero_le_one
        _ = θ := one_mul θ
    · calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ θ * 1 :=
            mul_le_mul ((hf _).2 h0) (hg _).1 (norm_nonneg _) hθ
        _ = θ := mul_one θ

theorem exists_bound_lt_one_of_finite {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, f i < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i ∈ s, f i ≤ ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨ρ, h0, h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨max ρ (f a), le_max_of_le_left h0, max_lt h1 (hf a (Finset.mem_insert_self a s)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_max_right _ _
    · exact (h2 i hi).trans (le_max_left _ _)

end ArtinAllFieldsProofs.ArcExistence
