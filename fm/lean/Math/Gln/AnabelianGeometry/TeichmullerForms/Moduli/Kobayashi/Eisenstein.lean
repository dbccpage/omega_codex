import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.BoundedFunctionals

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Eisenstein
open PowerSeries Finset Algebra
open scoped Polynomial

section recursion
variable {k : Type} [Field k] [CharZero k] {y : k⟦X⟧}

theorem exists_simple_root (hy : IsAlgebraic k[X] y) :
    ∃ P : k[X][X], P.aeval y = 0 ∧ P.derivative.aeval y ≠ 0 := by
  obtain ⟨P, ⟨h0, hP⟩, h⟩ := Polynomial.degree_lt_wf.has_min {P : k[X][X] | P ≠ 0 ∧ P.aeval y = 0} hy
  refine ⟨P, hP, fun h' => h _ ⟨fun hd => h0 ?_, h'⟩ (Polynomial.degree_derivative_lt h0)⟩
  rw [Polynomial.eq_C_of_derivative_eq_zero hd] at hP ⊢
  simpa [algebraMap_apply'] using hP

theorem exists_tail (hy : IsAlgebraic k[X] y) :
    ∃ z : k⟦X⟧, ∀ B : Subalgebra k[X] k⟦X⟧, z ∈ B → y ∈ B ∧ ∃ w ∈ B, z = X * w := by
  have alg (p : k[X]) : algebraMap k[X] k⟦X⟧ p = p := by simp [algebraMap_apply']
  have dvd (p : k[X]) (n : ℕ) (h : X ^ n ∣ (p : k⟦X⟧)) : ∃ q : k[X], (p : k⟦X⟧) = X ^ n * (q : k⟦X⟧) := by
    obtain ⟨q, rfl⟩ : Polynomial.X ^ n ∣ p := by simpa [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff] using h
    exact ⟨q, by simp⟩
  obtain ⟨P, hP, hP'⟩ := exists_simple_root hy
  obtain ⟨e, u, U, hu, hU⟩ : ∃ (e : ℕ) (u : k) (U : k⟦X⟧), u ≠ 0 ∧ P.derivative.aeval y = X ^ e * (X * U + C u) :=
    ⟨_, _, _, mt constantCoeff_divXPowOrder_eq_zero_iff.1 hP',
      X_pow_order_mul_divXPowOrder.symm.trans (congrArg _ (eq_X_mul_shift_add_const _))⟩
  obtain ⟨p, z, hz⟩ : ∃ (p : k[X]) (z : k⟦X⟧), y = (p : k⟦X⟧) + X ^ (e + 1) * (X * z) :=
    ⟨_, _, by rw [← mul_assoc, ← pow_succ]; exact (eq_X_pow_mul_shift_add_trunc (e + 2) y).trans (add_comm ..)⟩
  refine ⟨X * z, fun B hB => ?_⟩
  have mem (p : k[X]) : (p : k⟦X⟧) ∈ B := alg p ▸ B.algebraMap_mem p
  have hd : X ^ (e + 1) * (X * z) ∈ B := mul_mem (by simpa using mem (.X ^ (e + 1))) hB
  have taylor (Q : k[X][X]) : ∃ c ∈ B, c * (X ^ (e + 1) * (X * z)) ^ 2 +
      (Q.derivative.eval p).toPowerSeries * (X ^ (e + 1) * (X * z)) + (Q.eval p).toPowerSeries = Q.aeval y := by
    obtain ⟨c, hc⟩ := (Q.map (algebraMap k[X] B)).exists_mul_sq_add_linear_part_eq_eval_add (algebraMap _ B p) ⟨_, hd⟩
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply, Polynomial.eval_map_apply,
      Polynomial.eval_map_algebraMap] at hc
    exact ⟨c, c.2, by simpa [alg, hz, Polynomial.aeval_subalgebra_coe] using congrArg Subtype.val hc⟩
  obtain ⟨c, hc, h⟩ := taylor P
  obtain ⟨c', -, h'⟩ := taylor P.derivative
  obtain ⟨p₁, h₁⟩ := dvd (P.derivative.eval p - .X ^ e * .C u) (e + 1)
    ⟨U - c' * X ^ (e + 1) * (X * z) ^ 2 - (P.derivative.derivative.eval p).toPowerSeries * (X * z), by
      push_cast; linear_combination h' + hU⟩
  push_cast at h₁
  obtain ⟨p₂, h₂⟩ := dvd (P.eval p) (2 * e + 2)
    ⟨-(c * (X * z) ^ 2 + (p₁ : k⟦X⟧) * (X * z) + C u * z), by linear_combination h + hP - X ^ (e + 2) * z * h₁⟩
  have key : C u * z = -(c * (X * z) ^ 2 + (p₁ : k⟦X⟧) * (X * z) + (p₂ : k⟦X⟧)) :=
    X_pow_mul_cancel (k := 2 * e + 2) (by linear_combination h + hP - X ^ (e + 2) * z * h₁ - h₂)
  have : C u * z ∈ B := key ▸ neg_mem (add_mem (add_mem (mul_mem hc (pow_mem hB 2)) (mul_mem (mem _) hB)) (mem _))
  exact ⟨hz ▸ add_mem (mem p) hd, z, by simpa [← mul_assoc, ← map_mul, hu] using mul_mem (mem (.C u⁻¹)) this, rfl⟩

def IsRecursive (Z : Finset k⟦X⟧) : Prop := ∀ z ∈ Z, ∃ w ∈ adjoin k (Z : Set k⟦X⟧), z = X * w

theorem exists_isRecursive {I : Type} [Fintype I] {y : I → k⟦X⟧} (hy : ∀ i, IsAlgebraic k[X] (y i)) :
    ∃ Z : Finset k⟦X⟧, IsRecursive Z ∧ X ∈ Z ∧ ∀ i, y i ∈ adjoin k (Z : Set k⟦X⟧) := by
  classical
  choose z hz using fun i => exists_tail (hy i)
  let Z := insert X (univ.image z)
  have hX : X ∈ adjoin k (Z : Set k⟦X⟧) := subset_adjoin (mem_insert_self ..)
  let B : Subalgebra k[X] k⟦X⟧ := ⟨(adjoin k (Z : Set k⟦X⟧)).toSubsemiring, fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | monomial n a =>
      simpa [algebraMap_apply', monomial_eq_C_mul_X_pow, Algebra.smul_def] using Subalgebra.smul_mem _ (pow_mem hX n) a⟩
  replace hz (i : I) := hz i B (subset_adjoin (R := k) (by simp [Z]))
  exact ⟨Z, (forall_mem_insert ..).2 ⟨⟨1, one_mem _, (mul_one _).symm⟩, forall_mem_image.2 fun i _ => (hz i).2⟩,
    mem_insert_self .., fun i => (hz i).1⟩

end recursion

theorem rescale_C {k : Type} [CommRing k] (a c : k) : rescale a (C c) = C c := by
  ext (_ | n) <;> simp

theorem coeff_succ_rescale_X_mul {k : Type} [CommRing k] (a : k) (w : k⟦X⟧) (n : ℕ) :
    coeff (n + 1) (rescale a (X * w)) = a * coeff n (rescale a w) := by
  rw [coeff_rescale, coeff_rescale, coeff_succ_X_mul]; ring

variable {Z : Finset Qbar⟦X⟧}

theorem IsRecursive.exists_isIntegral (hZ : IsRecursive Z) :
    ∃ a ≠ 0, ∀ n, ∀ z ∈ Z, IsIntegral ℤ (coeff n (rescale a z)) := by
  have H (w) (hw : w ∈ adjoin Qbar (Z : Set Qbar⟦X⟧)) : ∃ N : ℤ, N ≠ 0 ∧ ∀ a n,
      (∀ i < n, ∀ z ∈ Z, IsIntegral ℤ (coeff i (rescale a z))) → ∀ i < n, IsIntegral ℤ (N * coeff i (rescale a w)) := by
    induction hw using adjoin_induction with
    | mem z hz => exact ⟨1, one_ne_zero, fun a n h i hi => by simpa using h i hi z hz⟩
    | algebraMap c =>
      have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
      obtain ⟨N, h0, h⟩ :=
        ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
      exact ⟨N, h0, fun a n _ i _ => by cases i; exacts [by simpa using h, by simpa using isIntegral_zero]⟩
    | add v w _ _ hv hw =>
      obtain ⟨M, hM, hv⟩ := hv
      obtain ⟨N, hN, hw⟩ := hw
      refine ⟨M * N, mul_ne_zero hM hN, fun a n h i hi => ?_⟩
      convert ((hv a n h i hi).zsmul N).add ((hw a n h i hi).zsmul M) using 1
      simp; ring
    | mul v w _ _ hv hw =>
      obtain ⟨M, hM, hv⟩ := hv
      obtain ⟨N, hN, hw⟩ := hw
      refine ⟨M * N, mul_ne_zero hM hN, fun a n h i hi => ?_⟩
      rw [map_mul, coeff_mul, mul_sum]
      refine .sum _ fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [Int.cast_mul, mul_mul_mul_comm]
      exact (hv a n h _ (by omega)).mul (hw a n h _ (by omega))
  choose! w hw hz using hZ
  choose! N h0 hN using fun z hz => H _ (hw z hz)
  refine ⟨(∏ z ∈ Z, N z : ℤ), Int.cast_ne_zero.2 (prod_ne_zero_iff.2 h0), fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih
  intro z h
  rw [hz z h]
  rcases n with _ | n
  · simpa using isIntegral_zero
  obtain ⟨M, hM⟩ := dvd_prod_of_mem N h
  convert (hN z h _ _ ih n n.lt_succ_self).zsmul M using 1
  rw [coeff_succ_rescale_X_mul, hM]
  simp; ring

theorem IsRecursive.exists_norm_le (hZ : IsRecursive Z) :
    ∃ a ≠ 0, ∀ (ι : Qbar →+* ℂ) n, ∀ z ∈ Z, ‖ι (coeff n (rescale a z))‖ ≤ 1 := by
  have H (w) (hw : w ∈ adjoin Qbar (Z : Set Qbar⟦X⟧)) : ∃ N : ℕ, ∀ (ι : Qbar →+* ℂ) a n,
      (∀ z ∈ Z, ∑ i ∈ range n, ‖ι (coeff i (rescale a z))‖ ≤ 1) → ∑ i ∈ range n, ‖ι (coeff i (rescale a w))‖ ≤ N := by
    induction hw using adjoin_induction with
    | mem z hz => exact ⟨1, fun ι a n h => by simpa using h z hz⟩
    | algebraMap c =>
      obtain ⟨N, -, h, -⟩ := Rigidity.exists_bound_at_places c
      exact ⟨⌈N⌉₊, fun ι a n _ => by cases n <;> simp [sum_range_succ', (h ι).trans (Nat.le_ceil N)]⟩
    | add v w _ _ hv hw =>
      obtain ⟨M, hv⟩ := hv
      obtain ⟨N, hw⟩ := hw
      refine ⟨M + N, fun ι a n h => ?_⟩
      grw [Nat.cast_add, ← hv ι a n h, ← hw ι a n h, ← sum_add_distrib]
      simpa only [map_add] using sum_le_sum fun i _ => norm_add_le ..
    | mul v w _ _ hv hw =>
      obtain ⟨M, hv⟩ := hv
      obtain ⟨N, hw⟩ := hw
      refine ⟨M * N, fun ι a n h => ?_⟩
      grw [Nat.cast_mul, ← hv ι a n h, ← hw ι a n h, sum_mul_sum]
      simp only [map_mul, coeff_mul, map_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine (sum_le_sum fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le ..).trans ?_
      rw [sum_range_diag_flip n fun i j => ‖ι (coeff i (rescale a v))‖ * ‖ι (coeff j (rescale a w))‖]
      gcongr
      omega
  choose! w hw hz using hZ
  choose! N hN using fun z hz => H _ (hw z hz)
  obtain ⟨M, h0, hM⟩ : ∃ M > 0, ∀ z ∈ Z, N z ≤ M := ⟨Z.sup N + 1, by omega, fun z h => (le_sup h).trans (by omega)⟩
  refine ⟨(M : Qbar)⁻¹, by simpa using h0.ne', fun ι => ?_⟩
  suffices h : ∀ n, ∀ z ∈ Z, ∑ i ∈ range n, ‖ι (coeff i (rescale (M : Qbar)⁻¹ z))‖ ≤ 1 from fun n z hz =>
    le_trans (by rw [sum_range_succ]; exact le_add_of_nonneg_left (by positivity)) (h (n + 1) z hz)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro z h
    rw [hz z h, sum_range_succ']
    simp only [coeff_succ_rescale_X_mul, ι.map_mul, norm_mul, ← mul_sum]
    grw [hN z h ι _ n ih, hM z h]
    simp [h0.ne']

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi.Eisenstein
