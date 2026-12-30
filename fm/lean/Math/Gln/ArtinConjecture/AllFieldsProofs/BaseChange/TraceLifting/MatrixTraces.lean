import Mathlib

noncomputable section
namespace ArtinAllFieldsProofs.TraceLiftingSteps
open PowerSeries

variable {Ω : Type} [Field Ω] [CharZero Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eq_zero_of_idem_trace_zero (e : Matrix ι ι Ω) (he : e * e = e) (ht : e.trace = 0) : e = 0 := by
  have hid : IsIdempotentElem (Matrix.toLin' e) := by
    show Matrix.toLin' e * Matrix.toLin' e = Matrix.toLin' e
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, he]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem _).2 hid
  have htr := hp.trace
  rw [Matrix.trace_toLin'_eq, ht] at htr
  have h0 : Module.finrank Ω (LinearMap.range (Matrix.toLin' e)) = 0 := by exact_mod_cast htr.symm
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
  exact Matrix.toLin'.map_eq_zero_iff.1 h0

open Polynomial in
theorem isNilpotent_of_trace (B : Matrix ι ι Ω) (c : ι → Ω) (f : (Polynomial Ω))
    (h : ∀ g : (Polynomial Ω), (aeval B g).trace = ∑ i, g.eval (c i)) (hf : ∀ i, f.eval (c i) = 0) :
    ∃ K, 0 < K ∧ aeval B (f ^ K) = 0 := by
  set E := aeval B f with hE
  obtain ⟨r, hq, hr⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd E.charpoly E.charpoly_monic.ne_zero 0
  generalize E.charpoly.rootMultiplicity 0 = j at hq
  simp only [map_zero, sub_zero] at hq hr
  have hr0 : r.coeff 0 ≠ 0 := fun h0 => hr (X_dvd_iff.2 h0)
  let S : (Polynomial Ω) := -(Polynomial.C (r.coeff 0)⁻¹ * (r.divX.comp f))
  have hz : aeval B (f ^ j * r.comp f) = 0 := by
    have : aeval E E.charpoly = 0 := Matrix.aeval_self_charpoly E
    rw [hq, hE, ← aeval_comp] at this
    simpa using this
  have hstep : aeval B (f ^ j) = aeval B (f ^ (j + 1) * S) := by
    have hr' : r.comp f = f * r.divX.comp f + Polynomial.C (r.coeff 0) := by
      have := congrArg (fun z : (Polynomial Ω) => z.comp f) (X_mul_divX_add r)
      simpa [-X_mul_divX_add] using this.symm
    have hc : Polynomial.C (r.coeff 0)⁻¹ * Polynomial.C (r.coeff 0) = (1 : (Polynomial Ω)) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hr0, Polynomial.C_1]
    have : f ^ j - f ^ (j + 1) * S = Polynomial.C (r.coeff 0)⁻¹ * (f ^ j * r.comp f) := by
      rw [hr']
      linear_combination -(f ^ j) * hc
    have h2 := congrArg (aeval B) this
    rw [map_sub, map_mul (aeval B) (Polynomial.C _), hz, mul_zero, sub_eq_zero] at h2
    exact h2
  have hiter : ∀ i, aeval B (f ^ j) = aeval B (f ^ (j + i) * S ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show f ^ (j + (i + 1)) * S ^ (i + 1) = (f ^ (j + 1) * S) * (f ^ i * S ^ i) by ring, map_mul,
        ← hstep, ← map_mul, ih, show f ^ j * (f ^ i * S ^ i) = f ^ (j + i) * S ^ i by ring]
  refine ⟨j + 1, j.succ_pos, ?_⟩
  have hK : aeval B (f ^ (j + 1)) = aeval B (f ^ (j + 1) * (f ^ (j + 1) * S ^ (j + 1))) := by
    rw [show f ^ (j + 1) = f * f ^ j by ring, map_mul, hiter (j + 1), ← map_mul,
      show f * (f ^ (j + (j + 1)) * S ^ (j + 1)) = f * f ^ j * (f * f ^ j * S ^ (j + 1)) by ring]
  have he0 : aeval B (f ^ (j + 1) * S ^ (j + 1)) = 0 := by
    apply eq_zero_of_idem_trace_zero
    · rw [← map_mul, show f ^ (j + 1) * S ^ (j + 1) * (f ^ (j + 1) * S ^ (j + 1)) =
        f ^ (j + 1) * (f ^ (j + 1) * S ^ (j + 1)) * S ^ (j + 1) by ring, map_mul _ _ (S ^ (j + 1)),
        ← hK, ← map_mul]
    · rw [h]
      simp [hf]
  rw [hK, map_mul, he0, mul_zero]

omit [CharZero Ω] [DecidableEq ι] in
theorem map_deriv_mul (A B : Matrix ι ι Ω⟦X⟧) :
    (A * B).map (PowerSeries.derivative (R := Ω)) = A.map (PowerSeries.derivative (R := Ω)) * B + A * B.map (PowerSeries.derivative (R := Ω)) := by
  ext i k : 1
  simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]

omit [CharZero Ω] in
theorem dvd_deriv {u : Ω⟦X⟧} {m : ℕ} (h : X ^ (m + 1) ∣ u) : X ^ m ∣ d⁄dX u := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro j hj
  rw [PowerSeries.coeff_derivative, h (j + 1) (by omega), zero_mul]

theorem coeff_trace_idem (Q : Matrix ι ι Ω⟦X⟧) {m : ℕ} (hm : 0 < m)
    (hQ : ∀ i k, X ^ (m + 1) ∣ (Q * Q - Q) i k) : PowerSeries.coeff m Q.trace = 0 := by
  let π := Ideal.Quotient.mk (Ideal.span {(X : Ω⟦X⟧) ^ m})
  let q := π.mapMatrix Q
  let d := π.mapMatrix (Q.map (PowerSeries.derivative (R := Ω)))
  have hqq : q * q = q := by
    show π.mapMatrix Q * π.mapMatrix Q = π.mapMatrix Q
    rw [← map_mul, ← sub_eq_zero, ← map_sub]
    ext i k
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2
      (dvd_trans (pow_dvd_pow X m.le_succ) (hQ i k)))
  have hd : d * q + q * d = d := by
    show π.mapMatrix (Q.map (PowerSeries.derivative (R := Ω))) * π.mapMatrix Q + π.mapMatrix Q * π.mapMatrix (Q.map (PowerSeries.derivative (R := Ω)))
      = π.mapMatrix (Q.map (PowerSeries.derivative (R := Ω)))
    rw [← map_mul, ← map_mul, ← map_add, ← map_deriv_mul, ← sub_eq_zero, ← map_sub]
    ext i k
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
    simpa using dvd_deriv (hQ i k)
  have h0 : q * d * q = 0 := by
    have := congrArg (fun z => q * z * q) hd
    simp only [mul_add, add_mul, mul_assoc, hqq] at this
    simp only [← mul_assoc, hqq] at this
    exact add_eq_left.1 this
  have ht : d.trace = 0 := by
    have h1 : (q * d).trace = 0 := by
      rw [← hqq, mul_assoc, Matrix.trace_mul_comm, h0, Matrix.trace_zero]
    rw [← hd, Matrix.trace_add, Matrix.trace_mul_comm d q, h1, add_zero]
  have hdvd : X ^ m ∣ d⁄dX Q.trace := by
    refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    rw [← ht]
    simp [d, π, Matrix.trace]
  have := PowerSeries.X_pow_dvd_iff.1 hdvd (m - 1) (by omega)
  rw [PowerSeries.coeff_derivative, mul_eq_zero, Nat.sub_add_cancel hm] at this
  rcases this with h | h
  · exact h
  · exact absurd h (Nat.cast_add_one_ne_zero _)

omit [CharZero Ω] [Fintype ι] [DecidableEq ι] in
theorem dvd_all_mul [Fintype ι] {p q : ℕ} {A B : Matrix ι ι Ω⟦X⟧} (hA : ∀ i k, X ^ p ∣ A i k)
    (hB : ∀ i k, X ^ q ∣ B i k) : ∀ i k, X ^ (p + q) ∣ (A * B) i k := fun i k => by
  rw [Matrix.mul_apply, pow_add]
  exact Finset.dvd_sum fun j _ => mul_dvd_mul (hA i j) (hB j k)

open Polynomial in
theorem trace_part_matrix [Nontrivial ι] {N : ι} (A : Matrix ι ι Ω⟦X⟧)
    (hN : ∀ i, i ≠ N → PowerSeries.constantCoeff (A i N) = 0) {m : ℕ} (hm : 0 < m) (δ : ι → Ω⟦X⟧)
    (hδ : Function.Injective fun i => PowerSeries.constantCoeff (δ i)) {a b : Ω}
    (h : ∀ k : ℕ, PowerSeries.X ^ (m + 1) ∣ (A ^ k).trace - ∑ i, δ i ^ k + PowerSeries.X ^ m *
      PowerSeries.C (a * PowerSeries.constantCoeff ((A ^ k).trace) + b * PowerSeries.constantCoeff ((A ^ k) N N))) :
    a = 0 ∧ b = 0 := by
  let κ : Ω⟦X⟧ →ₐ[Ω] Ω := { (PowerSeries.constantCoeff : Ω⟦X⟧ →+* Ω) with commutes' := fun c => by simp }
  let B := κ.mapMatrix A
  let c := fun i => PowerSeries.constantCoeff (δ i)
  have hlin : ∀ g : (Polynomial Ω), PowerSeries.X ^ (m + 1) ∣ (aeval A g).trace - ∑ i, aeval (δ i) g +
      PowerSeries.X ^ m * PowerSeries.C (a * PowerSeries.constantCoeff ((aeval A g).trace) +
        b * PowerSeries.constantCoeff ((aeval A g) N N)) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      convert dvd_add hp hq using 1
      simp only [map_add, mul_add, Matrix.trace_add, Matrix.add_apply, Finset.sum_add_distrib]
      ring
    | monomial k r =>
      convert dvd_mul_of_dvd_right (h k) (PowerSeries.C r) using 1
      have hsm : ∀ z : Ω⟦X⟧, r • z = PowerSeries.C r * z := fun z => PowerSeries.smul_eq_C_mul z r
      have hA : aeval A (monomial k r) = r • A ^ k := by rw [aeval_monomial, ← Algebra.smul_def]
      simp only [hA, Matrix.trace_smul, Matrix.smul_apply, aeval_monomial, hsm, map_mul, map_add,
        PowerSeries.constantCoeff_C, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, ← Finset.mul_sum]
      ring
  have hB : ∀ g, aeval B g = (aeval A g).map PowerSeries.constantCoeff := fun g => by
    rw [show aeval B g = κ.mapMatrix (aeval A g) from aeval_algHom_apply κ.mapMatrix A g]
    rfl
  have hev : ∀ g i, PowerSeries.constantCoeff (aeval (δ i) g) = g.eval (c i) := fun g i => by
    rw [show PowerSeries.constantCoeff (aeval (δ i) g) = aeval (κ (δ i)) g from (aeval_algHom_apply κ (δ i) g).symm]
    rfl
  have htrB : ∀ g, (aeval B g).trace = ∑ i, g.eval (c i) := by
    intro g
    have h0 := PowerSeries.X_pow_dvd_iff.1 (hlin g) 0 m.succ_pos
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_sub, map_mul, map_pow, map_sum,
      PowerSeries.constantCoeff_X, zero_pow hm.ne', zero_mul, add_zero, sub_eq_zero, hev] at h0
    rw [hB, ← h0]
    simp [Matrix.trace]
  have hdiag : ∀ g : (Polynomial Ω), (aeval B g) N N = g.eval (B N N) ∧ ∀ i, i ≠ N → (aeval B g) i N = 0 := by
    intro g
    induction g using Polynomial.induction_on with
    | C r => exact ⟨by simp [Matrix.algebraMap_matrix_apply],
        fun i hi => by simp [Matrix.algebraMap_matrix_apply, hi]⟩
    | add p q hp hq => exact ⟨by simp [hp.1, hq.1], fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩
    | monomial k r ih =>
      have e : aeval B (Polynomial.C r * Polynomial.X ^ (k + 1)) =
          aeval B (Polynomial.C r * Polynomial.X ^ k) * B := by
        simp [pow_succ, ← mul_assoc]
      have e' : ∀ i, (aeval B (Polynomial.C r * Polynomial.X ^ k) * B) i N =
          (aeval B (Polynomial.C r * Polynomial.X ^ k)) i N * B N N := fun i => by
        rw [Matrix.mul_apply, Finset.sum_eq_single N (fun j _ hj => ?_) (by simp)]
        rw [show B j N = 0 from hN j hj, mul_zero]
      rw [e]
      refine ⟨?_, fun i hi => by rw [e', ih.2 i hi, zero_mul]⟩
      rw [e', ih.1]
      simp [pow_succ, mul_assoc]
  let f : (Polynomial Ω) := ∏ i, (Polynomial.X - Polynomial.C (c i))
  have hf : ∀ i, f.eval (c i) = 0 := fun i => by
    simp only [f, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨K, hK, hnil⟩ := isNilpotent_of_trace B c f htrB hf
  obtain ⟨iN, hiN⟩ : ∃ i, c i = B N N := by
    have h1 := (hdiag (f ^ K)).1
    rw [hnil, Matrix.zero_apply, eval_pow] at h1
    have h2 : f.eval (B N N) = 0 := eq_zero_of_pow_eq_zero h1.symm
    simp only [f, eval_prod, Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C, sub_eq_zero] at h2
    obtain ⟨i, -, hi⟩ := h2
    exact ⟨i, hi.symm⟩
  let L := K * (m + 1)
  have hL : m + 1 ≤ L := Nat.le_mul_of_pos_left _ hK
  have hdeep : ∀ i k, PowerSeries.X ^ (m + 1) ∣ (aeval A (f ^ L)) i k := by
    have hbase : ∀ i k, PowerSeries.X ^ 1 ∣ (aeval A (f ^ K)) i k := fun i k => by
      rw [pow_one, PowerSeries.X_dvd_iff]
      have := congrFun (congrFun ((hB (f ^ K)).symm.trans hnil) i) k
      simpa using this
    have : ∀ s i k, PowerSeries.X ^ s ∣ ((aeval A (f ^ K)) ^ s) i k := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ _ s]; exact dvd_all_mul ih hbase
    intro i k
    rw [pow_mul, map_pow]
    exact this _ i k
  have key : ∀ i, a + b * (if i = iN then 1 else 0) = 0 := by
    intro i
    let u : (Polynomial Ω) := (Polynomial.X - Polynomial.C (c i)) ^ L
    let v : (Polynomial Ω) := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (c j)) ^ L
    have huv : IsCoprime u v := IsCoprime.prod_right fun j hj =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun he =>
        (Finset.ne_of_mem_erase hj) (hδ he).symm).isUnit).pow
    obtain ⟨s, t, hst⟩ := huv
    have hfL : f ^ L = u * v := by
      simp only [f, u, v, ← Finset.prod_pow]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    let p := t * v
    have hidem : p * p - p = -(s * t) * f ^ L := by
      rw [hfL]
      linear_combination (t * v) * hst
    have hQ : ∀ x y, PowerSeries.X ^ (m + 1) ∣ (aeval A p * aeval A p - aeval A p) x y := fun x y => by
      rw [← map_mul, ← map_sub, hidem, map_mul, Matrix.mul_apply]
      exact Finset.dvd_sum fun z _ => dvd_mul_of_dvd_right (hdeep z y) _
    have hδp : ∀ j, PowerSeries.coeff m (aeval (δ j) p) = 0 := by
      intro j
      have hL' : ∀ j, PowerSeries.X ^ (m + 1) ∣
          aeval (δ j) ((Polynomial.X - Polynomial.C (c j)) ^ L) := fun j => by
        refine dvd_trans (pow_dvd_pow _ hL) ?_
        rw [map_pow]
        refine pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 ?_) _
        simp [c]
      by_cases hji : j = i
      · subst hji
        have : PowerSeries.X ^ (m + 1) ∣ aeval (δ j) p - 1 := by
          rw [show aeval (δ j) p - 1 = aeval (δ j) (-s * u) by
            rw [show -s * u = p - 1 by simp only [p]; linear_combination -hst]; simp, map_mul]
          exact dvd_mul_of_dvd_right (hL' j) _
        have := PowerSeries.X_pow_dvd_iff.1 this m m.lt_succ_self
        simpa [PowerSeries.coeff_one, hm.ne'] using this
      · refine PowerSeries.X_pow_dvd_iff.1 ?_ m m.lt_succ_self
        rw [map_mul]
        refine dvd_mul_of_dvd_right ?_ _
        rw [map_prod]
        exact dvd_trans (hL' j) (Finset.dvd_prod_of_mem _ (by simp [hji]))
    have hpc : ∀ j, p.eval (c j) = if j = i then 1 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have := congrArg (eval (c j)) hst
        have hu : u.eval (c j) = 0 := by simp [u, show L ≠ 0 by omega]
        rw [eval_add, eval_mul, hu, mul_zero, zero_add, eval_one] at this
        simp [p, this]
      · simp only [p, v, eval_mul, eval_prod, eval_pow, if_neg hji]
        rw [Finset.prod_eq_zero (i := j) (by simp [hji]) (by simp [show L ≠ 0 by omega]), mul_zero]
    have hm' := PowerSeries.X_pow_dvd_iff.1 (hlin p) m m.lt_succ_self
    have hxm : ∀ z : Ω, PowerSeries.coeff m (PowerSeries.X ^ m * PowerSeries.C z) = z := fun z => by
      simp
    rw [map_add, map_sub, coeff_trace_idem _ hm hQ, map_sum, Finset.sum_eq_zero (fun j _ => hδp j),
      hxm, sub_zero, zero_add] at hm'
    have e1 : PowerSeries.constantCoeff (aeval A p).trace = 1 := by
      have := htrB p
      rw [hB] at this
      simp only [hpc, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      rw [← this]
      simp [Matrix.trace]
    have e2 : PowerSeries.constantCoeff ((aeval A p) N N) = if i = iN then 1 else 0 := by
      have := (hdiag p).1
      rw [hB, ← hiN, hpc] at this
      simpa [eq_comm] using this
    rw [e1, e2, mul_one] at hm'
    exact hm'
  obtain ⟨i, hi⟩ := exists_ne iN
  have ha : a = 0 := by simpa [hi] using key i
  exact ⟨ha, by simpa [ha] using key iN⟩

end ArtinAllFieldsProofs.TraceLiftingSteps
