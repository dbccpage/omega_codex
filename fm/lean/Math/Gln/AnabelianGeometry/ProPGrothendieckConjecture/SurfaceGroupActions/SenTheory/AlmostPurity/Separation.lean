import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
section
variable {F L Γ : Type} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

def conjugateIntegralSubring (F : Type) [Field F] [Algebra F L] : Subring L := ⨅ s : L ≃ₐ[F] L, v.integer.comap (s : L →+* L)

theorem mem_conjugateIntegralSubring {b : L} : b ∈ conjugateIntegralSubring v F ↔ ∀ s : L ≃ₐ[F] L, v (s b) ≤ 1 := by
  simp [conjugateIntegralSubring, Subring.mem_iInf, Valuation.mem_integer_iff]

theorem algEquiv_apply_mem_separation_set {b : L} (h : b ∈ conjugateIntegralSubring v F) (t : L ≃ₐ[F] L) : t b ∈ conjugateIntegralSubring v F :=
  (mem_conjugateIntegralSubring v).2 fun s => (mem_conjugateIntegralSubring v).1 h (s * t)

theorem valuation_le_one_of_mem_conjugateIntegralSubring {b : L} (h : b ∈ conjugateIntegralSubring v F) : v b ≤ 1 := (mem_conjugateIntegralSubring v).1 h 1

theorem valuation_aeval_le_one₅ (f : F[X]) (hf : ∀ i, v (algebraMap F L (f.coeff i)) ≤ 1) {b : L} (hb : v b ≤ 1) : v (aeval b f) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine v.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hf i) (pow_le_one' hb _)

theorem coeff_iterate_divX (f : F[X]) (k i : ℕ) : (divX^[k] f).coeff i = f.coeff (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega

theorem mul_aeval_iterate_divX_succ (f : F[X]) (k : ℕ) (b : L) : b * aeval b (divX^[k + 1] f) = aeval b (divX^[k] f) - algebraMap F L (f.coeff k) := by
  have h := congrArg (aeval b) (X_mul_divX_add (divX^[k] f))
  rw [coeff_iterate_divX, zero_add] at h
  rw [Function.iterate_succ_apply', ← h]
  simp

theorem valuation_aeval_iterate_divX_le_one (f : F[X]) (hf : ∀ i, v (algebraMap F L (f.coeff i)) ≤ 1) {b : L} (hb : aeval b f = 0) (k : ℕ) :
    v (aeval b (divX^[k] f)) ≤ 1 ∧ v (b * aeval b (divX^[k] f)) ≤ 1 := by
  induction k with
  | zero => simp [hb]
  | succ k ih =>
    have h : v (b * aeval b (divX^[k + 1] f)) ≤ 1 := by
      rw [mul_aeval_iterate_divX_succ]; exact v.map_sub_le ih.1 (hf k)
    refine ⟨?_, h⟩
    rcases le_total (v b) 1 with h1 | h1
    · exact valuation_aeval_le_one₅ v _ (fun i => by rw [coeff_iterate_divX]; exact hf _) h1
    · rw [map_mul] at h
      exact (le_mul_of_one_le_left' h1).trans h

theorem exists_mul_mem_conjugateIntegralSubring [FiniteDimensional F L] {b : L} (hb : v b ≤ 1) : ∃ s ∈ conjugateIntegralSubring v F, v s = 1 ∧ b * s ∈ conjugateIntegralSubring v F := by
  have h0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) b)
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (minpoly F b).support (fun i => v (algebraMap F L ((minpoly F b).coeff i))) (support_nonempty.2 h0)
  rw [mem_support_iff] at hj
  have hv : v (algebraMap F L ((minpoly F b).coeff j)) ≠ 0 := by simpa using hj
  set f := C ((minpoly F b).coeff j)⁻¹ * minpoly F b with hfd
  have hf : ∀ i, v (algebraMap F L (f.coeff i)) ≤ 1 := fun i => by
    by_cases hi : (minpoly F b).coeff i = 0
    · simp [hfd, hi]
    · rw [hfd, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 hv)]
      exact hm i (mem_support_iff.2 hi)
  have hj1 : f.coeff j = 1 := by simp [hfd, hj]
  have hr : ∀ s : L ≃ₐ[F] L, aeval (s b) f = 0 := fun s => by rw [aeval_algHom_apply]; simp [hfd]
  have hk : ∃ k, ¬ v (aeval b (divX^[k] f)) < 1 := by
    by_contra hc
    push Not at hc
    have h := mul_aeval_iterate_divX_succ f j b
    rw [hj1, map_one, eq_sub_iff_add_eq', ← eq_sub_iff_add_eq] at h
    have : v 1 < 1 := by
      rw [h]
      refine v.map_sub_lt (hc j) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' hb).trans_lt (hc _)
    simp at this
  obtain ⟨k, hk⟩ := hk
  refine ⟨aeval b (divX^[k] f), (mem_conjugateIntegralSubring v).2 fun s => ?_, le_antisymm (valuation_aeval_iterate_divX_le_one v f hf (hr 1) k).1 (not_lt.1 hk), (mem_conjugateIntegralSubring v).2 fun s => ?_⟩
  · rw [← aeval_algHom_apply]; exact (valuation_aeval_iterate_divX_le_one v f hf (hr s) k).1
  · rw [map_mul, ← aeval_algHom_apply]; exact (valuation_aeval_iterate_divX_le_one v f hf (hr s) k).2

variable [FiniteDimensional F L] {I : Subgroup (L ≃ₐ[F] L)} (hI : ∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1)
include hI

theorem exists_fixed_mul_mem_conjugateIntegralSubring {b : L} (hb : v b ≤ 1) : ∃ s, v s = 1 ∧ b * s ∈ conjugateIntegralSubring v F ∧ ∀ i ∈ I, i s = s := by
  classical
  obtain ⟨s, hs, h1, h2⟩ := exists_mul_mem_conjugateIntegralSubring (F := F) v hb
  refine ⟨∏ i : I, i.1 s, ?_, ?_, fun j hj => ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have h := (hI _).1 i.2 s h1.le
    rw [← h1] at h ⊢
    exact v.map_eq_of_sub_lt h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← mul_assoc]
    exact mul_mem h2 (prod_mem fun i _ => algEquiv_apply_mem_separation_set v hs _)
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨j, hj⟩ : I)) _ _ fun i => rfl

theorem exists_valuation_apply_sub_eq_one_of_notMem {t : L ≃ₐ[F] L} (ht : t ∉ I) : ∃ x ∈ conjugateIntegralSubring v F, v (t x - x) = 1 := by
  by_contra hc
  push Not at hc
  have h : ∀ x ∈ conjugateIntegralSubring v F, v (t x - x) < 1 := fun x hx =>
    lt_of_le_of_ne (v.map_sub_le (valuation_le_one_of_mem_conjugateIntegralSubring v (algEquiv_apply_mem_separation_set v hx t)) (valuation_le_one_of_mem_conjugateIntegralSubring v hx)) (hc x hx)
  refine ht ((hI _).2 fun b hb => ?_)
  obtain ⟨s, hs, h1, h2⟩ := exists_mul_mem_conjugateIntegralSubring (F := F) v hb
  have h3 : v (t s) = 1 := by
    have := h s hs
    rw [← h1] at this ⊢
    exact v.map_eq_of_sub_lt this
  have h4 : (t b - b) * t s = (t (b * s) - b * s) - b * (t s - s) := by rw [map_mul]; ring
  have h5 := congrArg v h4
  rw [map_mul, h3, mul_one] at h5
  rw [h5]
  refine v.map_sub_lt (h _ h2) ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' hb).trans_lt (h s hs)

theorem exists_separating_sum_eq_zero_and_eq_one {t : L ≃ₐ[F] L} (ht : t ∉ I) : ∃ (n : ℕ) (a c : ℕ → L), (∀ j, v (a j) ≤ 1 ∧ c j ∈ conjugateIntegralSubring v F ∧ ∀ i ∈ I, i (c j) = c j) ∧
    ∑ j ∈ Finset.range n, a j * t (c j) = 0 ∧ ∑ j ∈ Finset.range n, a j * c j = 1 := by
  classical
  obtain ⟨x, hx, h1⟩ := exists_valuation_apply_sub_eq_one_of_notMem v hI ht
  set P : L[X] := ∏ i : I, (X - C (i.1 x)) with hP
  have hm : ∀ s : L ≃ₐ[F] L, P.map (s : L →+* L) = ∏ i : I, (X - C ((s * i.1) x)) := fun s => by
    simp [hP, Polynomial.map_prod]
  have hu : v (P.eval (t x)) = 1 := by
    rw [hP, eval_prod, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have h := (hI _).1 i.2 x (valuation_le_one_of_mem_conjugateIntegralSubring v hx)
    rw [← h1] at h ⊢
    refine v.map_eq_of_sub_lt ?_
    rw [← v.map_neg]
    convert h using 2
    simp
  have hu0 : P.eval (t x) ≠ 0 := fun h => by simp [h] at hu
  refine ⟨P.natDegree + 1, fun j => (P.eval (t x))⁻¹ * t x ^ j, P.coeff, fun j => ⟨?_, ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [map_mul, map_inv₀, hu, inv_one, one_mul, map_pow]
    exact pow_le_one' (valuation_le_one_of_mem_conjugateIntegralSubring v (algEquiv_apply_mem_separation_set v hx t)) _
  · have : P = (∏ i : I, (X - C (⟨i.1 x, algEquiv_apply_mem_separation_set v hx _⟩ : conjugateIntegralSubring v F))).map (conjugateIntegralSubring v F).subtype := by
      simp [hP, Polynomial.map_prod]
    rw [this, coeff_map]
    exact Subtype.prop _
  · have : P.map (i : L →+* L) = P := by
      rw [hm]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨i, hi⟩ : I)) _ _ fun i => rfl
    have h := congrArg (coeff · j) this
    simpa using h
  · have h : P.eval x = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
    have h2 := congrArg t h
    rw [eval_eq_sum_range, map_sum, map_zero] at h2
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_eq_zero]; right
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  · simp only [mul_assoc, ← Finset.mul_sum]
    rw [inv_mul_eq_one₀ hu0, eval_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end
end ProPGrothendieck.SenTheoryCharts
