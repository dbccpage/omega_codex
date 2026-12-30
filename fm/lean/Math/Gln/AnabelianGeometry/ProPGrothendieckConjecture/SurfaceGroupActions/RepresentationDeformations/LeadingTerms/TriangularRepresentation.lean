import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.WeightParts

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {K I C : Type} [Field K] [Field C] [Algebra K C]
abbrev triangularRep (K : Type) [Field K] [Algebra K C] (x v : I → C) : FreeAlgebra K I →ₐ[K] Matrix (Fin 2) (Fin 2) C := FreeAlgebra.lift K fun k => !![x k, v k; 0, 0]
theorem exists_homogeneous_poly_triangularRep [Fintype I] [DecidableEq I] {n : ℕ} {t : FreeAlgebra K I} (ht : t ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ (n + 1)) :
    ∃ L : I → MvPolynomial I C, ∀ x, (∀ v, triangularRep K x v t = !![∑ k, (L k).eval x * x k, ∑ k, (L k).eval x * v k; 0, 0]) ∧
      ∀ (c : C) k, (L k).eval (c • x) = c ^ n * (L k).eval x := by
  have h1 : ∀ t ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)), ∃ l : I → C, ∀ x v, triangularRep K x v t = !![∑ k, l k * x k, ∑ k, l k * v k; 0, 0] := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      exact ⟨Pi.single k 1, fun x v => by simp [Pi.single_apply]⟩
    | zero => exact ⟨0, fun x v => by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    | add u w _ _ a b =>
      obtain ⟨l, a⟩ := a
      obtain ⟨l', b⟩ := b
      exact ⟨l + l', fun x v => by simp [a, b, add_mul, Finset.sum_add_distrib]⟩
    | smul e u _ a =>
      obtain ⟨l, a⟩ := a
      exact ⟨e • l, fun x v => by simp [a, Finset.smul_sum]⟩
  induction n generalizing t with
  | zero =>
    rw [zero_add, pow_one] at ht
    obtain ⟨l, h⟩ := h1 t ht
    exact ⟨fun k => MvPolynomial.C (l k), fun x => ⟨fun v => by simpa using h x v, by simp⟩⟩
  | succ n ih =>
    rw [pow_succ'] at ht
    refine Submodule.mul_induction_on ht (fun y hy z hz => ?_) ?_
    · obtain ⟨l, h⟩ := h1 y hy
      obtain ⟨L, k⟩ := ih hz
      refine ⟨fun j => (∑ i, MvPolynomial.C (l i) * MvPolynomial.X i) * L j, fun x => ⟨fun v => ?_, fun c j => ?_⟩⟩
      · rw [map_mul, h, (k x).1]
        rw [mul_fin_two]
        simp [Finset.mul_sum, mul_assoc]
      · simp only [map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, (k x).2, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
        ring
    · rintro y z ⟨L, a⟩ ⟨L', b⟩
      exact ⟨L + L', fun x => ⟨fun v => by simp [(a x).1, (b x).1, add_mul, Finset.sum_add_distrib], fun c k => by simp [(a x).2, (b x).2, mul_add]⟩⟩
theorem triangularRep_smul_apply_zero_zero {t : FreeAlgebra K I} (ht : t ∈ LieSubalgebra.lieSpan K _ (Set.range (FreeAlgebra.ι K : I → _))) (x : I → C) (c : C) :
    triangularRep K x 0 t 1 0 = 0 ∧ triangularRep K (c • x) 0 t 1 0 = 0 ∧ triangularRep K (c • x) 0 t 0 0 = c * triangularRep K x 0 t 0 0 := by
  induction ht using LieSubalgebra.lieSpan_induction with
  | mem z hz => obtain ⟨k, rfl⟩ := hz; simp
  | zero => simp
  | add u w _ _ a b => simp [a, b, mul_add]
  | smul e u _ a => simp [a]
  | lie u w _ _ a b => simp [Ring.lie_def, mul_apply, Fin.sum_univ_two, a, b]; ring
theorem exists_poly_triangularRep_upper_right [CharZero C] [Fintype I] [DecidableEq I] {n : ℕ} (hn : 1 ≤ n) {t : FreeAlgebra K I} (ht : t ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ (n + 1))
    (hl : t ∈ LieSubalgebra.lieSpan K _ (Set.range (FreeAlgebra.ι K : I → _))) :
    ∃ L : I → MvPolynomial I C, (∀ x v, triangularRep K x v t 0 1 = ∑ k, (L k).eval x * v k) ∧ (∀ x, ∑ k, (L k).eval x * x k = 0) ∧ ∀ k, (L k).eval 0 = 0 := by
  obtain ⟨L, h⟩ := exists_homogeneous_poly_triangularRep (C := C) ht
  refine ⟨L, fun x v => by simp [(h x).1], fun x => ?_, fun k => ?_⟩
  · have := (triangularRep_smul_apply_zero_zero hl x 2).2.2
    rw [(h _).1, (h _).1] at this
    simp only [(h x).2, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (2 : C), mul_assoc, ← Finset.mul_sum, of_apply, cons_val', cons_val_zero, cons_val_fin_one] at this
    have h2 : (2 : C) ^ n ≠ 1 := by exact_mod_cast (Nat.one_lt_two_pow (by omega)).ne'
    have h3 : ((2 : C) ^ n - 1) * ∑ k, (L k).eval x * x k = 0 := by linear_combination this / 2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)
  · have := (h 0).2 0 k
    rwa [smul_zero, zero_pow (by omega), zero_mul] at this
theorem mem_span_pair_of_minor_relation {φ x v : I → C} (h : ∀ i j k, φ i * (x j * v k - x k * v j) - x i * (φ j * v k - φ k * v j) + v i * (φ j * x k - φ k * x j) = 0)
    (h0 : x = 0 → φ = 0) (h1 : ∀ c : C, v = c • x → φ = 0) : φ ∈ Submodule.span C {x, v} := by
  by_cases c : ∃ j k, x j * v k - x k * v j ≠ 0
  · obtain ⟨j, k, c⟩ := c
    refine Submodule.mem_span_pair.2 ⟨(φ j * v k - φ k * v j) / (x j * v k - x k * v j), -(φ j * x k - φ k * x j) / (x j * v k - x k * v j), ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff c]
    linear_combination -h i j k
  · push Not at c
    suffices φ = 0 from this ▸ Submodule.zero_mem _
    by_cases d : x = 0
    · exact h0 d
    obtain ⟨j, d⟩ := Function.ne_iff.1 d
    refine h1 (v j / x j) (funext fun k => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at d ⊢
    field_simp
    linear_combination c j k
theorem polynomial_coeff_one_mul {A : Type} [Ring A] (P Q : A[X]) : (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]
theorem triangularRep_coeff_weightPartsHom (d : I → ℕ) (x v : I → C) (h : ∀ k, d k ≠ 0 → x k = 0 ∧ (d k ≠ 1 → v k = 0)) (t : FreeAlgebra K I) :
    triangularRep K x v t = triangularRep K x v ((weightPartsHom d t).coeff 0) + triangularRep K x v ((weightPartsHom d t).coeff 1) ∧ triangularRep K x v ((weightPartsHom d t).coeff 0) 1 0 = 0 ∧
      ∃ b, triangularRep K x v ((weightPartsHom d t).coeff 1) = !![0, b; 0, 0] := by
  have z : (0 : Matrix (Fin 2) (Fin 2) C) = !![0, 0; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  induction t using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, coeff_one]; exact ⟨0, z⟩
  | grade1 k =>
    simp only [weightPartsHom, FreeAlgebra.lift_ι_apply, coeff_monomial]
    by_cases a : d k = 0
    · simp [a]; exact ⟨0, z⟩
    · by_cases b : d k = 1
      · simp [b, (h k a).1]
      · simp [a, b, (h k a).1, (h k a).2 b]; exact ⟨z.symm, 0, z⟩
  | mul a b ha hb =>
    obtain ⟨a1, a2, α, a3⟩ := ha
    obtain ⟨b1, b2, β, b3⟩ := hb
    simp only [map_mul, mul_coeff_zero, polynomial_coeff_one_mul, map_add]
    rw [a1, b1, a3, b3]
    generalize triangularRep K x v ((weightPartsHom d a).coeff 0) = U at a2 ⊢
    generalize triangularRep K x v ((weightPartsHom d b).coeff 0) = V at b2 ⊢
    refine ⟨?_, by simp [mul_apply, a2, b2], U 0 0 * β + α * V 1 1, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, a2, b2]
    ring
  | add a b ha hb =>
    obtain ⟨a1, a2, α, a3⟩ := ha
    obtain ⟨b1, b2, β, b3⟩ := hb
    simp only [map_add, coeff_add]
    exact ⟨by rw [a1, b1]; abel, by simp [a2, b2], α + β, by simp [a3, b3]⟩
theorem lie_coeff_one_weightPartsHom_mem_span_ad_pow (d : I → ℕ) (a : I) (ha : ∀ k, d k = 0 → k = a) {t : FreeAlgebra K I} (ht : t ∈ LieSubalgebra.lieSpan K _ (Set.range (FreeAlgebra.ι K : I → _))) :
    (∃ c : K, (weightPartsHom d t).coeff 0 = c • FreeAlgebra.ι K a) ∧
      (weightPartsHom d t).coeff 1 ∈ Submodule.span K {y | ∃ n k, d k = 1 ∧ y = (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) (FreeAlgebra.ι K k)} := by
  have h1 : ∀ y ∈ Submodule.span K {y | ∃ n k, d k = 1 ∧ y = (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) (FreeAlgebra.ι K k)},
      LieAlgebra.ad K _ (FreeAlgebra.ι K a) y ∈ Submodule.span K {y | ∃ n k, d k = 1 ∧ y = (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) (FreeAlgebra.ι K k)} := by
    refine fun y hy => Submodule.mem_comap.1 (Submodule.span_le.2 ?_ hy)
    rintro _ ⟨n, k, e, rfl⟩
    exact Submodule.subset_span ⟨n + 1, k, e, by rw [pow_succ']; rfl⟩
  induction ht using LieSubalgebra.lieSpan_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    simp only [weightPartsHom, FreeAlgebra.lift_ι_apply, coeff_monomial]
    constructor <;> split_ifs with h
    exacts [⟨1, by simp [ha k h]⟩, ⟨0, by simp⟩, Submodule.subset_span ⟨0, k, h, rfl⟩, Submodule.zero_mem _]
  | zero => exact ⟨⟨0, by simp⟩, by simp⟩
  | add u w _ _ a b =>
    obtain ⟨⟨c, a1⟩, a2⟩ := a
    obtain ⟨⟨c', b1⟩, b2⟩ := b
    exact ⟨⟨c + c', by simp [a1, b1, add_smul]⟩, by simpa using Submodule.add_mem _ a2 b2⟩
  | smul e u _ a =>
    obtain ⟨⟨c, a1⟩, a2⟩ := a
    exact ⟨⟨e * c, by simp [a1, mul_smul]⟩, by simpa using Submodule.smul_mem _ e a2⟩
  | lie u w _ _ a b =>
    obtain ⟨⟨c, a1⟩, a2⟩ := a
    obtain ⟨⟨c', b1⟩, b2⟩ := b
    simp only [Ring.lie_def, map_sub, map_mul, coeff_sub, mul_coeff_zero, polynomial_coeff_one_mul, a1, b1]
    refine ⟨⟨0, by simp [smul_smul, mul_comm]⟩, ?_⟩
    convert Submodule.sub_mem _ (Submodule.smul_mem _ c (h1 _ b2)) (Submodule.smul_mem _ c' (h1 _ a2)) using 1
    simp only [LieAlgebra.ad_apply, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
theorem coeff_one_weightPartsHom_eq_ad_pow [CharZero K] [Fintype I] [DecidableEq I] (d : I → ℕ) (a : I) (ha : ∀ k, d k = 0 ↔ k = a) {m : ℕ} (hm : 1 ≤ m) {t : FreeAlgebra K I}
    (hd : t ∈ Submodule.span K (Set.range (FreeAlgebra.ι K : I → _)) ^ (m + 1)) (ht : t ∈ LieSubalgebra.lieSpan K _ (Set.range (FreeAlgebra.ι K : I → _))) :
    (weightPartsHom d t).coeff 0 = 0 ∧ ∃ l : I → K, (∀ k, l k ≠ 0 → d k = 1) ∧ (weightPartsHom d t).coeff 1 = (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ m) (∑ k, l k • FreeAlgebra.ι K k) := by
  obtain ⟨⟨c, h0⟩, h1⟩ := lie_coeff_one_weightPartsHom_mem_span_ad_pow d a (fun k => (ha k).1) ht
  have e := torusScaling_coeff_weightPartsHom d (c := (2 : K)) two_ne_zero hd
  have ea : torusScaling d (2 : K) (FreeAlgebra.ι K a) = (2 : K) • FreeAlgebra.ι K a := by simp [torusScaling_generator, (ha a).2 rfl]
  have inj : ∀ n : ℕ, (2 : K) ^ n = 2 ^ m → n = m := fun n h => Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  have en : ∀ (n : ℕ) y, torusScaling d (2 : K) y = y → torusScaling d (2 : K) ((LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) y) = (2 : K) ^ n • (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) y := by
    intro n y hy
    induction n with
    | zero => simpa using hy
    | succ n ih => simp [pow_succ', Ring.lie_def, ih, ea, smul_smul, smul_sub, mul_comm]
  constructor
  · have := e 0
    rw [h0, map_smul, ea, smul_comm, ← h0, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
    refine this.resolve_left fun h => ?_
    have := inj 0 (by simp [zpow_add₀] at h; linear_combination h / 2)
    omega
  · have h2 : ∃ l : I → K, (∀ k, l k ≠ 0 → d k = 1) ∧ (LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ m) (∑ k, l k • FreeAlgebra.ι K k) - (weightPartsHom d t).coeff 1 ∈
        Submodule.span K {y | ∃ ν ≠ (2 : K) ^ m, (torusScaling d (2 : K)).toLinearMap y = ν • y} := by
      generalize (weightPartsHom d t).coeff 1 = y at h1
      induction h1 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨n, k, hk, rfl⟩ := hz
        by_cases b : n = m
        · exact ⟨Pi.single k 1, fun j hj => by by_contra c; exact hj (Pi.single_eq_of_ne (by rintro rfl; exact c hk) _), by simp [b, Pi.single_apply]⟩
        · refine ⟨0, by simp, ?_⟩
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, zero_sub, neg_mem_iff]
          exact Submodule.subset_span ⟨2 ^ n, mt (inj n) b, en n _ (by simp [torusScaling_generator, hk])⟩
      | zero => exact ⟨0, by simp, by simp⟩
      | add u w _ _ a b =>
        obtain ⟨l, a1, a2⟩ := a
        obtain ⟨l', b1, b2⟩ := b
        refine ⟨l + l', fun k hk => ?_, ?_⟩
        · by_contra c
          exact hk (by simp [not_not.1 (mt (a1 k) c), not_not.1 (mt (b1 k) c)])
        · convert Submodule.add_mem _ a2 b2 using 1
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
          abel
      | smul r u _ a =>
        obtain ⟨l, a1, a2⟩ := a
        refine ⟨r • l, fun k hk => a1 k (right_ne_zero_of_mul hk), ?_⟩
        convert Submodule.smul_mem _ r a2 using 1
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, map_smul, smul_sub]
    obtain ⟨l, l1, l2⟩ := h2
    refine ⟨l, l1, sub_eq_zero.1 (mem_of_eigenvector_add_mem_invariant _ ⊥ (by simp) _ _ _ ?_ l2 (by simp))⟩
    rw [AlgHom.toLinearMap_apply, map_sub, e, en, smul_sub]
    · simp
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases b : l k = 0
      · simp [b]
      · simp [torusScaling_generator, l1 k b]
theorem triangularRep_ad_pow_of_strictUpper (x v : I → C) (a : I) (h : x a = 1) (n : ℕ) (y : FreeAlgebra K I) (b : C) (e : triangularRep K x v y = !![0, b; 0, 0]) :
    triangularRep K x v ((LieAlgebra.ad K _ (FreeAlgebra.ι K a) ^ n) y) = !![0, b; 0, 0] := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, Ring.lie_def, map_sub, map_mul, map_mul, ih, FreeAlgebra.lift_ι_apply, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
