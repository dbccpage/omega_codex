import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.SchurExistence
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
variable {R : Type} [Field R] {k : ℕ}

private theorem cb (x y : ℕ → Fin k → R) (M : ℕ) :
    PowerSeries.coeff M (det (of fun i j => PowerSeries.mk fun t => x t i * y t j)) =
      ∑ l ∈ (Finset.piAntidiag Finset.univ M).filter StrictAnti, det (of fun i => x (l i)) * det (of fun i => y (l i)) := by
  have e1 : PowerSeries.coeff M (det (of fun i j => PowerSeries.mk fun t => x t i * y t j)) =
      ∑ l ∈ Finset.piAntidiag Finset.univ M, det (of fun i => x (l i)) * ∏ i, y (l i) i := by
    simp only [det_apply (of fun i j => PowerSeries.mk fun t => x t i * y t j), map_sum, Units.smul_def, map_zsmul, PowerSeries.coeff_prod, of_apply, PowerSeries.coeff_mk, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_equiv Finsupp.equivFunOnFinite (fun l => by simp) fun l _ => ?_
    rw [← det_transpose, det_apply, Finset.sum_mul]
    simp [Finset.prod_mul_distrib, Units.smul_def, mul_assoc]
  rw [e1, ← Finset.sum_filter_of_ne (p := Function.Injective) fun l _ q i j e => by_contra fun t =>
    q (by rw [det_zero_of_row_eq t (congrArg x e), zero_mul])]
  simp only [det_apply' (of fun i => y _), Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨l, σ⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at h ⊢
    exact ⟨(Equiv.sum_comp σ l).trans h.1, h.2.injective.comp σ.injective⟩
  · rintro ⟨l, σ⟩ h ⟨l', σ'⟩ h' e
    simp only [Finset.mem_product, Finset.mem_filter] at h h' e
    obtain rfl : l = l' := (h.1.2.range_inj h'.1.2).1 (by
      rw [← σ.surjective.range_comp l, e, σ'.surjective.range_comp])
    exact Prod.ext rfl (Equiv.ext fun i => h.1.2.injective (congrFun e i))
  · intro l h
    let σ := Tuple.sort (OrderDual.toDual ∘ l)
    refine ⟨(l ∘ σ, σ⁻¹), ?_, by ext; simp⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true] at h ⊢
    exact ⟨(Equiv.sum_comp σ l).trans h.1, Antitone.strictAnti_of_injective
      (fun i j q => Tuple.monotone_sort (OrderDual.toDual ∘ l) q) (h.2.comp σ.injective)⟩
  · rintro ⟨l, σ⟩ _
    have := det_permute σ (of fun i => x (l i))
    rw [← mul_assoc, mul_comm (det _), ← this]; rfl
theorem cauchy_binet_sum_dominant (x y : ℤ → Fin k → R) (n : ℕ) :
    PowerSeries.coeff (n + ∑ i : Fin k, (i.rev : ℕ)) (det (of fun i j => PowerSeries.mk fun t => x t i * y t j)) =
      ∑ᶠ (a : Fin k → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), if Dom a then
        det (of fun l => x (a l + (l.rev : ℕ))) * det (of fun l => y (a l + (l.rev : ℕ))) else 0 := by
  rw [cb (fun t => x t) fun t => y t, ← finsum_mem_coe_finset]
  refine Eq.trans (finsum_mem_eq_of_bijOn (t := {a : Fin k → ℤ | (0 ≤ a ∧ ∑ i, a i = n) ∧ Dom a})
    (g := fun a => det (of fun l => x (a l + (l.rev : ℕ))) * det (of fun l => y (a l + (l.rev : ℕ))))
    (fun l i => (l i : ℤ) - (i.rev : ℕ)) ⟨fun l h => ?_, fun l _ l' _ e => funext fun i => by simpa using congrFun e i, fun a h => ?_⟩
    fun l _ => by simp only [sub_add_cancel]) (finsum_congr fun a => by simp only [finsum_eq_if, Set.mem_setOf_eq, ite_and])
  · simp only [Finset.coe_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Set.mem_setOf_eq] at h ⊢
    have s : ∑ i, ((l i : ℤ) - (i.rev : ℕ)) = n := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, h.1]; simp
    cases k with
    | zero => exact ⟨⟨fun i => i.elim0, s⟩, Subsingleton.antitone _⟩
    | succ k =>
      have d : Dom fun i => (l i : ℤ) - (i.rev : ℕ) := Fin.antitone_iff_succ_le.2 fun i => by
        have := h.2 (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      exact ⟨⟨fun i => le_trans (by simp) (d (Fin.le_last i)), s⟩, d⟩
  · obtain ⟨⟨h0, hs⟩, d⟩ := h
    have t : ∀ i, ((a i).toNat : ℤ) = a i := fun i => Int.toNat_of_nonneg (h0 i)
    refine ⟨fun i => (a i).toNat + i.rev, ?_, funext fun i => by simp only [Nat.cast_add, t, add_sub_cancel_right]⟩
    simp only [Finset.coe_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Set.mem_setOf_eq]
    refine ⟨?_, fun i j q => ?_⟩
    · rw [Finset.sum_add_distrib, add_left_inj, ← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hs]; simp only [t]
    · have := d q.le
      simp only [Fin.val_rev]
      omega
open PowerSeries
def cauchyA_D (β : Fin k → R) (f : Fin k → R⟦X⟧) : R⟦X⟧ := det (of fun i j => mk fun t => coeff t (f i) * bidiagonalOrbit β t j)
theorem cauchyA_one {β : Fin k → R} (h : ∀ i, β i ≠ 0) (a : R) (f : Fin k → R⟦X⟧) :
    cauchyA_D β (fun i => (1 - C a * X) * f i) = (∏ j, (1 - C (a * β j) * X)) * cauchyA_D β f := by
  have e : (1 - (C a * X : R⟦X⟧) • (bidiagonalMatrix β).map C).det = ∏ j, (1 - C (a * β j) * X) := by
    rw [det_of_upperTriangular fun i j l => by simp [bidiagonalMatrix_blockTriangular β l, one_apply_ne (show i ≠ j from ne_of_gt l)]]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [bidiagonalMatrix]; ring
  rw [← e, cauchyA_D, cauchyA_D, mul_comm (det _), ← det_transpose (1 - _), ← det_mul]
  congr 1
  ext i j t
  rw [transpose_sub, transpose_one, transpose_smul, mul_sub, mul_one, Matrix.mul_smul]
  simp only [of_apply, coeff_mk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases t with
  | zero => simp
  | succ t =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, Nat.cast_succ, bidiagonalOrbit_succ h]
    simp only [mul_apply, mulVec, dotProduct, Finset.mul_sum, map_sum, of_apply, transpose_apply, map_apply, coeff_mul_C, coeff_mk]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem cauchyA_all {β : Fin k → R} (h : ∀ i, β i ≠ 0) (A : Multiset R) (f : Fin k → R⟦X⟧) :
    cauchyA_D β (fun i => (A.map fun a => 1 - C a * X).prod * f i) =
      (A.bind fun a => (Finset.univ.val.map β).map fun y => 1 - C (a * y) * X).prod * cauchyA_D β f := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind, Multiset.prod_add, mul_assoc]
    rw [cauchyA_one h, ih, Multiset.map_map]; rfl
theorem cauchyA_X {β : Fin k → R} (h : ∀ i, β i ≠ 0) : cauchyA_D β (fun i => X ^ (i.rev : ℕ)) = X ^ ∑ i : Fin k, (i.rev : ℕ) := by
  have := det_mul_column (fun i : Fin k => (X : R⟦X⟧) ^ (i.rev : ℕ))
    ((C : R →+* R⟦X⟧).mapMatrix (of fun l => bidiagonalOrbit β ((0 : Fin k → ℤ) l + (l.rev : ℕ))))
  rw [← RingHom.map_det, ← bidiagonalOrbitDet, bidiagonalOrbitDet_zero h, map_one, mul_one, Finset.prod_pow_eq_pow_sum] at this
  rw [← this, cauchyA_D]
  congr 1
  ext i j t
  simp only [of_apply, coeff_mk, RingHom.mapMatrix_apply, map_apply, coeff_mul_C, coeff_X_pow, Pi.zero_apply, zero_add]
  split_ifs with q <;> simp [q]
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
