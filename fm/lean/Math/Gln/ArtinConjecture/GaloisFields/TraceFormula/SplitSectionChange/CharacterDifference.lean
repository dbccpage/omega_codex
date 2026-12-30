import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.ArgumentsAgree
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
variable (q : W6 Q.x.K n r j) (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K)) (x : PP r Q.x.K)

theorem sY_a0_self_eq_zero : sY n r j (2 * Q.dv) x (a0 Q (q, ζ)) j = 0 := sY_eq_zero_of_lt_succ _ x _ (by omega)

include hr hj in
theorem first_section_superdiag_pred_eq_add (i c : Fin n) (h : (i : ℕ) + 1 = c) :
    Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1 (Tm Q hr hj (x, (q, ζ))).2.2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2 i c =
    Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 i c +
      (if (i : ℕ) = j - 1 then v1 n r j x (a0 Q (q, ζ)) j + mm n r j (2 * Q.dv) x (a0 Q (q, ζ)) j else 0) := by
  have hc := c.isLt
  rw [factoredUnipotentSection_apply2 Q (j - 1) (by omega), factoredUnipotentSection_apply2 Q j hr.le]
  simp only [tY1 Q hr hj x (q, ζ), tX Q hr hj x (q, ζ), tZ1 Q hr hj x (q, ζ)]
  have e1 : FlatFirstColumnEntry n r j (a0 Q (q, ζ)) i c = 0 := flatFirstColumnEntry_eq_zero _ (by omega)
  have e2 : (∑ b : Fin n, (if r ≤ (i : ℕ) ∧ (i : ℕ) < j - 1 ∧ (b : ℕ) < r then
      FX n r j (a0 Q (q, ζ)) i b + dX n r j (2 * Q.dv) x (a0 Q (q, ζ)) i b else 0) * FlatFirstColumnEntry n r j (a0 Q (q, ζ)) b c) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      split_ifs
      · rw [flatFirstColumnEntry_eq_zero _ (by omega), mul_zero]
      · rw [zero_mul]
  have e3 : lowerLeftBlockEntry q.1 i c = 0 := lowerLeftBlockEntry_eq_zero _ _ _ (by omega)
  have e4 : upperRightBlockEntry (n := n) q.2.2.1.2 i c = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
  have e5 : (∑ b : Fin n, lowerLeftBlockEntry q.1 i b * upperRightBlockEntry (n := n) q.2.2.1.2 b c) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      by_cases hb : r ≤ (i : ℕ) ∧ (i : ℕ) < j ∧ (b : ℕ) < r
      · rw [upperRightBlockEntry_eq_zero _ _ _ (by omega), mul_zero]
      · rw [lowerLeftBlockEntry_eq_zero _ _ _ hb, zero_mul]
  rw [e1, e2, e3, e4, e5, if_neg (by omega)]
  rw [← flatFirstUpperEntry_eq_add Q q ζ]
  have e6 : ¬ (r ≤ (i : ℕ) ∧ (i : ℕ) < c ∧ (c : ℕ) < n) → FlatFirstUpperEntry n r j (a0 Q (q, ζ)) i c = 0 := fun h' => flatFirstUpperEntry_eq_zero _ h'
  unfold shearIncrementEntry
  by_cases hij : (i : ℕ) = j - 1
  · have hcj : (c : ℕ) = j := by omega
    rw [hcj, sY_a0_self_eq_zero Q q ζ x]
    rw [hcj] at e6
    split_ifs <;> (try (exfalso; omega)) <;> ring
  · by_cases hY : r ≤ (i : ℕ) ∧ (i : ℕ) < c ∧ (c : ℕ) < n
    · split_ifs <;> (try (exfalso; omega)) <;> ring
    · rw [e6 hY]
      split_ifs <;> (try (exfalso; omega)) <;> ring

include hj in
theorem baseCorrectionSum_level_eq_zero (tw : Q.x.K) (a : FlatSectionIndex n r j → Q.x.K) : sK n r j tw x a j = 0 :=
  Finset.sum_eq_zero fun b _ => by
    split_ifs
    · rw [flatSecondUpperEntry_eq_zero hj a (by omega), mul_zero]
    · rw [zero_mul]

include hr hj in
theorem second_section_superdiag_pred_eq_add (i c : Fin n) (h : (i : ℕ) + 1 = c) :
    Q.factoredUnipotentSection n r (j - 1) 0 0 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2 i c =
    Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 i c + (if (i : ℕ) = j - 1 then
      (if n - r ≤ j then v2 n r j x (a0 Q (q, ζ)) j + mm n r j (2 * Q.dv) x (a0 Q (q, ζ)) j else 0) else 0) := by
  have hc := c.isLt
  rw [factoredUnipotentSection_apply2 Q (j - 1) (by omega), factoredUnipotentSection_apply2 Q j hr.le]
  simp only [lowerLeftBlockEntry_zero, deltaCoordEntry_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    tK2 Q hr hj x (q, ζ), tZ2 Q hr hj x (q, ζ)]
  have e1 : FlatSecondColumnEntry n r j (a0 Q (q, ζ)) i c = 0 := flatSecondColumnEntry_eq_zero _ (by omega)
  have e4 : upperRightBlockEntry (n := n) q.2.2.2.2 i c = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
  rw [e1, e4, ← flatSecondUpperEntry_eq_baseCoordEntry Q q ζ]
  have e6 : ¬ (j ≤ (i : ℕ) ∧ (i : ℕ) < c ∧ (c : ℕ) < n ∧ n - r ≤ c) → FlatSecondUpperEntry n r j (a0 Q (q, ζ)) i c = 0 :=
    fun h' => flatSecondUpperEntry_eq_zero hj _ h'
  by_cases hij : (i : ℕ) = j - 1
  · have hcj : (c : ℕ) = j := by omega
    rw [hcj] at e6 ⊢
    rw [e6 (by omega)]
    unfold t2
    rw [baseCorrectionSum_level_eq_zero Q hj x]
    split_ifs <;> (try (exfalso; omega)) <;> ring
  · by_cases hK : j ≤ (i : ℕ) ∧ (i : ℕ) < c ∧ (c : ℕ) < n ∧ n - r ≤ c
    · split_ifs <;> (try (exfalso; omega)) <;> ring
    · rw [e6 hK]
      split_ifs <;> (try (exfalso; omega)) <;> ring

theorem sum_superdiagonal_ite_eq {K : Type} [AddCommMonoid K] (hj1 : 1 ≤ j) (A : K) :
    (∑ i : Fin n, ∑ c : Fin n, if (i : ℕ) + 1 = c then (if (i : ℕ) = j - 1 then A else 0) else 0) =
      if j < n then A else 0 := by
  by_cases hjn : j < n
  · rw [if_pos hjn, Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · rw [Finset.sum_eq_single ⟨j, hjn⟩]
      · simp [show j - 1 + 1 = j by omega]
      · intro c _ hc
        rw [if_neg]
        intro h'
        exact hc (Fin.ext (by simp only at h' ⊢; omega))
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg fun h' => hi (Fin.ext h'), ite_self]
    · simp
  · rw [if_neg hjn]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
    have := c.isLt
    split_ifs <;> first | rfl | (exfalso; omega)

theorem conj_psi (a : Q.x.K) : conj ((Q.D.ψ a : ℂ)) = (Q.D.ψ (-a) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
theorem psi_mul (a b : Q.x.K) : (Q.D.ψ a : ℂ) * (Q.D.ψ b : ℂ) = (Q.D.ψ (a + b) : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem sum_extend_mul_extend (hrn : r ≤ n) (u v : Fin r → Q.x.K) :
    (∑ b : Fin n, xp u b * xp v b) = ∑ i : Fin r, u i * v i := by
  have e : (∑ i : Fin r, u i * v i) = ∑ i : Fin r, xp u i * xp v i :=
    Finset.sum_congr rfl fun i _ => by simp [xp, i.isLt]
  rw [e, Fin.sum_univ_eq_sum_range (fun b => xp u b * xp v b) n,
    Fin.sum_univ_eq_sum_range (fun b => xp u b * xp v b) r]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hrn) fun b hb hb' => ?_
  simp only [Finset.mem_range] at hb hb'
  rw [xp_eq_zero_of_not_lt hb', zero_mul]

end ArtinGaloisProofs.TriangularShearMeasure
