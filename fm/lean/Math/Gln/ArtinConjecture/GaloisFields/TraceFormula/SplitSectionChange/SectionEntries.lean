import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionStep.MatrixCoordinates
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.SecondEntrywiseIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
variable (q : W6 Q.x.K n r j) (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K))

theorem FX_a0_eq_accX (i k : ℕ) : FX n r j (a0 Q (q, ζ)) i k = lowerLeftBlockEntry q.1 i k := rfl
theorem flatFirstUpperEntry_eq_add (i c : ℕ) : FlatFirstUpperEntry n r j (a0 Q (q, ζ)) i c = deltaCoordEntry q.2.1 i c + baseCoordEntry q.2.2.1.1 i c := rfl
theorem flatSecondUpperEntry_eq_baseCoordEntry (i c : ℕ) : FlatSecondUpperEntry n r j (a0 Q (q, ζ)) i c = baseCoordEntry q.2.2.2.1 i c := rfl
theorem flatFirstColumnEntry_eq_ite (i c : ℕ) : FlatFirstColumnEntry n r j (a0 Q (q, ζ)) i c = if c = j then xp ζ.1 i else upperRightBlockEntry (n := n) q.2.2.1.2 i c := rfl
theorem flatSecondColumnEntry_eq_ite (i c : ℕ) : FlatSecondColumnEntry n r j (a0 Q (q, ζ)) i c = if c = j then xp ζ.2 i else upperRightBlockEntry (n := n) q.2.2.2.2 i c := rfl

theorem lowerLeftBlockEntry_const_zero {m : ℕ} (i c : ℕ) : lowerLeftBlockEntry (m := m) (r := r) (fun _ => (0 : Q.x.K)) i c = 0 := by
  unfold lowerLeftBlockEntry; split_ifs <;> rfl
theorem deltaCoordEntry_const_zero {m : ℕ} (i c : ℕ) : deltaCoordEntry (n := n) (m := m) (r := r) (fun _ => (0 : Q.x.K)) i c = 0 := by
  unfold deltaCoordEntry; split_ifs <;> rfl

include hr in
theorem nCol_sum (A : Matrix (Fin n) (Fin n) Q.x.K) (v : Fin r → Q.x.K) (i c : Fin n) :
    (A * upperUnipotentColumn n r j v) i c = A i c + if (c : ℕ) = j then ∑ e : Fin n, A i e * xp v e else 0 := by
  rw [Matrix.mul_apply]
  simp only [colUnipotent_apply Q n r j hr, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  split_ifs with h
  · refine Finset.sum_congr rfl fun e _ => ?_
    unfold xp
    by_cases he : (e : ℕ) < r
    · rw [dif_pos ⟨h, he⟩, dif_pos he]
    · rw [dif_neg (by tauto), dif_neg he, mul_zero]
  · exact Finset.sum_eq_zero fun e _ => by rw [dif_neg (by tauto), mul_zero]

include hr hj in
theorem nRow_sum (A : Matrix (Fin n) (Fin n) Q.x.K) (v : Fin r → Q.x.K) (i c : Fin n) :
    (A * lowerUnipotentRow n r j v) i c = A i c + A i ⟨j - 1, by omega⟩ * xp v c := by
  rw [Matrix.mul_apply]
  simp only [rowUnipotent_apply Q n r j hr, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
  · unfold xp
    by_cases hc : (c : ℕ) < r
    · rw [dif_pos ⟨by simp only; omega, hc⟩, dif_pos hc]
    · rw [dif_neg (by tauto), dif_neg hc, mul_zero]
  · intro b _ hb
    rw [dif_neg fun h => hb (Fin.ext (by simp only; omega)), mul_zero]
  · simp

theorem factoredUnipotentSection_apply2 (m : ℕ) (hm : r ≤ m) (X : Fin (m - r) × Fin r → Q.x.K) (yd : QL.TYd n r m → Q.x.K)
    (yk : QL.TYk n r m → Q.x.K) (z : Fin r × Fin (n - m - 1) → Q.x.K) (i c : Fin n) :
    Q.factoredUnipotentSection n r m X yd yk z i c = (if (i : ℕ) = c then 1 else 0) + (deltaCoordEntry yd i c + baseCoordEntry yk i c) + lowerLeftBlockEntry X i c +
      upperRightBlockEntry z i c + ∑ b : Fin n, lowerLeftBlockEntry X i b * upperRightBlockEntry z b c := by
  simp only [factoredUnipotentSection_apply Q n r m hm, Fin.val_inj]; ring

theorem sum_ite_val {K : Type} [AddCommMonoid K] (i : Fin n) (f : ℕ → K) :
    (∑ e : Fin n, if (i : ℕ) = e then f e else 0) = f i := by
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun h => hb (Fin.ext h.symm)) (by simp)]
  simp

theorem lowerLeftBlockEntry_zero {m : ℕ} (i c : ℕ) : lowerLeftBlockEntry (0 : Fin (m - r) × Fin r → Q.x.K) i c = 0 := by
  unfold lowerLeftBlockEntry; split_ifs <;> rfl
theorem deltaCoordEntry_zero {m : ℕ} (i c : ℕ) : deltaCoordEntry (0 : QL.TYd n r m → Q.x.K) i c = 0 := by
  unfold deltaCoordEntry; split_ifs <;> rfl

include hr in
theorem factoredUnipotentSection_apply_mul (i e : Fin n) : Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 i e * xp ζ.1 e =
    (if (i : ℕ) = e then xp ζ.1 e else 0) + lowerLeftBlockEntry q.1 i e * xp ζ.1 e := by
  by_cases he : (e : ℕ) < r
  · rw [factoredUnipotentSection_apply2 Q j hr.le]
    have h1 : deltaCoordEntry q.2.1 i e = 0 := deltaCoordEntry_eq_zero _ _ _ (by omega)
    have h2 : baseCoordEntry q.2.2.1.1 i e = 0 := baseCoordEntry_eq_zero _ _ _ (by omega)
    have h3 : upperRightBlockEntry (n := n) q.2.2.1.2 i e = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
    have h4 : (∑ b : Fin n, lowerLeftBlockEntry q.1 i b * upperRightBlockEntry (n := n) q.2.2.1.2 b e) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [upperRightBlockEntry_eq_zero _ _ _ (by omega), mul_zero]
    rw [h1, h2, h3, h4]
    split_ifs <;> ring
  · rw [xp_eq_zero_of_not_lt he]; simp

include hr in
theorem g1_apply (i c : Fin n) :
    (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 * upperUnipotentColumn n r j ζ.1) i c = g1E (a0 Q (q, ζ)) i c := by
  rw [nCol_sum Q hr]
  unfold g1E
  simp only [FX_a0_eq_accX, flatFirstUpperEntry_eq_add, flatFirstColumnEntry_eq_ite]
  by_cases hcj : (c : ℕ) = j
  · simp only [if_pos hcj, factoredUnipotentSection_apply_mul Q hr q ζ, Finset.sum_add_distrib]
    rw [factoredUnipotentSection_apply2 Q j hr.le, sum_ite_val i (fun e => xp ζ.1 e)]
    have h3 : upperRightBlockEntry (n := n) q.2.2.1.2 i c = 0 := upperRightBlockEntry_eq_zero _ _ _ (by omega)
    have h4 : (∑ b : Fin n, lowerLeftBlockEntry q.1 i b * upperRightBlockEntry (n := n) q.2.2.1.2 b c) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [upperRightBlockEntry_eq_zero _ _ _ (by omega), mul_zero]
    rw [h3, h4]
    ring
  · simp only [if_neg hcj, add_zero]
    rw [factoredUnipotentSection_apply2 Q j hr.le]

include hr hj in
theorem h1_apply (x : PP r Q.x.K) (i c : Fin n) :
    (Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1 (Tm Q hr hj (x, (q, ζ))).2.2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2 * lowerUnipotentRow n r j x.1) i c =
      h1E (2 * Q.dv) x (a0 Q (q, ζ)) i c := by
  rw [nRow_sum Q hr hj, factoredUnipotentSection_apply2 Q (j - 1) (by omega), factoredUnipotentSection_apply2 Q (j - 1) (by omega)]
  simp only [tY1 Q hr hj x (q, ζ), tX Q hr hj x (q, ζ), tZ1 Q hr hj x (q, ζ)]
  unfold h1E Y1' X'
  have e1 : FlatFirstColumnEntry n r j (a0 Q (q, ζ)) i (j - 1) = 0 := flatFirstColumnEntry_eq_zero _ (by omega)
  have e2 : ∀ b : ℕ, FlatFirstColumnEntry n r j (a0 Q (q, ζ)) b (j - 1) = 0 := fun b => flatFirstColumnEntry_eq_zero _ (by omega)
  have e3 : shearIncrementEntry n r j (2 * Q.dv) x (a0 Q (q, ζ)) i (j - 1) = 0 := by
    unfold shearIncrementEntry; rw [if_neg (by omega), if_neg (by omega)]
  simp only [e1, e2, e3, mul_zero, Finset.sum_const_zero, add_zero]
  split_ifs <;> (try (exfalso; omega)) <;> ring

include hr in
theorem g2_apply (i c : Fin n) :
    (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 * upperUnipotentColumn n r j ζ.2) i c = secondSectionEntry (a0 Q (q, ζ)) i c := by
  have hu : ∀ i' e : Fin n, Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 i' e =
      (if (i' : ℕ) = e then 1 else 0) + baseCoordEntry q.2.2.2.1 i' e + upperRightBlockEntry (n := n) q.2.2.2.2 i' e := by
    intro i' e
    rw [factoredUnipotentSection_apply2 Q j hr.le]
    simp only [lowerLeftBlockEntry_zero, deltaCoordEntry_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [nCol_sum Q hr, hu]
  unfold secondSectionEntry
  simp only [flatSecondUpperEntry_eq_baseCoordEntry, flatSecondColumnEntry_eq_ite]
  by_cases hcj : (c : ℕ) = j
  · have hs : (∑ e : Fin n, Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 i e * xp ζ.2 e) = xp ζ.2 i := by
      rw [← sum_ite_val i (fun e => xp ζ.2 e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hu]
      by_cases he : (e : ℕ) < r
      · rw [baseCoordEntry_eq_zero _ _ _ (by omega), upperRightBlockEntry_eq_zero _ _ _ (by omega)]
        split_ifs <;> simp_all
      · rw [xp_eq_zero_of_not_lt he]; simp
    rw [if_pos hcj, if_pos hcj, hs, upperRightBlockEntry_eq_zero _ _ _ (by omega)]
    ring
  · rw [if_neg hcj, if_neg hcj, add_zero]

include hr hj in
theorem h2_apply (x : PP r Q.x.K) (i c : Fin n) :
    (Q.factoredUnipotentSection n r (j - 1) 0 0 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2 * lowerUnipotentRow n r j x.2) i c =
      h2E (2 * Q.dv) x (a0 Q (q, ζ)) i c := by
  rw [nRow_sum Q hr hj, factoredUnipotentSection_apply2 Q (j - 1) (by omega), factoredUnipotentSection_apply2 Q (j - 1) (by omega)]
  simp only [lowerLeftBlockEntry_zero, deltaCoordEntry_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    tK2 Q hr hj x (q, ζ), tZ2 Q hr hj x (q, ζ)]
  unfold h2E K2'
  have e1 : FlatSecondColumnEntry n r j (a0 Q (q, ζ)) i (j - 1) = 0 := flatSecondColumnEntry_eq_zero _ (by omega)
  simp only [e1, add_zero]
  split_ifs <;> (try (exfalso; omega)) <;> ring

end ArtinGaloisProofs.TriangularShearMeasure
