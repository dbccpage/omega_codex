import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.CornerBlock
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLocalConstancy
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

def T (n r : ℕ) (s : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Matrix.of fun i j => if h : i.val < r then Q.σ.symm (s ⟨i.val + (n - r), by have := i.isLt; omega⟩ j) else 0

theorem M_row {n r : ℕ} (h2 : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) (bM : InertMiddleCoordinates n r → Q.y.K)
    (bF : OffBlockIndex n r → Q.x.K) (i : Fin n) (hi : n - r ≤ i.val) (j : Fin n) :
    (Q.ul n a * Q.yU n r bM bF) i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  have e : ∀ k : Fin n, Q.ul n a i k = if i = k then 1 else 0 := fun k => cornerBlock_apply_of_not_lt Q a i k (by omega)
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hij : i = j
  · subst hij; simp [yU]
  · simp only [yU, Matrix.of_apply]
    rw [if_neg hij, if_neg hij, dif_neg (fun h => h.2.2 hi)]

theorem cornerBlock_mul_inv {n r : ℕ} (hr : r ≤ n) (a : Q.x.G r) : Q.ul n a.val * Q.ul n (a⁻¹).val = 1 := by
  rw [← cornerBlock_mul Q hr, a.mul_inv, cornerBlock_one]

theorem cornerBlock_inv_mul {n r : ℕ} (hr : r ≤ n) (a : Q.x.G r) : Q.ul n (a⁻¹).val * Q.ul n a.val = 1 := by
  rw [← cornerBlock_mul Q hr, a.inv_mul, cornerBlock_one]

theorem det_yU_eq_one {n r : ℕ} (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) : (Q.yU n r bM bF).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [yU]
  · intro i j hij
    have hij' : j < i := hij
    simp only [yU, Matrix.of_apply]
    rw [if_neg (ne_of_lt hij').symm, dif_neg (fun h => absurd h.1 (not_lt.2 hij'.le))]

theorem M_inv {n r : ℕ} (hr : r ≤ n) (a : Q.x.G r) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K) :
    (Q.ul n a.val * Q.yU n r bM bF) * (Q.ul n a.val * Q.yU n r bM bF)⁻¹ = 1 := by
  have h : (Q.ul n a.val).det * (Q.ul n (a⁻¹).val).det = 1 := by
    rw [← Matrix.det_mul, cornerBlock_mul_inv Q hr, Matrix.det_one]
  exact Matrix.mul_nonsing_inv _ (by rw [Matrix.det_mul, det_yU_eq_one, mul_one]; exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one h))

theorem act_row {n r : ℕ} (h2 : 2 * r ≤ n) (a : Q.x.G r) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K)
    (i : Fin n) (hi : i.val < r) (j : Fin n) :
    Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r bM bF) ⟨i.val + (n - r), by have := i.isLt; omega⟩ j =
      Q.σ ((Q.ul n a.val * Q.yU n r bM bF) i j) := by
  have hr : r ≤ n := by omega
  set M := Q.ul n a.val * Q.yU n r bM bF with hM
  set i' : Fin n := ⟨i.val + (n - r), by have := i.isLt; omega⟩ with hi'
  have e1 : ∀ l, (M⁻¹ * Q.s0 n r) i' l = Q.s0 n r i' l := by
    intro l
    rw [Matrix.mul_apply]
    have e0 := inv_row M M⁻¹ (M_inv Q hr a bM bF) i' (M_row Q h2 a.val bM bF i' (by simp [hi'])) 
    simp only [e0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∀ l : Fin n, Q.s0 n r i' l = if l = i then 1 else 0 := by
    intro l
    simp only [s0, Matrix.of_apply, hi']
    rw [if_neg (by omega), if_pos (by omega)]
    by_cases hl : l = i
    · subst hl; simp
    · rw [if_neg hl, if_neg (fun h => hl (Fin.ext (by omega)))]
  unfold act
  rw [Matrix.mul_apply]
  simp only [e1, e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem T_act {n r : ℕ} (h2 : 2 * r ≤ n) (a : Q.x.G r) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K)
    (i j : Fin n) (hi : i.val < r) :
    T Q n r (Q.act (Q.s0 n r) (Q.ul n a.val * Q.yU n r bM bF)) i j = (Q.ul n a.val * Q.yU n r bM bF) i j := by
  simp only [T, Matrix.of_apply]
  rw [dif_pos hi, act_row Q h2 a bM bF i hi j]
  exact Q.σ.symm_apply_apply _

theorem conjMatrix_map_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  refine Matrix.ext fun i j => ?_
  simp only [entrywiseConjugate, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem act_mul {n : ℕ} (s A h : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s (A * h) = Q.act (Q.act s A) h := by
  simp only [act, Matrix.mul_inv_rev, conjMatrix_map_mul, Matrix.mul_assoc]

theorem gen {n r : ℕ} (h2 : 2 * r ≤ n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (V : Set (Matrix (Fin n) (Fin n) Q.x.K))
    (hV : ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s) (c e : Q.x.G r) (bM : InertMiddleCoordinates n r → Q.y.K) (bF : OffBlockIndex n r → Q.x.K)
    (hin : 1 + (Q.ul n e.val - 1) * Q.ul n (c⁻¹).val *
      T Q n r (Q.act (Q.s0 n r) (Q.ul n c.val * Q.yU n r bM bF)) ∈ V) :
    Φ (Q.act (Q.s0 n r) (Q.ul n (c * e).val * Q.yU n r bM bF)) =
      Φ (Q.act (Q.s0 n r) (Q.ul n c.val * Q.yU n r bM bF)) := by
  have hr : r ≤ n := by omega
  have k1 : (Q.ul n e.val - 1) * Q.ul n (c⁻¹).val * T Q n r (Q.act (Q.s0 n r) (Q.ul n c.val * Q.yU n r bM bF)) =
      (Q.ul n e.val - 1) * Q.yU n r bM bF := by
    rw [mul_eq_of_rows (r := r) _ _ (Q.ul n c.val * Q.yU n r bM bF) (D_col Q e.val (c⁻¹).val)
      (fun k j hk => T_act Q h2 c bM bF k j hk), Matrix.mul_assoc, ← Matrix.mul_assoc (Q.ul n (c⁻¹).val),
      cornerBlock_inv_mul Q hr, Matrix.one_mul]
  have hD : Q.ul n e.val = 1 + (Q.ul n e.val - 1) := by abel
  have key : Q.ul n (c * e).val * Q.yU n r bM bF =
      (Q.ul n c.val * Q.yU n r bM bF) * (1 + (Q.ul n e.val - 1) * Q.yU n r bM bF) := by
    calc Q.ul n (c * e).val * Q.yU n r bM bF = Q.ul n c.val * (Q.ul n e.val * Q.yU n r bM bF) := by
          rw [Units.val_mul, cornerBlock_mul Q hr, Matrix.mul_assoc]
      _ = Q.ul n c.val * (Q.yU n r bM bF + (Q.ul n e.val - 1) * Q.yU n r bM bF) := by
          conv_lhs => rw [hD]
          rw [Matrix.add_mul, Matrix.one_mul]
      _ = _ := by
          symm
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc (Q.ul n c.val) (Q.yU n r bM bF),
            ← Matrix.mul_assoc (Q.yU n r bM bF), yU_mul_ul_sub_one]
          exact (Matrix.mul_add _ _ _).symm
  rw [k1] at hin
  rw [key, act_mul, hV _ _ hin]

end ArtinGaloisProofs.SliceLocalConstancy
