import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

universe u

open scoped IsMulCommutative

namespace PadicSections
namespace V

section
variable {L S : Type*} [Field L] [CommRing S] [Algebra L S] {R : Subring L} {m : ℕ}

def PolyCombination (x : S) (om : Fin (m + 1) → S) (p : Fin (m + 1) → Polynomial R) : S :=
  ∑ k, (p k).eval₂ ((algebraMap L S).comp R.subtype) x * om k

theorem polyCombination_zero (x : S) (om : Fin (m + 1) → S)
    (hind : LinearIndependent L (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2))
    (p : Fin (m + 1) → Polynomial R) (h : PolyCombination x om p = 0) : p = 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ k, (p k).natDegree < N :=
    ⟨(Finset.univ.sup fun k => (p k).natDegree) + 1, fun k =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (p k).natDegree) (Finset.mem_univ k))⟩
  have key := linearIndependent_iff'.1 hind (Finset.range N ×ˢ Finset.univ)
    (fun a => ((p a.2).coeff a.1 : L)) (by
      rw [Finset.sum_product_right, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval₂_eq_sum_range' _ (hN k), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Algebra.smul_def, mul_assoc])
  funext k
  refine Polynomial.ext fun a => ?_
  simp only [Pi.zero_apply, Polynomial.coeff_zero]
  by_cases ha : a < N
  · have := key (a, k) (by simp [ha])
    exact_mod_cast this
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN k) (not_lt.1 ha))

theorem polyCombination_inj (x : S) (om : Fin (m + 1) → S)
    (hind : LinearIndependent L (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2))
    (p q : Fin (m + 1) → Polynomial R) (h : PolyCombination x om p = PolyCombination x om q) : p = q := by
  have h0 : PolyCombination x om (p - q) = 0 := by
    unfold PolyCombination at h ⊢
    simp only [Pi.sub_apply, Polynomial.eval₂_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.1 (polyCombination_zero x om hind _ h0)

theorem polyCombination_eq {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S}
    {om : Fin (m + 1) → S} (hrel : SatisfiesMulTable ((algebraMap L S).comp R.subtype) c x om)
    (i j : Fin (m + 1)) : PolyCombination x om (c i j) = om i * om j :=
  (hrel.2 i j).symm

theorem polyCombination_single (x : S) (om : Fin (m + 1) → S) (j : Fin (m + 1)) :
    PolyCombination x om (fun k => if k = j then (1 : Polynomial R) else 0) = om j := by
  unfold PolyCombination
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem polyCombination_mulL {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S}
    {om : Fin (m + 1) → S} (hrel : SatisfiesMulTable ((algebraMap L S).comp R.subtype) c x om)
    (i : Fin (m + 1)) (a : Fin (m + 1) → Polynomial R) :
    PolyCombination x om (fun r => ∑ k, c i k r * a k) = om i * PolyCombination x om a := by
  unfold PolyCombination
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show om i * ((a k).eval₂ ((algebraMap L S).comp R.subtype) x * om k) =
    (a k).eval₂ ((algebraMap L S).comp R.subtype) x * (om i * om k) by ring, hrel.2 i k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem polyCombination_mulR {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S}
    {om : Fin (m + 1) → S} (hrel : SatisfiesMulTable ((algebraMap L S).comp R.subtype) c x om)
    (s : Fin (m + 1)) (a : Fin (m + 1) → Polynomial R) :
    PolyCombination x om (fun r => ∑ k, a k * c k s r) = PolyCombination x om a * om s := by
  unfold PolyCombination
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (a k).eval₂ ((algebraMap L S).comp R.subtype) x * om k * om s =
    (a k).eval₂ ((algebraMap L S).comp R.subtype) x * (om k * om s) by ring, hrel.2 k s,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem mulTable_unit_comm_assoc_of_linearIndependent {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R} {x : S}
    {om : Fin (m + 1) → S} (hrel : SatisfiesMulTable ((algebraMap L S).comp R.subtype) c x om)
    (hind : LinearIndependent L (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)) :
    (∀ j k, c 0 j k = if k = j then 1 else 0) ∧ (∀ i k, c i 0 k = if k = i then 1 else 0) ∧
    (∀ i l j r, ∑ k, c i k r * c l j k = ∑ k, c l k r * c i j k) ∧
    (∀ i j s r, ∑ t, c i t r * c j s t = ∑ k, c i j k * c k s r) := by
  have inj := polyCombination_inj (R := R) x om hind
  refine ⟨fun j k => congrFun (inj (c 0 j) (fun k => if k = j then 1 else 0) ?_) k,
    fun i k => congrFun (inj (c i 0) (fun k => if k = i then 1 else 0) ?_) k,
    fun i l j r => congrFun (inj (fun r => ∑ k, c i k r * c l j k)
      (fun r => ∑ k, c l k r * c i j k) ?_) r,
    fun i j s r => congrFun (inj (fun r => ∑ t, c i t r * c j s t)
      (fun r => ∑ k, c i j k * c k s r) ?_) r⟩
  · rw [polyCombination_eq hrel, polyCombination_single, hrel.1, one_mul]
  · rw [polyCombination_eq hrel, polyCombination_single, hrel.1, mul_one]
  · rw [polyCombination_mulL hrel, polyCombination_mulL hrel, polyCombination_eq hrel, polyCombination_eq hrel]
    ring
  · rw [polyCombination_mulL hrel, polyCombination_mulR hrel, polyCombination_eq hrel, polyCombination_eq hrel]
    ring

end

section
variable {K : Type*} [Field K] {m : ℕ}

def TableMulMatrix (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) (i : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K) :=
  Matrix.of fun r j => c i j r

def ScalarXMatrix (K : Type*) [Field K] (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K) :=
  algebraMap (Polynomial K) _ Polynomial.X

def TableMatrixSet (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) :
    Set (Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) :=
  insert (ScalarXMatrix K m) (Set.range (TableMulMatrix c))

theorem algebraMap_matrix_mul_apply (P : Polynomial K) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K))
    (r s : Fin (m + 1)) :
    (algebraMap (Polynomial K) (Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) P * A) r s =
      P * A r s := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
  rfl

theorem tableMatrixSet_mul_comm (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (h1 : ∀ i l j r, ∑ k, c i k r * c l j k = ∑ k, c l k r * c i j k) :
    ∀ a ∈ TableMatrixSet c, ∀ b ∈ TableMatrixSet c, a * b = b * a := by
  have hX : ∀ b : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K),
      ScalarXMatrix K m * b = b * ScalarXMatrix K m := fun b => Algebra.commutes _ b
  rintro a (rfl | ⟨i, rfl⟩) b (rfl | ⟨l, rfl⟩)
  · rfl
  · exact hX _
  · exact (hX _).symm
  · refine Matrix.ext fun r j => ?_
    simp only [TableMulMatrix, Matrix.mul_apply, Matrix.of_apply]
    exact h1 i l j r

theorem tableMulMatrix_zero (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (h0 : ∀ j k, c 0 j k = if k = j then 1 else 0) : TableMulMatrix c 0 = 1 := by
  ext r j
  simp only [TableMulMatrix, Matrix.of_apply, Matrix.one_apply, h0]

theorem tableMulMatrix_mul (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (h3 : ∀ i j s r, ∑ t, c i t r * c j s t = ∑ k, c i j k * c k s r) (i j : Fin (m + 1)) :
    TableMulMatrix c i * TableMulMatrix c j =
      ∑ k, algebraMap (Polynomial K) _ (c i j k) * TableMulMatrix c k := by
  refine Matrix.ext fun r s => ?_
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [algebraMap_matrix_mul_apply, TableMulMatrix, Matrix.of_apply]
  exact h3 i j s r

theorem eval_scalarXMatrix_eq_algebraMap (P : Polynomial K) :
    P.eval₂ (algebraMap K (Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K))) (ScalarXMatrix K m) =
      algebraMap (Polynomial K) _ P :=
  Polynomial.eval₂_algebraMap_X P
    (IsScalarTower.toAlgHom K (Polynomial K) (Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)))

theorem linearIndependent_mulTableMonomial_of_identities (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (h0 : ∀ j k, c 0 j k = if k = j then 1 else 0) (h0' : ∀ i k, c i 0 k = if k = i then 1 else 0)
    (h1 : ∀ i l j r, ∑ k, c i k r * c l j k = ∑ k, c l k r * c i j k)
    (h3 : ∀ i j s r, ∑ t, c i t r * c j s t = ∑ k, c i j k * c k s r) :
    LinearIndependent K (MulTableMonomial K m c) := by
  classical
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin K (tableMatrixSet_mul_comm c h1)
  let f : MulTableVar m → Algebra.adjoin K (TableMatrixSet c) := fun v => match v with
    | none => ⟨ScalarXMatrix K m, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    | some i => ⟨TableMulMatrix c i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  let Φ : MvPolynomial (MulTableVar m) K →ₐ[K] Algebra.adjoin K (TableMatrixSet c) := MvPolynomial.aeval f
  let V := (Algebra.adjoin K (TableMatrixSet c)).val.comp Φ
  have hVX : ∀ v, V (MvPolynomial.X v) = (f v : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) :=
    fun v => by simp [V, Φ]
  have hVC : ∀ P : Polynomial K, V (P.eval₂ MvPolynomial.C (MvPolynomial.X none)) =
      algebraMap (Polynomial K) _ P := by
    intro P
    have h := Polynomial.hom_eval₂ P MvPolynomial.C V.toRingHom (MvPolynomial.X none)
    have hc : V.toRingHom.comp MvPolynomial.C = algebraMap K _ := by
      refine RingHom.ext fun a => ?_
      show V (MvPolynomial.C a) = _
      rw [← MvPolynomial.algebraMap_eq]
      exact V.commutes a
    rw [hc] at h
    exact h.trans (by
      rw [show V.toRingHom (MvPolynomial.X none) = ScalarXMatrix K m from hVX none]
      exact eval_scalarXMatrix_eq_algebraMap P)
  have hker : ∀ a ∈ MulTableRelations K m c, Φ a = 0 := by
    have hle : MulTableRelations K m c ≤ RingHom.ker Φ := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨⟨i, j⟩, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker] <;> apply Subtype.ext
      · show V _ = 0
        rw [map_sub, map_one, hVX]
        exact sub_eq_zero.2 (tableMulMatrix_zero c h0)
      · show V _ = 0
        rw [map_sub, map_mul, map_sum, hVX, hVX]
        simp only [map_mul, hVC, hVX]
        exact sub_eq_zero.2 (tableMulMatrix_mul c h3 i j)
    exact fun a ha => hle ha
  let Ψ := Ideal.Quotient.liftₐ (MulTableRelations K m c) Φ hker
  let G : MulTableRing K m c →ₗ[K] (Fin (m + 1) → Polynomial K) :=
    { toFun := fun q k => ((Ψ q : Algebra.adjoin K (TableMatrixSet c)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) k 0
      map_add' := by intro a b; funext k; simp
      map_smul' := by intro a q; funext k; simp }
  refine LinearIndependent.of_comp G ?_
  have hG : G ∘ MulTableMonomial K m c = fun a : ℕ × Fin (m + 1) => Pi.single a.2 (Polynomial.X ^ a.1) := by
    funext a k
    obtain ⟨a, i⟩ := a
    show V (MvPolynomial.X none ^ a * MvPolynomial.X (some i)) k 0 = _
    rw [map_mul, map_pow, hVX, hVX]
    show (ScalarXMatrix K m ^ a * TableMulMatrix c i) k 0 = _
    rw [ScalarXMatrix, ← map_pow, algebraMap_matrix_mul_apply]
    simp only [TableMulMatrix, Matrix.of_apply, h0', Pi.single_apply]
    split_ifs <;> simp
  rw [hG]
  have hb := (Pi.basis fun _ : Fin (m + 1) => Polynomial.basisMonomials K).linearIndependent
  have hinj : Function.Injective (fun a : ℕ × Fin (m + 1) => (⟨a.2, a.1⟩ : Σ _ : Fin (m + 1), ℕ)) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have h2 : (fun a : ℕ × Fin (m + 1) => Pi.single a.2 (Polynomial.X ^ a.1)) =
      (Pi.basis fun _ : Fin (m + 1) => Polynomial.basisMonomials K) ∘
        (fun a : ℕ × Fin (m + 1) => (⟨a.2, a.1⟩ : Σ _ : Fin (m + 1), ℕ)) := by
    funext a
    simp [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  rw [h2]
  exact hb.comp _ hinj

end

theorem table_monomials_linearIndependent : PadicSections.V.MulTableMonomialsIndependent.{u} := by
  intro L FL _ _ _ T D K _ φ
  obtain ⟨h0, h0', h1, h3⟩ := mulTable_unit_comm_assoc_of_linearIndependent D.rel D.indep
  refine linearIndependent_mulTableMonomial_of_identities _ ?_ ?_ ?_ ?_
  · intro j k
    rw [h0 j k]
    split_ifs <;> simp
  · intro i k
    rw [h0' i k]
    split_ifs <;> simp
  · intro i l j r
    have := congrArg (Polynomial.map φ) (h1 i l j r)
    simpa only [Polynomial.map_sum, Polynomial.map_mul] using this
  · intro i j s r
    have := congrArg (Polynomial.map φ) (h3 i j s r)
    simpa only [Polynomial.map_sum, Polynomial.map_mul] using this

end V
end PadicSections
