import Gln.ForMathlib.Compatibility02.Lemmas

variable {K ι : Type*} [Field K]

open Matrix in
theorem Module.Basis.exists_pivot_apply_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] (x : Basis ι K V) {π : V → Dual K V}
    (pivot : ∀ y ≠ 0, π y y ≠ 0) :
    ∃ z : Basis ι K V, (∀ i, ∀ j ≥ i, x.repr (z i) j = x.repr (x i) j) ∧ x.det z = 1 ∧
      ∀ i, ∀ j < i, π (z j) (z i) = 0 := by
  have eliminate (s : Finset ι) :
      ∃ z : ι → V, (∀ i, ∀ j ≥ i, x.repr (z i) j = x.repr (x i) j) ∧
        ∀ j ∈ s, ∀ i > j, π (z j) (z i) = 0 := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨x, by simp⟩
    | insert k s largest ih =>
    obtain ⟨z, entry, later⟩ := ih
    have ne : π (z k) (z k) ≠ 0 := pivot _ fun zero ↦ by simpa [zero] using entry k k
    let y (i) := if k < i then (π (z k) (z i) / π (z k) (z k)) • z k else 0
    have unchanged (i j) (le : j ≥ i) : x.repr (z i - y i) j = x.repr (x i) j := by
      have zero (lt : k < i) : x.repr (z k) j = 0 := by
        simp [entry k j (lt.le.trans le), (lt.trans_le le).ne]
      by_cases lt : k < i <;> simp [y, lt, zero, entry i j le]
    have new (i) (lt : k < i) : π (z k - y k) (z i - y i) = 0 := by simp [y, lt, ne]
    have old (j) (hj : j ∈ s) (i) (lt : j < i) : π (z j - y j) (z i - y i) = 0 := by
      simp [y, (largest j hj).not_gt, apply_ite, later j hj i lt, later j hj k (largest j hj)]
    exact ⟨z - y, unchanged, (s.forall_mem_insert ..).2 ⟨new, old⟩⟩
  obtain ⟨z, entry, later⟩ := eliminate .univ
  have triangular : (x.toMatrix z).IsUpperTriangular :=
    fun i j (lt : j < i) ↦ (entry j i lt.le).trans (by simp [lt.ne])
  have det_eq : x.det z = 1 := by
    simp [det_apply, det_of_isUpperTriangular triangular, toMatrix_apply, entry]
  obtain ⟨independent, spans⟩ := x.is_basis_iff_det.2 (det_eq ▸ isUnit_one)
  rw [← coe_mk independent spans.ge] at entry det_eq later
  exact ⟨_, entry, det_eq, fun i j ↦ later j (by simp) i⟩

theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]

theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [LinearOrder α] [Fintype ι]
    [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ level) _).det_congr fun i j le => ?_
  have : level i ≤ level j := le
  grind [diagonal_apply]
