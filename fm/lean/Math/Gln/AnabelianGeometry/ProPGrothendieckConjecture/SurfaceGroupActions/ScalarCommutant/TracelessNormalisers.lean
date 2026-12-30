import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
section
variable {R n W T : Type} [CommRing R] [IsDomain R] [CharZero R] [Fintype n] [DecidableEq n]
theorem trace_prod_normalisers_eq_of_intertwiner (S : Set W) (a a' : W → Matrix n n R) (ir : ∀ B, ∃ s : R, s ≠ 0 ∧ s • B ∈ NonUnitalAlgebra.adjoin R (a '' S)) (Z : Matrix n n R) (z0 : Z ≠ 0)
    (z : ∀ w ∈ S, Z * a w = a' w * Z) (N N' : T → Matrix n n R) (l : List T)
    (h : ∀ x ∈ l, (N x).trace = 0 ∧ (N' x).trace = 0 ∧ ∀ u ∈ S, ∃ v ∈ S, a v = N x * a u - a u * N x ∧ a' v = N' x * a' u - a' u * N' x) :
    (l.map N).prod.trace = (l.map N').prod.trace := by
  have d : Z.det ≠ 0 := fun d => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
    have k : ∀ B ∈ NonUnitalAlgebra.adjoin R (a '' S), ∀ v, Z *ᵥ v = 0 → Z *ᵥ (B *ᵥ v) = 0 := fun B m => by
      induction m using NonUnitalAlgebra.adjoin_induction with
      | mem x m => obtain ⟨w, m, rfl⟩ := m; intro v e; rw [mulVec_mulVec, z w m, ← mulVec_mulVec, e, mulVec_zero]
      | add x y _ _ i j => intro v e; rw [add_mulVec, mulVec_add, i v e, j v e, add_zero]
      | zero => simp
      | mul x y _ _ i j => intro v e; rw [← mulVec_mulVec]; exact i _ (j v e)
      | smul r x _ i => intro v e; rw [smul_mulVec, mulVec_smul, i v e, smul_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
    refine z0 (Matrix.ext fun i k' => ?_)
    obtain ⟨s, s0, m⟩ := ir (single k' j 1)
    have := congrFun (k _ m v e) i
    rw [smul_mulVec, mulVec_smul, single_mulVec, one_mul] at this
    simpa [s0, show v j ≠ 0 from hj, mulVec, dotProduct, Function.update_apply] using this
  have c : ∀ {A B : Matrix n n R}, Z.det • A = Z.det • B → A = B := fun e => smul_right_injective _ d e
  have t : ∀ {A B : Matrix n n R}, (Z.adjugate * (Z * A - B * Z)).trace = Z.det * (A.trace - B.trace) := fun {A B} => by
    rw [mul_sub, trace_sub, ← mul_assoc, adjugate_mul, ← mul_assoc, trace_mul_cycle, mul_adjugate]
    simp [mul_sub]
  have q : ∀ x ∈ l, Z * N x = N' x * Z := fun x m => by
    obtain ⟨t1, t2, h⟩ := h x m
    obtain ⟨Y, y⟩ : ∃ Y, Y = Z.adjugate * (Z * N x - N' x * Z) := ⟨_, rfl⟩
    have y1 : Z * Y = Z.det • (Z * N x - N' x * Z) := by rw [y, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
    have k : ∀ B ∈ NonUnitalAlgebra.adjoin R (a '' S), B * Y = Y * B := fun B m => by
      induction m using NonUnitalAlgebra.adjoin_induction with
      | mem x m =>
        obtain ⟨u, m, rfl⟩ := m
        obtain ⟨v, mv, e, e'⟩ := h u m
        have r := z v mv
        have r' := z u m
        have : Z * (a u * Y) = Z * (Y * a u) := by
          rw [← mul_assoc, r', mul_assoc, ← mul_assoc Z, y1, mul_smul_comm, smul_mul_assoc]
          congr 1
          rw [e, e', mul_sub, sub_mul, ← mul_assoc Z (a u), r', mul_assoc (N' _), ← r'] at r
          simp only [mul_sub, sub_mul, mul_assoc] at r ⊢
          have r'' : Z * (a u * N x) = a' u * (Z * N x) := by rw [← mul_assoc, r', mul_assoc]
          linear_combination (norm := abel_nf) -r - r''
        refine c ?_
        simpa only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] using congrArg (Z.adjugate * ·) this
      | add x y _ _ i j => rw [add_mul, mul_add, i, j]
      | zero => simp
      | mul x y _ _ i j => rw [mul_assoc, j, ← mul_assoc, i, mul_assoc]
      | smul r x _ i => rw [smul_mul_assoc, mul_smul_comm, i]
    obtain ⟨s, e⟩ : Y ∈ Set.range (scalar n) := mem_range_scalar_iff_commute_single'.2 fun i j => by
      obtain ⟨s, s0, m⟩ := ir (single i j 1)
      have := k _ m
      rw [smul_mul_assoc, mul_smul_comm] at this
      exact smul_right_injective _ s0 this
    have r : Y.trace = 0 := by rw [y, t, t1, t2]; simp
    have : Nonempty n := by by_contra u; rw [not_nonempty_iff] at u; exact z0 (Subsingleton.elim _ _)
    rw [← e, scalar_apply, trace_diagonal, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, or_iff_right (by simp)] at r
    rw [← e, r, map_zero, mul_zero] at y1
    exact sub_eq_zero.1 (c (y1.symm.trans (smul_zero _).symm))
  have f : Z * (l.map N).prod = (l.map N').prod * Z := by
    clear h
    induction l with
    | nil => simp
    | cons x l i => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, q x (by simp), mul_assoc, i fun y m => q y (by simp [m]), mul_assoc]
  have := t (A := (l.map N).prod) (B := (l.map N').prod)
  rw [f, sub_self, mul_zero, trace_zero] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left d)
variable {J : Type} [Fintype J] [DecidableEq J] {b : J} {ι : n → J} (hi : Function.Injective ι) (hr : ∀ j, j ≠ b ↔ ∃ v, ι v = j)
omit [IsDomain R] [CharZero R] [DecidableEq n] [DecidableEq J] in
include hi hr in
theorem sum_eq_sum_comp_of_apply_eq_zero (f : J → R) (e : f b = 0) : ∑ j, f j = ∑ v, f (ι v) :=
  (Finset.sum_of_injOn ι hi.injOn (by simp) (fun j _ m => by
    obtain rfl | u := eq_or_ne j b
    exacts [e, absurd (by simpa using (hr j).1 u) m]) fun _ _ => rfl).symm
omit [CharZero R] in
include hi hr in
theorem submatrix_intertwines_and_adjoin (S : Set W) (A A' : W → Matrix J J R) (r : ∀ w ∈ S, ∀ k, A w b k = 0 ∧ A' w b k = 0)
    (ir : ∀ B : Matrix J J R, (∀ k, B b k = 0) → ∃ s : R, s ≠ 0 ∧ s • B ∈ NonUnitalAlgebra.adjoin R (A '' S)) (Z : Matrix J J R)
    (z : ∀ w ∈ S, ∀ l k, k ≠ b → (Z * A w) l k = (A' w * Z) l k) : (∀ k ≠ b, Z b k = 0) ∧
    (∀ B, ∃ s : R, s ≠ 0 ∧ s • B ∈ NonUnitalAlgebra.adjoin R ((fun w => (A w).submatrix ι ι) '' S)) ∧
    ∀ w ∈ S, Z.submatrix ι ι * (A w).submatrix ι ι = (A' w).submatrix ι ι * Z.submatrix ι ι := by
  have ne : ∀ v, ι v ≠ b := fun v => (hr _).2 ⟨v, rfl⟩
  have k : ∀ B ∈ NonUnitalAlgebra.adjoin R (A '' S), (∀ k, B b k = 0) ∧ (∀ k ≠ b, (Z * B) b k = 0) ∧
      B.submatrix ι ι ∈ NonUnitalAlgebra.adjoin R ((fun w => (A w).submatrix ι ι) '' S) := fun B m => by
    induction m using NonUnitalAlgebra.adjoin_induction with
    | mem x m =>
      obtain ⟨w, m, rfl⟩ := m
      exact ⟨fun k => (r w m k).1, fun k u => by simp [z w m b k u, mul_apply, fun k => (r w m k).2], NonUnitalAlgebra.subset_adjoin R ⟨w, m, rfl⟩⟩
    | add x y _ _ i j => exact ⟨fun k => by simp [i.1, j.1], fun k u => by simp [mul_add, i.2.1 k u, j.2.1 k u], add_mem i.2.2 j.2.2⟩
    | zero => exact ⟨fun _ => rfl, by simp, zero_mem _⟩
    | mul x y _ _ i j =>
      refine ⟨fun k => by simp [mul_apply, i.1], fun k u => ?_, ?_⟩
      · rw [← mul_assoc, mul_apply, sum_eq_sum_comp_of_apply_eq_zero hi hr _ (by simp [j.1])]
        simp [fun v => i.2.1 _ (ne v)]
      · convert mul_mem i.2.2 j.2.2 using 1
        ext s t
        rw [submatrix_apply, mul_apply, sum_eq_sum_comp_of_apply_eq_zero hi hr _ (by simp [j.1])]
        rfl
    | smul c x _ i => exact ⟨fun k => by simp [i.1], fun k u => by simp [i.2.1 k u], SMulMemClass.smul_mem c i.2.2⟩
  have z0 : ∀ k ≠ b, Z b k = 0 := fun j u => by
    obtain ⟨s, s0, m⟩ := ir (single j j 1) fun k => by simp [u]
    simpa [s0] using (k _ m).2.1 j u
  refine ⟨z0, fun B => ?_, fun w m => Matrix.ext fun s t => ?_⟩
  · obtain ⟨s, s0, m⟩ := ir (of fun i j => ∑ x, ∑ y, if ι x = i ∧ ι y = j then B x y else 0) fun k => by simp [ne]
    refine ⟨s, s0, ?_⟩
    convert (k _ m).2.2 using 1
    ext x y
    simp [hi.eq_iff, ite_and]
  · have := z w m (ι s) (ι t) (ne t)
    rw [mul_apply, mul_apply, sum_eq_sum_comp_of_apply_eq_zero hi hr _ (by simp [(r w m _).1]), sum_eq_sum_comp_of_apply_eq_zero hi hr _ (by simp [z0 _ (ne t)])] at this
    exact this
end
end ProPGrothendieck.SurfaceGroupOuterActions.K
