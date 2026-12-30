import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace AbelianUniformBounds.P.RationalCoordMatrix
open Matrix

def co {p q : Type} (l : ℝ →ₗ[ℚ] ℚ) (w : Matrix p q ℝ) : Matrix p q ℚ := w.map l

theorem rationalCoord_intCast_mul {p q r : Type} [Fintype q] (l : ℝ →ₗ[ℚ] ℚ) (a : Matrix p q ℤ) (w : Matrix q r ℝ) :
    co l (zc ℝ a * w) = zc ℚ a * co l w := by
  ext i k
  simp only [co, zc, Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show ((a i t : ℝ)) * w t k = (a i t) • w t k from (zsmul_eq_mul _ _).symm, map_zsmul, zsmul_eq_mul]

theorem rationalCoord_mul_intCast {p q r : Type} [Fintype q] (l : ℝ →ₗ[ℚ] ℚ) (w : Matrix p q ℝ) (a : Matrix q r ℤ) :
    co l (w * zc ℝ a) = co l w * zc ℚ a := by
  ext i k
  simp only [co, zc, Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm, show ((a t k : ℝ)) * w i t = (a t k) • w i t from (zsmul_eq_mul _ _).symm, map_zsmul,
    zsmul_eq_mul, mul_comm]

theorem co_mem {p : Type} [Fintype p] [DecidableEq p] (U : LieSubalgebra ℚ (Matrix p p ℚ)) {w : Matrix p p ℝ}
    (h : w ∈ Submodule.span ℝ ((fun a : Matrix p p ℚ => a.map (Rat.cast : ℚ → ℝ)) '' (U : Set (Matrix p p ℚ))))
    (l : ℝ →ₗ[ℚ] ℚ) : co l w ∈ U := by
  induction h using Submodule.span_induction generalizing l with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    show co l (u.map (Rat.cast : ℚ → ℝ)) ∈ U
    have e : co l (u.map (Rat.cast : ℚ → ℝ)) = l 1 • u := by
      ext i k
      simp only [co, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [show ((u i k : ℚ) : ℝ) = u i k • (1 : ℝ) by rw [Rat.smul_def, mul_one], map_smul, smul_eq_mul, mul_comm]
    rw [e]
    exact U.smul_mem _ hu
  | zero =>
    have e : co l (0 : Matrix p p ℝ) = 0 := by ext; simp [co]
    rw [e]
    exact zero_mem U
  | add x y _ _ hx hy =>
    have e : co l (x + y) = co l x + co l y := by ext; simp [co]
    rw [e]
    exact add_mem (hx l) (hy l)
  | smul c x _ hx =>
    have e : co l (c • x) = co (l ∘ₗ LinearMap.mulLeft ℚ c) x := by ext; simp [co]
    rw [e]
    exact hx _

theorem mem_realSpan_of_rationalCoords_mem {p : Type} [Fintype p] [DecidableEq p] (T : LieSubalgebra ℚ (Matrix p p ℚ)) (w : Matrix p p ℝ)
    (h : ∀ l : ℝ →ₗ[ℚ] ℚ, co l w ∈ T) :
    w ∈ Submodule.span ℝ ((fun a : Matrix p p ℚ => a.map (Rat.cast : ℚ → ℝ)) '' (T : Set (Matrix p p ℚ))) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun q : p × p => (b.repr (w q.1 q.2)).support
  have e : w = ∑ k ∈ s, b k • (co (b.coord k) w).map (Rat.cast : ℚ → ℝ) := by
    ext i t
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, co, Module.Basis.coord_apply, smul_eq_mul]
    have hs : (b.repr (w i t)).support ⊆ s := fun k hk => Finset.mem_biUnion.2 ⟨(i, t), Finset.mem_univ _, hk⟩
    conv_lhs => rw [← b.linearCombination_repr (w i t), Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_subset hs fun k _ hk => by
      rw [not_not.1 (mt Finsupp.mem_support_iff.2 hk), zero_smul]]
    exact Finset.sum_congr rfl fun k _ => by rw [Rat.smul_def, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)

theorem j_mem {p : Type} [Fintype p] [DecidableEq p] (j : Matrix p p ℝ) :
    j ∈ Submodule.span ℝ ((fun a : Matrix p p ℚ => a.map (Rat.cast : ℚ → ℝ)) '' (hodge j : Set (Matrix p p ℚ))) :=
  mem_realSpan_of_rationalCoords_mem (hodge j) j fun l => by
    unfold hodge
    show co l j ∈ ((sInf _ : LieSubalgebra ℚ (Matrix p p ℚ)) : Set (Matrix p p ℚ))
    rw [LieSubalgebra.coe_sInf]
    exact Set.mem_iInter₂.2 fun 𝔥 h𝔥 => co_mem 𝔥 h𝔥 l

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem lie_int {A : Matrix κ ι ℚ} {x x' : Matrix κ κ ℚ} {y y' : Matrix ι ι ℚ} (h : x * A = A * y)
    (h' : x' * A = A * y') : ⁅x, x'⁆ * A = A * ⁅y, y'⁆ := by
  have e1 : x * x' * A = A * (y * y') := by rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have e2 : x' * x * A = A * (y' * y) := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc]
  rw [Ring.lie_def, Ring.lie_def, Matrix.sub_mul, e1, e2, Matrix.mul_sub]

def up (A : Matrix κ ι ℚ) (Q : LieSubalgebra ℚ (Matrix ι ι ℚ)) : LieSubalgebra ℚ (Matrix κ κ ℚ) where
  carrier := {x | ∃ y ∈ Q, x * A = A * y}
  add_mem' := fun {x x'} hx hx' => by
    obtain ⟨y, hy, h⟩ := hx
    obtain ⟨y', hy', h'⟩ := hx'
    exact show ∃ z ∈ Q, (x + x') * A = A * z from ⟨y + y', add_mem hy hy', by rw [Matrix.add_mul, h, h', Matrix.mul_add]⟩
  zero_mem' := show ∃ z ∈ Q, (0 : Matrix κ κ ℚ) * A = A * z from ⟨0, zero_mem Q, by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  smul_mem' := fun c {x} hx => by
    obtain ⟨y, hy, h⟩ := hx
    exact show ∃ z ∈ Q, (c • x) * A = A * z from ⟨c • y, Q.smul_mem c hy, by rw [Matrix.smul_mul, h, Matrix.mul_smul]⟩
  lie_mem' := fun {x x'} hx hx' => by
    obtain ⟨y, hy, h⟩ := hx
    obtain ⟨y', hy', h'⟩ := hx'
    exact show ∃ z ∈ Q, ⁅x, x'⁆ * A = A * z from ⟨⁅y, y'⁆, Q.lie_mem hy hy', lie_int h h'⟩

theorem mem_up {A : Matrix κ ι ℚ} {Q : LieSubalgebra ℚ (Matrix ι ι ℚ)} {x : Matrix κ κ ℚ} :
    x ∈ up A Q ↔ ∃ y ∈ Q, x * A = A * y := Iff.rfl

def dn (A : Matrix κ ι ℚ) (P : LieSubalgebra ℚ (Matrix κ κ ℚ)) : LieSubalgebra ℚ (Matrix ι ι ℚ) where
  carrier := {y | ∃ x ∈ P, x * A = A * y}
  add_mem' := fun {y y'} hy hy' => by
    obtain ⟨x, hx, h⟩ := hy
    obtain ⟨x', hx', h'⟩ := hy'
    exact show ∃ z ∈ P, z * A = A * (y + y') from ⟨x + x', add_mem hx hx', by rw [Matrix.add_mul, h, h', Matrix.mul_add]⟩
  zero_mem' := show ∃ z ∈ P, z * A = A * (0 : Matrix ι ι ℚ) from ⟨0, zero_mem P, by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  smul_mem' := fun c {y} hy => by
    obtain ⟨x, hx, h⟩ := hy
    exact show ∃ z ∈ P, z * A = A * (c • y) from ⟨c • x, P.smul_mem c hx, by rw [Matrix.smul_mul, h, Matrix.mul_smul]⟩
  lie_mem' := fun {y y'} hy hy' => by
    obtain ⟨x, hx, h⟩ := hy
    obtain ⟨x', hx', h'⟩ := hy'
    exact show ∃ z ∈ P, z * A = A * ⁅y, y'⁆ from ⟨⁅x, x'⁆, P.lie_mem hx hx', lie_int h h'⟩

theorem mem_dn {A : Matrix κ ι ℚ} {P : LieSubalgebra ℚ (Matrix κ κ ℚ)} {y : Matrix ι ι ℚ} :
    y ∈ dn A P ↔ ∃ x ∈ P, x * A = A * y := Iff.rfl

theorem main : HodgeIsogenyTransport := by
  unfold HodgeIsogenyTransport
  intro ι κ _ _ _ _ j j' a a' δ hδ ha hj y
  have hA : zc ℚ a' * zc ℚ a = (δ : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [← intCastMatrix_mul₃, ha]
    ext i k
    simp only [zc, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have key : ∀ l : ℝ →ₗ[ℚ] ℚ, co l j' * zc ℚ a = zc ℚ a * co l j := fun l => by
    rw [← rationalCoord_mul_intCast, ← hj, rationalCoord_intCast_mul]
  have s1 : hodge j' ≤ up (zc ℚ a) (hodge j) :=
    sInf_le (mem_realSpan_of_rationalCoords_mem (up (zc ℚ a) (hodge j)) j' fun l => mem_up.2 ⟨co l j, co_mem _ (j_mem j) l, key l⟩)
  have s2 : hodge j ≤ dn (zc ℚ a) (hodge j') :=
    sInf_le (mem_realSpan_of_rationalCoords_mem (dn (zc ℚ a) (hodge j')) j fun l => mem_dn.2 ⟨co l j', co_mem _ (j_mem j') l, key l⟩)
  have hd : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hδ.ne'
  constructor
  · intro hy
    obtain ⟨x, hx, e⟩ := mem_dn.1 (s2 hy)
    refine ⟨(δ : ℚ)⁻¹ • x, (hodge j').smul_mem _ hx, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, e, ← Matrix.mul_assoc, hA, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, hm, e⟩ := mem_up.1 (s1 hx)
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hA, Matrix.smul_mul, Matrix.one_mul]
    exact (hodge j).smul_mem _ hm

end AbelianUniformBounds.P.RationalCoordMatrix

theorem AbelianUniformBounds.P.hpr : AbelianUniformBounds.HodgeIsogenyTransport := AbelianUniformBounds.P.RationalCoordMatrix.main

end
