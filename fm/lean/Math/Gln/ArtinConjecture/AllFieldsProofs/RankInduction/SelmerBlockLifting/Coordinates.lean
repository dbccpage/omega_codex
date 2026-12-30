import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.Block
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.EquivariantSection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockJoinCoordinates
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinAllFieldsProofs.TwoBlockLinking Matrix

section Coord
variable {n : ℕ} {k : Type} [Field k]

theorem coord_add (q q' : MatrixVectorAlgebra n k × k) : coord (q + q') = coord q + coord q' := by
  funext a; rcases a with ⟨i, l⟩ | j | u <;> rfl

theorem coord_smul (r : k) (q : MatrixVectorAlgebra n k × k) : coord (r • q) = r • coord q := by
  funext a; rcases a with ⟨i, l⟩ | j | u <;> rfl

def coordL : (MatrixVectorAlgebra n k × k) →ₗ[k] (EntryCentralTwistIndex n → k) where
  toFun := coord
  map_add' := coord_add
  map_smul' := coord_smul

def adjointActionLinear (x : MatrixVectorAlgebra n k) : (MatrixVectorAlgebra n k × k) →ₗ[k] (MatrixVectorAlgebra n k × k) where
  toFun := adL x
  map_add' q q' := by simp only [adL, Prod.fst_add, Prod.snd_add, mul_add, add_mul, Prod.mk_add_mk]
  map_smul' r q := by
    simp only [adL, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Prod.smul_mk]

theorem eq_sum_basisV (q : MatrixVectorAlgebra n k × k) : q = ∑ b, coord q b • basisV b := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  ext1
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, coord, basisV, smul_zero, Finset.sum_const_zero, add_zero]
    exact MatrixVectorAlgebra.eq_sum q.1
  · simp [coord, basisV, Prod.snd_sum]

theorem adMat_mulVec (x : MatrixVectorAlgebra n k) (q : MatrixVectorAlgebra n k × k) : adMat x *ᵥ coord q = coord (adL x q) := by
  have e : coord (adL x q) = coordL (adjointActionLinear x (∑ b, coord q b • basisV b)) := by rw [← eq_sum_basisV]; rfl
  rw [e, map_sum, map_sum]
  funext a
  simp only [Matrix.mulVec, dotProduct, adMat, Matrix.of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem coordRep_lin_coord {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) (g : G) (q : MatrixVectorAlgebra n k × k) :
    (adjointTwistRep X).lin g (coord q) = coord (adL (X g) q) := by
  rw [ArtinSoluble.MatRep.lin_apply]; exact adMat_mulVec _ _

theorem coordRep_lin_twistCoord {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) (g : G) (v : EntryCentralTwistIndex n → k) :
    (adjointTwistRep X).lin g v (.inr (.inr ())) = v (.inr (.inr ())) := by
  rw [ArtinSoluble.MatRep.lin_apply]; exact adMat_row _ _
end Coord

section Join
variable {n : ℕ} {R : Type} [CommRing R]

def jn (C : Cut n) (a₁ : MatrixVectorAlgebra C.k R) (a₂ : MatrixVectorAlgebra C.k' R) : MatrixVectorAlgebra n R :=
  MatrixVectorAlgebra.mk (Matrix.of fun i l => if InCutBlock C i ∧ InCutBlock C l then a₁.y (Fin.ofNat _ (i.1 - C.c)) (Fin.ofNat _ (l.1 - C.c))
      else if ¬ InCutBlock C i ∧ ¬ InCutBlock C l then a₂.y (Fin.ofNat _ (i.1 - C.c')) (Fin.ofNat _ (l.1 - C.c')) else 0)
    fun j => if j.1 = C.edge then 0 else if InCutBlock C j.castSucc then
      (if h : j.1 - C.c < C.k then a₁.u ⟨j.1 - C.c, h⟩ else 0) else (if h : j.1 - C.c' < C.k' then a₂.u ⟨j.1 - C.c', h⟩ else 0)

theorem blockJoin_add (C : Cut n) (a₁ b₁ : MatrixVectorAlgebra C.k R) (a₂ b₂ : MatrixVectorAlgebra C.k' R) : jn C (a₁ + b₁) (a₂ + b₂) = jn C a₁ a₂ + jn C b₁ b₂ := by
  ext i l
  · simp only [jn, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.add_y, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  · simp only [jn, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.add_u, Pi.add_apply]; split_ifs <;> simp

theorem blockJoin_sub (C : Cut n) (a₁ b₁ : MatrixVectorAlgebra C.k R) (a₂ b₂ : MatrixVectorAlgebra C.k' R) : jn C (a₁ - b₁) (a₂ - b₂) = jn C a₁ a₂ - jn C b₁ b₂ := by
  ext i l
  · simp only [jn, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.sub_y, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
  · simp only [jn, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.sub_u, Pi.sub_apply]; split_ifs <;> simp

theorem blk_jn₁ (C : Cut n) (a₁ : MatrixVectorAlgebra C.k R) (a₂ : MatrixVectorAlgebra C.k' R) : blk C.c C.k (jn C a₁ a₂) = a₁ := by
  have hck : C.c + C.k ≤ n := by have := C.sum; cases h : C.first <;> simp [Cut.c, h] at * <;> omega
  have hin : ∀ i : Fin (C.k + 1), InCutBlock C (sh C.c i) := fun i => by
    have := sh_val hck i; have := i.2; unfold InCutBlock; omega
  ext i l
  · simp only [blk, jn, MatrixVectorAlgebra.mk_y, Matrix.submatrix_apply, Matrix.of_apply, hin, and_self, if_true]
    congr 1 <;> ext <;> simp [sh_val hck] <;> omega
  · simp only [blk, jn, MatrixVectorAlgebra.mk_u, blockParameter₂]
    have hlt : C.c + i.1 < n := by have := i.2; omega
    rw [dif_pos hlt]
    have hne : C.c + i.1 ≠ C.edge := by
      have := i.2; have := C.sum; cases h : C.first <;> simp [Cut.c, Cut.edge, h] at * <;> omega
    have hio : InCutBlock C (Fin.castSucc (⟨C.c + i.1, hlt⟩ : Fin n)) := by
      have := i.2; unfold InCutBlock; simp only [Fin.coe_castSucc]; omega
    simp only [hne, if_false, hio, if_true]
    rw [dif_pos (by simpa using i.2)]
    exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left ..))

theorem blk_jn₂ (C : Cut n) (a₁ : MatrixVectorAlgebra C.k R) (a₂ : MatrixVectorAlgebra C.k' R) : blk C.c' C.k' (jn C a₁ a₂) = a₂ := by
  have hck : C.c' + C.k' ≤ n := by have := C.sum; cases h : C.first <;> simp [Cut.c', h] <;> omega
  have hin : ∀ i : Fin (C.k' + 1), ¬ InCutBlock C (sh C.c' i) := fun i => by
    have := sh_val hck i; have := i.2; have := C.sum; unfold InCutBlock
    cases h : C.first <;> simp [Cut.c, Cut.c', h] at * <;> omega
  ext i l
  · simp only [blk, jn, MatrixVectorAlgebra.mk_y, Matrix.submatrix_apply, Matrix.of_apply, hin, and_self, if_false, not_false_eq_true,
      if_true]
    congr 1 <;> ext <;> simp [sh_val hck] <;> omega
  · simp only [blk, jn, MatrixVectorAlgebra.mk_u, blockParameter₂]
    have hlt : C.c' + i.1 < n := by have := i.2; omega
    rw [dif_pos hlt]
    have hne : C.c' + i.1 ≠ C.edge := by
      have := i.2; have := C.sum; cases h : C.first <;> simp [Cut.c', Cut.edge, h] at * <;> omega
    have hio : ¬ InCutBlock C (Fin.castSucc (⟨C.c' + i.1, hlt⟩ : Fin n)) := by
      have := i.2; have := C.sum; unfold InCutBlock; cases h : C.first <;> simp [Cut.c, Cut.c', h] at * <;> omega
    simp only [hne, if_false, hio]
    rw [dif_pos (by simpa using i.2)]
    exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left ..))

theorem blk_one' {c k : ℕ} (hck : c + k ≤ n) : blk c k (1 : MatrixVectorAlgebra n R) = 1 := by
  ext i l
  · simp only [blk, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.one_y, Matrix.submatrix_apply]
    have hinj : ∀ a b : Fin (k + 1), (sh c a : Fin (n + 1)) = sh c b ↔ a = b := fun a b =>
      ⟨fun e => Fin.ext (by have h1 := sh_val hck a; have h2 := sh_val hck b; rw [e] at h1; omega), fun e => e ▸ rfl⟩
    rw [Matrix.one_apply, Matrix.one_apply]
    simp only [hinj]
  · simp [blk, blockParameter₂]

theorem blk_inv {c k : ℕ} (hck : c + k ≤ n) {x : MatrixVectorAlgebra n R} (hx : IsUnit x) :
    blk c k (Ring.inverse x) = Ring.inverse (blk c k x) := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : blk c k (u : MatrixVectorAlgebra n R) * blk c k ((u⁻¹ : (MatrixVectorAlgebra n R)ˣ) : MatrixVectorAlgebra n R) = 1 := by rw [← blk_mul hck, Units.mul_inv, blk_one' hck]
  have h2 : blk c k ((u⁻¹ : (MatrixVectorAlgebra n R)ˣ) : MatrixVectorAlgebra n R) * blk c k (u : MatrixVectorAlgebra n R) = 1 := by rw [← blk_mul hck, Units.inv_mul, blk_one' hck]
  let v : (MatrixVectorAlgebra k R)ˣ := ⟨_, _, h1, h2⟩
  rw [Ring.inverse_unit, show blk c k (u : MatrixVectorAlgebra n R) = (v : MatrixVectorAlgebra k R) from rfl, Ring.inverse_unit]
  rfl
end Join

section Frames
open IsLocalRing

theorem isUnit_det_of_near_one {m : ℕ} {R : Type} [CommRing R] [IsLocalRing R] (M : Mat m R)
    (hM : ∀ i l, M i l - (1 : Mat m R) i l ∈ maximalIdeal R) : IsUnit M.det := by
  have e : M.map (residue R) = 1 := by
    ext i l
    rw [Matrix.map_apply]
    have := hM i l
    by_cases il : i = l
    · subst il
      rw [Matrix.one_apply_eq] at this ⊢
      rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff]; exact this
    · rw [Matrix.one_apply_ne il] at this ⊢
      rw [residue_eq_zero_iff]; simpa using this
  have h1 : residue R M.det = 1 := by rw [RingHom.map_det, RingHom.mapMatrix_apply, e, Matrix.det_one]
  by_contra hn
  have : residue R M.det = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn)
  rw [h1] at this; exact one_ne_zero this

theorem isUnit_gt_of_near_one {m : ℕ} {R K : Type} [CommRing R] [IsLocalRing R] [Field K] (f : R →+* K)
    (Y : Mat m R) (hY : ∀ i l, Y i l - (1 : Mat m R) i l ∈ maximalIdeal R) (e : Fin m → K) :
    IsUnit (TriangularMonoid.of (0 : Fin m → K) (⟨Y.map f, e⟩ : El m K)) := by
  have hYd : ∀ i, IsUnit (Y i i) := fun i => by
    by_contra hn
    have h1 := hY i i
    rw [Matrix.one_apply_eq] at h1
    have h2 : Y i i ∈ maximalIdeal R := (mem_maximalIdeal _).2 hn
    exact (mem_maximalIdeal _).1 (show (1 : R) ∈ maximalIdeal R by simpa using sub_mem h2 h1) isUnit_one
  rw [TriangularMonoid.isUnit_iff]
  refine ⟨?_, fun j => ?_⟩
  · have : toMat (0 : Fin m → K) (Y.map f) = (toMat (0 : Fin m → R) Y).map f := by
      ext i l; simp [toMat, wt, map_prod, apply_ite]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    refine (isUnit_det_of_near_one _ fun i l => ?_).map f
    by_cases il : i = l
    · subst il; simp only [toMat, Matrix.of_apply, wt_self, one_mul]; exact hY i i
    · have := hY i l
      rw [Matrix.one_apply_ne il, sub_zero] at this
      simp only [toMat, Matrix.of_apply, Matrix.one_apply_ne il, sub_zero]
      exact Ideal.mul_mem_left _ _ this
  · simp only [El.a, minor_zero, Pi.zero_apply, zero_mul, sub_zero, Matrix.map_apply]
    rw [← map_prod]
    exact IsUnit.map f (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => hYd i)
end Frames

theorem blockJoin_smul {n : ℕ} {R : Type} [CommRing R] (C : Cut n) (r : R) (a₁ : MatrixVectorAlgebra C.k R) (a₂ : MatrixVectorAlgebra C.k' R) :
    jn C (r • a₁) (r • a₂) = r • jn C a₁ a₂ := by
  ext i l
  · simp only [jn, MatrixVectorAlgebra.mk_y, MatrixVectorAlgebra.smul_y, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · simp only [jn, MatrixVectorAlgebra.mk_u, MatrixVectorAlgebra.smul_u, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

end ArtinAllFieldsProofs.BlockJoinCoordinates
