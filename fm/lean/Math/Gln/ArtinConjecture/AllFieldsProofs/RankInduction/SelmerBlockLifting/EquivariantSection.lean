import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.BlockJoinCoordinates
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinAllFieldsProofs.TwoBlockLinking Matrix
variable {n : ℕ} (C : Cut n) {k : Type} [Field k]

theorem mul_diag_y {e e' : Fin (n + 1) → k} {d d' : MatrixVectorAlgebra n k} (hd : d.y = Matrix.diagonal e) (hd' : d'.y = Matrix.diagonal e')
    (a : MatrixVectorAlgebra n k) (i l : Fin (n + 1)) : (d * a * d').y i l = e i * a.y i l * e' l := by
  rw [MatrixVectorAlgebra.mul_y, MatrixVectorAlgebra.mul_y, hd, hd', orderMul_apply, Finset.sum_eq_single l (fun m _ h => by simp [h]) (by simp)]
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ h => by simp [h.symm]) (by simp)]
  simp

theorem mul_diag_u {e e' : Fin (n + 1) → k} {d d' : MatrixVectorAlgebra n k} (hd : d.y = Matrix.diagonal e) (hd' : d'.y = Matrix.diagonal e')
    (hdd : d * d' = 1) (a : MatrixVectorAlgebra n k) (j : Fin n) : (d * a * d').u j = a.u j := by
  have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
  have h1 : e j.succ * e' j.succ = 1 := by
    have := congrArg (fun x : MatrixVectorAlgebra n k => x.y j.succ j.succ) hdd
    simpa [triangularAlgebraMul_zero_apply_diag, hd, hd'] using this
  have h2 : e j.succ * d'.u j + d.u j * e' j.succ = 0 := by
    have := congrArg (fun x : MatrixVectorAlgebra n k => x.u j) hdd
    simpa [hd, hd', hne] using this
  simp only [MatrixVectorAlgebra.mul_u, MatrixVectorAlgebra.mul_y, hd, hd', triangularAlgebraMul_zero_apply_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hne,
    Matrix.diagonal_apply_ne _ hne.symm]
  linear_combination a.u j * h1 + a.y j.succ j.succ * h2

def adjointDiagonalWeight (e e' : Fin (n + 1) → k) : EntryCentralTwistIndex n → k
  | .inl il => e il.1 * e' il.2
  | .inr _ => 1

theorem coord_adjoint_of_diagonal {e e' : Fin (n + 1) → k} {d d' : MatrixVectorAlgebra n k} (hd : d.y = Matrix.diagonal e) (hd' : d'.y = Matrix.diagonal e')
    (hdd : d * d' = 1) (hinv : Ring.inverse d = d') (q : MatrixVectorAlgebra n k × k) (a : EntryCentralTwistIndex n) :
    coord (adL d q) a = adjointDiagonalWeight e e' a * coord q a := by
  rcases a with ⟨i, l⟩ | j | u
  · simp only [coord, adL, hinv, mul_diag_y hd hd', adjointDiagonalWeight]; ring
  · simp only [coord, adL, hinv, mul_diag_u hd hd' hdd, adjointDiagonalWeight, one_mul]
  · simp [coord, adL, adjointDiagonalWeight]

theorem coord_basisV (a b : EntryCentralTwistIndex n) : coord (basisV (k := k) b) a = if a = b then 1 else 0 := by
  rcases a with ⟨i, l⟩ | j | u <;> rcases b with ⟨i', l'⟩ | j' | u' <;>
    simp [coord, basisV, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm, Prod.ext_iff]

theorem adMat_diag {e e' : Fin (n + 1) → k} {d d' : MatrixVectorAlgebra n k} (hd : d.y = Matrix.diagonal e) (hd' : d'.y = Matrix.diagonal e')
    (hdd : d * d' = 1) (hinv : Ring.inverse d = d') : adMat d = Matrix.diagonal (adjointDiagonalWeight e e') := by
  ext a b
  simp only [adMat, Matrix.of_apply, coord_adjoint_of_diagonal hd hd' hdd hinv, coord_basisV, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]

def inB : IxB C → EntryCentralTwistIndex n
  | .inl il => .inl il.1
  | .inr j => .inr (.inl j.1)

theorem bMat_diag {e e' : Fin (n + 1) → k} {d d' : MatrixVectorAlgebra n k} (hd : d.y = Matrix.diagonal e) (hd' : d'.y = Matrix.diagonal e')
    (hdd : d * d' = 1) (hinv : Ring.inverse d = d') : bMat C d = Matrix.diagonal (fun a => adjointDiagonalWeight e e' (inB C a)) := by
  ext a b
  have key : coordB C (adL d (basisB C b)) a = adjointDiagonalWeight e e' (inB C a) * coord (basisV (k := k) (inB C b)) (inB C a) := by
    have hb : basisB C (k := k) b = basisV (inB C b) := by rcases b with il | j <;> rfl
    rw [← coord_adjoint_of_diagonal hd hd' hdd hinv, hb]
    have h2 : (adL d (basisV (k := k) (inB C b))).2 = 0 := by rcases b with il | j <;> rfl
    rcases a with il | j
    · simp only [coordB, h2, ite_self, sub_zero]
      rfl
    · rfl
  have inj : ∀ a b, inB C a = inB C b ↔ a = b := by
    rintro (x | x) (y | y) <;> simp [inB, Subtype.ext_iff]
  simp only [bMat, Matrix.of_apply, key, coord_basisV, inj, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]

def sect₀ : (IxB C → k) →ₗ[k] (EntryCentralTwistIndex n → k) where
  toFun v a := match a with
    | .inl il => if h : (InCutBlock C il.1 ↔ InCutBlock C il.2) then v (.inl ⟨il, h⟩) else 0
    | .inr (.inl j) => if h : j ≠ edgeIndex C then v (.inr ⟨j, h⟩) else 0
    | .inr (.inr _) => 0
  map_add' v w := by
    funext a; rcases a with il | j | u <;> simp only [Pi.add_apply] <;> first | (split_ifs <;> simp) | simp
  map_smul' c v := by
    funext a; rcases a with il | j | u <;> simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul] <;> first | (split_ifs <;> simp) | simp

theorem qB_section_apply (v : IxB C → k) : twoBlockCoordMap C (sect₀ C v) = v := by
  funext b
  rcases b with il | j
  · simp [twoBlockCoordMap, sect₀, il.2]
  · simp [twoBlockCoordMap, sect₀, j.2]

theorem section_apply_blockInclusion (v : IxB C → k) (a : IxB C) : sect₀ C v (inB C a) = v a := by
  rcases a with il | j
  · simp [sect₀, inB, il.2]
  · simp [sect₀, inB, j.2]

theorem sect₀_diag (χ : EntryCentralTwistIndex n → k) (v : IxB C → k) :
    sect₀ C (Matrix.diagonal (fun a => χ (inB C a)) *ᵥ v) = Matrix.diagonal χ *ᵥ sect₀ C v := by
  funext a
  rw [Matrix.mulVec_diagonal]
  rcases a with il | j | u
  · simp only [sect₀, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h <;> simp [Matrix.mulVec_diagonal, inB]
  · simp only [sect₀, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h <;> simp [Matrix.mulVec_diagonal, inB]
  · simp [sect₀]

theorem adMat_row (x : MatrixVectorAlgebra n k) (v : EntryCentralTwistIndex n → k) : (adMat x *ᵥ v) (.inr (.inr ())) = v (.inr (.inr ())) := by
  simp [Matrix.mulVec, dotProduct, adMat, coord, adL, basisV, Fintype.sum_sum_type]

theorem exists_sect {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) (j : (MatrixVectorAlgebra n k)ˣ)
    (hj : ∀ g, ∀ i l, i ≠ l → ((↑j⁻¹ : MatrixVectorAlgebra n k) * X g * ↑j).y i l = 0) :
    ∃ s : (IxB C → k) →ₗ[k] (EntryCentralTwistIndex n → k), (∀ v, twoBlockCoordMap C (s v) = v) ∧ (∀ v, s v (.inr (.inr ())) = 0) ∧
      ∀ g v, s ((adjointBlockRep C X).lin g v) = (adjointTwistRep X).lin g (s v) := by
  let U : (MatrixVectorAlgebra n k)ˣ →* MatrixVectorAlgebra n k := Units.coeHom _
  obtain ⟨-, -, -, -, hqe, -⟩ := seq_exact (G := (MatrixVectorAlgebra n k)ˣ) (k := k) C U
  let M := fun u => (adjointTwistRep U).lin u
  let B := fun u => (adjointBlockRep C U).lin u
  refine ⟨(M j).comp ((sect₀ C).comp (B j⁻¹)), fun v => ?_, fun v => ?_, fun g v => ?_⟩
  · show twoBlockCoordMap C ((adjointTwistRep U).lin j (sect₀ C ((adjointBlockRep C U).lin j⁻¹ v))) = v
    rw [hqe, qB_section_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · show (adjointTwistRep U).lin j (sect₀ C _) (.inr (.inr ())) = 0
    rw [ArtinSoluble.MatRep.lin_apply]
    exact (adMat_row _ _).trans rfl
  · let u : (MatrixVectorAlgebra n k)ˣ := (isUnit_rep X g).unit
    let d : (MatrixVectorAlgebra n k)ˣ := j⁻¹ * u * j
    have diag : ∀ e : (MatrixVectorAlgebra n k)ˣ, (∀ i l, i ≠ l → (e : MatrixVectorAlgebra n k).y i l = 0) →
        (e : MatrixVectorAlgebra n k).y = Matrix.diagonal fun i => (e : MatrixVectorAlgebra n k).y i i := fun e h => by
      ext i l; by_cases il : i = l
      · subst il; simp
      · simp [il, h i l il]
    have hd := diag d (hj g)
    have hd' := diag d⁻¹ (fun i l il => by
      have : d⁻¹ = j⁻¹ * (isUnit_rep X g⁻¹).unit * j := by
        have : u⁻¹ = (isUnit_rep X g⁻¹).unit := inv_eq_of_mul_eq_one_right (Units.ext (by simp [u, ← map_mul]))
        simp [d, mul_assoc, ← this]
      rw [this]; exact hj g⁻¹ i l il)
    have key : ∀ w, sect₀ C (B d w) = M d (sect₀ C w) := fun w => by
      have e1 := bMat_diag C hd hd' (by simp) (Ring.inverse_unit d)
      have e2 := adMat_diag hd hd' (by simp) (Ring.inverse_unit d)
      simp only [B, M, ArtinSoluble.MatRep.lin_apply]
      show sect₀ C (bMat C (d : MatrixVectorAlgebra n k) *ᵥ w) = adMat (d : MatrixVectorAlgebra n k) *ᵥ sect₀ C w
      rw [e1, e2, sect₀_diag]
    have eB : (adjointBlockRep C X).lin g v = B u v := by simp only [B, ArtinSoluble.MatRep.lin_apply]; rfl
    have eM : ∀ w, (adjointTwistRep X).lin g w = M u w := fun w => by simp only [M, ArtinSoluble.MatRep.lin_apply]; rfl
    have e1 : B j⁻¹ (B u v) = B d (B j⁻¹ v) := by
      simp only [B, ← Module.End.mul_apply, ← map_mul, d, mul_assoc, mul_inv_cancel, mul_one]
    have e2 : ∀ w, M j (M d w) = M u (M j w) := fun w => by
      simp only [M, ← Module.End.mul_apply, ← map_mul, d, ← mul_assoc, mul_inv_cancel, one_mul]
    show M j (sect₀ C (B j⁻¹ ((adjointBlockRep C X).lin g v))) = (adjointTwistRep X).lin g (M j (sect₀ C (B j⁻¹ v)))
    rw [eB, e1, key, e2, eM]

end ArtinAllFieldsProofs.BlockJoinCoordinates
