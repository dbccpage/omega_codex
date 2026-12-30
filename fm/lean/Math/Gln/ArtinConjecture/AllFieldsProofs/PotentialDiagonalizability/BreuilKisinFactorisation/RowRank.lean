import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.ThetaMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem det_tprod {F : Type} [Field F] {n : ℕ} (L : List (Matrix.TransvectionStruct (Fin n) F)) :
    (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
  induction L with
  | nil => simp
  | cons t L ih => rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, Matrix.TransvectionStruct.det, mul_one]

theorem card_lt_fin {n a : ℕ} (ha : a ≤ n) : Fintype.card {i : Fin n // i.val < a} = a := by
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin a)
  exact ⟨fun i => ⟨i.1.val, i.2⟩, fun j => ⟨⟨j.val, lt_of_lt_of_le j.2 ha⟩, j.2⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem zero_rows {F L : Type} [Field F] [Field L] (ψ : F →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (a : ℕ) (hr : (A.map ψ).rank + a = n) : ∃ W : GL (Fin n) F, ∀ i j : Fin n, i.val < a → (W.val * A) i j = 0 := by
  obtain ⟨L₁, L₂, D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  set P := (L₁.map Matrix.TransvectionStruct.toMatrix).prod with hPdef
  set P' := (L₂.map Matrix.TransvectionStruct.toMatrix).prod with hP'def
  have hP : IsUnit P.det := by rw [hPdef, det_tprod]; exact isUnit_one
  have hP' : IsUnit P'.det := by rw [hP'def, det_tprod]; exact isUnit_one
  have hPψ : IsUnit (P.map ψ).det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP.map ψ
  have hP'ψ : IsUnit (P'.map ψ).det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hP'.map ψ
  have hDψ : P.map ψ * A.map ψ * P'.map ψ = Matrix.diagonal (fun l => ψ (D l)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hD, Matrix.diagonal_map (map_zero ψ)]
  have r1 : (A.map ψ).rank = Fintype.card {l // ψ (D l) ≠ 0} := by
    rw [← Matrix.rank_diagonal, ← hDψ, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP'ψ,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPψ]
  have r2 : Fintype.card {l // ψ (D l) ≠ 0} = Fintype.card {l // D l ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun l => map_ne_zero ψ)
  have hz : Fintype.card {l // D l = 0} = a := by
    have h1 : Fintype.card {l // ¬ D l = 0} = n - Fintype.card {l // D l = 0} := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h2 : Fintype.card {l // D l = 0} ≤ n := by
      simpa using Fintype.card_subtype_le (fun l : Fin n => D l = 0)
    have e3 : Fintype.card {l // ¬ D l = 0} = Fintype.card {l // D l ≠ 0} := rfl
    omega
  have ha : a ≤ n := by omega
  have hS : Fintype.card {i : Fin n // i.val < a} = Fintype.card {l // D l = 0} := by
    rw [card_lt_fin ha, hz]
  have hSc : Fintype.card {i : Fin n // ¬ i.val < a} = Fintype.card {l // ¬ D l = 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hS]
  let e : Fin n ≃ Fin n := (Equiv.sumCompl (fun i : Fin n => i.val < a)).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq hS) (Fintype.equivOfCardEq hSc)).trans
      (Equiv.sumCompl (fun l => D l = 0)))
  have he : ∀ i : Fin n, i.val < a → D (e i) = 0 := fun i hi => by
    show D ((Equiv.sumCompl (fun l => D l = 0)) (Equiv.sumCongr (Fintype.equivOfCardEq hS)
      (Fintype.equivOfCardEq hSc) ((Equiv.sumCompl (fun i : Fin n => i.val < a)).symm i))) = 0
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n => i.val < a) (a := i) hi, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ((Fintype.equivOfCardEq hS) ⟨i, hi⟩).2
  have hPA : P * A = Matrix.diagonal D * P'⁻¹ := by
    rw [← hD, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP', Matrix.mul_one]
  let W0 : Matrix (Fin n) (Fin n) F := P.submatrix e id
  have hW0 : IsUnit W0.det := by
    rw [Matrix.det_permute]
    exact (Units.isUnit _).map (Int.castRingHom F) |>.mul hP
  refine ⟨Matrix.nonsingInvUnit W0 hW0, fun i j hi => ?_⟩
  have : (W0 * A) i j = (P * A) (e i) j := by
    simp only [W0, Matrix.mul_apply, Matrix.submatrix_apply, id]
  show (W0 * A) i j = 0
  rw [this, hPA, Matrix.diagonal_mul, he i hi, zero_mul]

def vE (E : PadicCoeffField p) : Valuation E NNReal where
  toFun x := ‖(x : Qp p)‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [nnnorm_mul]
  map_add_le_max' x y := by
    show ‖((x + y : E) : Qp p)‖₊ ≤ max ‖(x : Qp p)‖₊ ‖(y : Qp p)‖₊
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, coe_nnnorm, coe_nnnorm, IntermediateField.coe_add]
    exact IsUltrametricDist.norm_add_le_max _ _

def valuationSubringToIntegers (E : PadicCoeffField p) : (vE E).valuationSubring →+* OE E where
  toFun x := ⟨((x : E) : Qp p), (x : E).2, by
    have := (Valuation.mem_valuationSubring_iff _ _).1 x.2
    exact_mod_cast this⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem iwasawa_exists_integral_mul_inv_lowerTriangular (E : PadicCoeffField p) {n : ℕ} (W : GL (Fin n) E) :
    ∃ q : GL (Fin n) (OE E), ∀ i j : Fin n, i < j → (q.val.map (toE E) * W⁻¹.val) i j = 0 := by
  obtain ⟨k, hk⟩ := iwasawa_exists_integral_GL_mul_lowerTriangular (O := (vE E).valuationSubring) (F := E) W⁻¹
  exact ⟨Matrix.GeneralLinearGroup.map (valuationSubringToIntegers E) k, fun i j h => hk i j h⟩

theorem rows_vanish (E : PadicCoeffField p) {n : ℕ} (A : Matrix (Fin n) (Fin n) E) (a : ℕ)
    (W : GL (Fin n) E) (hW : ∀ i j : Fin n, i.val < a → (W.val * A) i j = 0) :
    ∃ q : GL (Fin n) (OE E), ∀ i j : Fin n, i.val < a → (q.val.map (toE E) * A) i j = 0 := by
  obtain ⟨q, hq⟩ := iwasawa_exists_integral_mul_inv_lowerTriangular E W
  refine ⟨q, fun i j hi => ?_⟩
  have e : q.val.map (toE E) = (q.val.map (toE E) * W⁻¹.val) * W.val := by
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : i < k
  · rw [hq i k hk, zero_mul]
  · rw [hW k j (by rw [Fin.lt_def] at hk; omega), mul_zero]

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
