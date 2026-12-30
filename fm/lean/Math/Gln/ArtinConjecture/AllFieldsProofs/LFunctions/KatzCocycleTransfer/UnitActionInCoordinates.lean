import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.UnitActionInCoordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open scoped Classical
namespace ArtinAllFieldsLemmas.UnitActionInCoordinates

section basics
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] [Algebra E K]
  {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1)

def sca (g g' : GL (Fin 1) K) : K := g.val 0 0 * (g'⁻¹).val 0 0

theorem glOne_mul_entry (a b : GL (Fin 1) K) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

theorem glOne_entry_mul_inv_entry (a : GL (Fin 1) K) : a.val 0 0 * (a⁻¹).val 0 0 = 1 := by
  rw [← glOne_mul_entry, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]

theorem scalarRatio_mul_scalarRatio_inv (g g' : GL (Fin 1) K) : sca g g' * sca g⁻¹ g'⁻¹ = 1 := by
  unfold sca
  rw [inv_inv]
  linear_combination (g'.val 0 0 * (g'⁻¹).val 0 0) * glOne_entry_mul_inv_entry g + glOne_entry_mul_inv_entry g'

theorem mul_mul_inv_eq_scalarRatio_smul (t : K) (x : SquareMatrix₂ 1 K) (g g' : GL (Fin 1) K) (h : t = sca g g') :
    g.val * x * (g'⁻¹).val = t • x := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, h, sca, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rho_b (g g' : GL (Fin 1) K) (j : n) :
    ∑ i, (B.ρ (g, g')).val i j • B.b i = sca g g' • B.b j := by
  rw [← mul_mul_inv_eq_scalarRatio_smul _ (B.b j) g g' rfl]
  conv_rhs => rw [← B.b.sum_repr (g.val * B.b j * (g'⁻¹).val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (B.ρ_mulVec (g, g') (B.b j)) i
  rw [Module.Basis.repr_self, Finsupp.single_eq_pi_single, Matrix.mulVec_single_one] at h
  rw [← h]
  rfl

theorem pair_dual (x : SquareMatrix₂ 1 K) (j : n) :
    Algebra.trace E K (x * B.b j).trace = B.d.repr x j := by
  conv_lhs => rw [← B.d.sum_repr x]
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  simp [Matrix.trace_smul, B.dual]

theorem rho_d (g g' : GL (Fin 1) K) (i : n) :
    ∑ j, (B.ρ (g, g')).val i j • B.d j = sca g g' • B.d i := by
  conv_rhs => rw [← B.d.sum_repr (sca g g' • B.d i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pair_dual, smul_mul_assoc, ← mul_smul_comm, ← rho_b, Finset.mul_sum, Matrix.trace_sum, map_sum]
  simp [Matrix.trace_smul, B.dual]

def ent : SquareMatrix₂ 1 K ≃ₗ[E] K where
  toFun x := x 0 0
  invFun a := Matrix.of fun _ _ => a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; rfl
  right_inv _ := rfl

theorem rho_det (g g' : GL (Fin 1) K) : (B.ρ (g, g')).val.det = Algebra.norm E (sca g g') := by
  rw [Algebra.norm_eq_matrix_det (B.b.map ent)]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have h := congrArg (fun x : SquareMatrix₂ 1 K => x 0 0) (rho_b B g g' j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [Module.Basis.map_apply, show sca g g' * ent (B.b j) = sca g g' * (B.b j) 0 0 from rfl, ← h,
    show (∑ k, (B.ρ (g, g')).val k j • (B.b k) 0 0) = ∑ k, (B.ρ (g, g')).val k j • (B.b.map ent) k from rfl,
    Module.Basis.repr_sum_self]

theorem prod_norm (ιE : E →+* ℂ) (t : K) : ιE (Algebra.norm E t) = ∏ σ ∈ Φ E ιE K, σ t := by
  let := ιE.toAlgebra
  rw [show ιE (Algebra.norm E t) = algebraMap E ℂ (Algebra.norm E t) from rfl, Algebra.norm_eq_prod_embeddings]
  refine Finset.prod_bij (fun σ _ => σ.toRingHom) (fun σ _ => ?_) (fun σ _ τ _ h => AlgHom.coe_ringHom_injective h)
    (fun σ hσ => ?_) (fun _ _ => rfl)
  · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact σ.comp_algebraMap
  · simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact ⟨⟨σ, fun e => RingHom.congr_fun hσ e⟩, Finset.mem_univ _, rfl⟩

variable (ιE : E →+* ℂ) {p : ℕ} [Fact p.Prime] (X : ArtinSoluble.Z.K.CMTypeData E p)

def familyCoordinateMatrix₂ (e : n → SquareMatrix₂ 1 K) : Matrix (TypeEmbeddingIndex E ιE K) (n × X.Φ) ℂ := .of fun i a =>
  if i.1.1.comp (algebraMap E K) = a.2.1 then i.1.1 (e a.1 0 0) else 0

theorem emat_mul_blockDiagonal (e : n → SquareMatrix₂ 1 K) (R : Matrix n n E) (t : K) (h : ∀ j, ∑ i, R i j • e i = t • e j) :
    familyCoordinateMatrix₂ ιE X e * blockDiagonal (fun σ : X.Φ => R.map σ.1) =
      Matrix.diagonal (fun i : TypeEmbeddingIndex E ιE K => i.1.1 t) * familyCoordinateMatrix₂ ιE X e := by
  ext i ⟨j, τ⟩
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [familyCoordinateMatrix₂, Matrix.of_apply, Matrix.blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.map_apply]
  split_ifs with hc
  · rw [← map_mul, show t * e j 0 0 = (t • e j) 0 0 from rfl, ← h j, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, Algebra.smul_def, map_mul, ← hc, RingHom.comp_apply, mul_comm]
  · simp

theorem embeddingMatrix_move (g g' : GL (Fin 1) K) (x : n × X.Φ → ℂ) :
    embeddingMatrix ιE B X *ᵥ ((X.gl (B.ρ (g, g'))).val *ᵥ x) = fun i => i.1.1 (sca g g') * (embeddingMatrix ιE B X *ᵥ x) i := by
  rw [Matrix.mulVec_mulVec,
    show embeddingMatrix ιE B X * (X.gl (B.ρ (g, g'))).val = Matrix.diagonal (fun i : TypeEmbeddingIndex E ιE K => i.1.1 (sca g g')) * embeddingMatrix ιE B X from
      emat_mul_blockDiagonal ιE X (fun i => B.b i) _ _ (rho_b B g g'), ← Matrix.mulVec_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal]

theorem dmat_mulVec_vecMul_action (g g' : GL (Fin 1) K) (u : n × X.Φ → ℂ) :
    dualBasisMatrix₂ ιE B X *ᵥ (u ᵥ* (X.gl (B.ρ (g, g'))).val) = fun i => i.1.1 (sca g g') * (dualBasisMatrix₂ ιE B X *ᵥ u) i := by
  have h := emat_mul_blockDiagonal ιE X (fun i => B.d i) (B.ρ (g, g')).valᵀ (sca g g') (rho_d B g g')
  rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    show dualBasisMatrix₂ ιE B X * (X.gl (B.ρ (g, g'))).valᵀ = Matrix.diagonal (fun i : TypeEmbeddingIndex E ιE K => i.1.1 (sca g g')) * dualBasisMatrix₂ ιE B X by
      refine Eq.trans ?_ h
      show dualBasisMatrix₂ ιE B X * (blockDiagonal fun σ : X.Φ => (B.ρ (g, g')).val.map σ.1)ᵀ = _
      rw [Matrix.blockDiagonal_transpose]
      rfl,
    ← Matrix.mulVec_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal]

theorem gl_det (hΦ : X.Φ = {ιE}) (g g' : GL (Fin 1) K) :
    (X.gl (B.ρ (g, g'))).val.det = ∏ σ ∈ Φ E ιE K, σ (g * g'⁻¹).val.det := by
  show (blockDiagonal fun σ : X.Φ => (B.ρ (g, g')).val.map σ.1).det = _
  rw [Matrix.det_blockDiagonal, Matrix.det_fin_one, glOne_mul_entry,
    Finset.prod_coe_sort X.Φ (fun σ => ((B.ρ (g, g')).val.map σ).det), hΦ, Finset.prod_singleton,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, rho_det, prod_norm]
  rfl

end basics

end ArtinAllFieldsLemmas.UnitActionInCoordinates

open ArtinAllFieldsLemmas.UnitActionInCoordinates

theorem ArtinAllFieldsProofs.Z.X.headConvMove_holds : ArtinAllFieldsProofs.Z.X.HeadConvMove := by
  unfold ArtinAllFieldsProofs.Z.X.HeadConvMove
  intro p _ ι E _ _ ιE _ X hX K _ _ _ n _ _ B c g g' α
  funext x u
  show c * liftK ιE (move g g' α) (embeddingMatrix ιE B X *ᵥ x) (dualBasisMatrix₂ ιE B X *ᵥ u) =
    (X.gl (B.ρ (g, g'))).val.det * (c * liftK ιE α (embeddingMatrix ιE B X *ᵥ ((X.gl (B.ρ (g, g')))⁻¹.val *ᵥ x))
      (dualBasisMatrix₂ ιE B X *ᵥ (u ᵥ* (X.gl (B.ρ (g, g'))).val)))
  rw [← map_inv, ← map_inv, Prod.inv_mk, embeddingMatrix_move, dmat_mulVec_vecMul_action, gl_det B ιE X hX.2.1, mul_left_comm _ c]
  congr 1
  simp only [liftK, finsum_eq_if]
  rw [mul_finsum]
  refine finsum_eq_of_bijective (fun l => g⁻¹ * l * g') ((Equiv.mulLeft g⁻¹).trans (Equiv.mulRight g')).bijective
    fun l => ?_
  rw [mul_ite, mul_zero]
  refine if_congr (forall_congr' fun i => ?_) ?_ rfl
  · rw [Fin.fin_one_eq_zero i.2.1, Fin.fin_one_eq_zero i.2.2, glOne_mul_entry, glOne_mul_entry,
      show (g⁻¹).val 0 0 * l.val 0 0 * g'.val 0 0 = sca g⁻¹ g'⁻¹ * l.val 0 0 by rw [sca, inv_inv]; ring, map_mul]
    exact (mul_right_inj' (by
      rw [map_ne_zero]
      exact right_ne_zero_of_mul_eq_one (scalarRatio_mul_scalarRatio_inv g g'))).symm
  · show (∏ σ ∈ Φ E ιE K, σ (g * g'⁻¹).val.det) ^ 1 * α (g⁻¹ * l * g') _ = _
    rw [pow_one]
    congr 2
    funext σ
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
      Fin.sum_univ_one]
    simp only [Matrix.map_apply, Matrix.of_apply, sca, map_mul]
    ring
