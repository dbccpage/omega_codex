import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaCocycleInCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.GaussPushforward
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.GaussReindexing
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.GaussPermutationSign
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField
open ArtinSoluble.X.Katz
open scoped Classical
namespace ArtinAllFieldsLemmas.GaussThetaCocycleCoordinates
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ) {K : Type} [Field K] [NumberField K] [Algebra E K]

def phiEquiv : letI := ιE.toAlgebra; ↥(Φ E ιE K) ≃ (K →ₐ[E] ℂ) :=
  letI := ιE.toAlgebra
  { toFun := fun σ =>
      { σ.1 with commutes' := fun x => DFunLike.congr_fun ((Finset.mem_filter.1 σ.2).2) x }
    invFun := fun f => ⟨f.toRingHom, Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext f.commutes⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem card_phi : (Φ E ιE K).card = Module.finrank E K := by
  let _ := ιE.toAlgebra
  rw [← Fintype.card_coe, Fintype.card_congr (phiEquiv ιE), AlgHom.card]

theorem sum_phi (x : K) : ∑ σ : ↥(Φ E ιE K), σ.1 x = ιE (Algebra.trace E K x) := by
  let _ := ιE.toAlgebra
  rw [show ιE (Algebra.trace E K x) = algebraMap E ℂ (Algebra.trace E K x) from rfl, trace_eq_sum_embeddings ℂ]
  exact (phiEquiv ιE).sum_comp (fun f => f x)

variable {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1)

include B in
theorem card_n : Fintype.card n = Module.finrank E K := by
  rw [← Module.finrank_eq_card_basis B.b]
  simp [SquareMatrix₂, Module.finrank_matrix]

variable {p : ℕ} [Fact p.Prime] (X : ArtinSoluble.Z.K.CMTypeData E p)

include B in
theorem nonempty_equiv (hX : X.Φ = {ιE}) : Nonempty (n × X.Φ ≃ TypeEmbeddingIndex E ιE K) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [TypeEmbeddingIndex, card_phi, card_n B, hX]

omit [Fintype n] in
theorem dual_mul (hX : X.Φ = {ιE}) : (dualBasisMatrix₂ ιE B X)ᵀ * embeddingMatrix ιE B X = 1 := by
  ext a b
  have mem : ∀ c : n × X.Φ, c.2.1 = ιE := fun c => Finset.mem_singleton.1 (hX ▸ c.2.2)
  have hab : a = b ↔ a.1 = b.1 :=
    ⟨fun h => h ▸ rfl, fun h => Prod.ext h (Subtype.ext ((mem a).trans (mem b).symm))⟩
  have hd := congrArg ιE (B.dual a.1 b.1)
  rw [← sum_phi (K := K) ιE] at hd
  have hs : ∀ σ : ↥(Φ E ιE K), σ.1.comp (algebraMap E K) = ιE := fun σ => (Finset.mem_filter.1 σ.2).2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dualBasisMatrix₂, embeddingMatrix, Matrix.of_apply, mem, hs, if_true, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Matrix.one_apply, hab]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
    map_mul] at hd
  rw [hd]
  split <;> simp

theorem gauss_eq_gauss_in_coordinates (hX : X.Φ = {ιE}) {d : ℕ} (hd : Fintype.card (TypeEmbeddingIndex E ιE K) = d)
    (v : Fin d → GL (Fin 1) K × GL (Fin 1) K) (α : Fra (Φ E ιE K) 1) :
    gau (List.ofFn v) α = ArtinSoluble.Z.K.gauss
      (fun a => metricSubfieldCoords ιE B X (v (finCongr hd (Fintype.equivFin _ ((nonempty_equiv ιE B X hX).some a)))))
      (conv ιE B X (cA ιE B X) α) := by
  have h := nonempty_equiv ιE B X hX
  set e := h.some with he
  let A : GL (n × X.Φ) ℂ :=
    ⟨(embeddingMatrix ιE B X).submatrix e id, (dualBasisMatrix₂ ιE B X)ᵀ.submatrix id e, by
      rw [mul_eq_one_comm, Matrix.submatrix_mul_equiv, dual_mul ιE B X hX, Matrix.submatrix_id_id], by
      rw [Matrix.submatrix_mul_equiv, dual_mul ιE B X hX, Matrix.submatrix_id_id]⟩
  have hpush := ArtinAllFieldsProofs.Z.X.headGaussPush_holds
  have hre := ArtinAllFieldsProofs.Z.X.headGaussReindex_holds
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussPush at hpush
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussReindex at hre
  let M : TypeEmbeddingIndex E ιE K → Matrix (TypeEmbeddingIndex E ιE K) (TypeEmbeddingIndex E ιE K) ℂ :=
    fun i => ArtinSoluble.L.Op.metric (.refl _) (Φ E ιE K) ((List.ofFn v).getD (Fintype.equivFin _ i) 1)
  have hg : gau (List.ofFn v) α = ArtinSoluble.Z.K.gauss M (liftK ιE α) := rfl
  have h1 := hre _ (n × X.Φ) e.symm M (liftK ιE α)
  have h2 := hpush (n × X.Φ) A (fun a => (M (e a)).submatrix e e) (fun l u => liftK ιE α (l ∘ e.symm) (u ∘ e.symm))
  simp only [Equiv.symm_symm] at h1
  rw [hg, ← h1, ← h2]
  congr 1
  · funext a
    have hw : (List.ofFn v).getD (Fintype.equivFin _ (e a)) 1 = v (finCongr hd (Fintype.equivFin _ (e a))) := by
      rw [List.getD_eq_getElem _ _ (by simp ; exact (finCongr hd (Fintype.equivFin _ (e a))).2)]
      simp
      rfl
    show ((embeddingMatrix ιE B X).submatrix e id)ᵀ * (M (e a)).submatrix e e * ((embeddingMatrix ιE B X).submatrix e id).map star = _
    simp only [metricSubfieldCoords, M, hw, Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  · funext l u
    have hdet : A⁻¹.val.det = ((embeddingMatrix ιE B X).submatrix e id).det⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Matrix.det_mul]
      exact (congrArg Matrix.det A.inv_mul).trans Matrix.det_one
    simp only [conv, cA, dif_pos h, ArtinSoluble.Z.K.push, LinearMap.coe_mk, AddHom.coe_mk, inv_inv, hdet]
    refine congrArg₂ (fun x y => _ * liftK ιE α x y) ?_ ?_
    · funext i
      simp [A, Matrix.mulVec, dotProduct]
    · funext i
      show (u ᵥ* (dualBasisMatrix₂ ιE B X)ᵀ.submatrix id e) (e.symm i) = _
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

end ArtinAllFieldsLemmas.GaussThetaCocycleCoordinates

open ArtinAllFieldsLemmas.GaussThetaCocycleCoordinates in
theorem ArtinAllFieldsProofs.Z.X.gaussThetaCocycleInCoordinates_holds : ArtinAllFieldsProofs.Z.X.GaussThetaCocycleInCoordinates := by
  unfold ArtinAllFieldsProofs.Z.X.GaussThetaCocycleInCoordinates
  intro p _ ι E _ _ ιE hs X hX K _ _ _ n _ _ B
  have hd : Fintype.card (ArtinAllFieldsProofs.Z.X.TypeEmbeddingIndex E ιE K) = ArtinSoluble.Z.K.dim E n := by
    simp [ArtinAllFieldsProofs.Z.X.TypeEmbeddingIndex, card_phi, card_n B, ArtinSoluble.Z.K.dim, hs.quad]
  let π : Equiv.Perm (n × X.Φ) :=
    (nonempty_equiv ιE B X hX.2.1).some.trans ((Fintype.equivFin _).trans ((finCongr hd).trans (X.ord n)))
  refine ⟨Equiv.Perm.sign π, fun v α => ?_⟩
  have hperm := ArtinAllFieldsProofs.Z.X.headGaussPerm_holds
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussPerm at hperm
  rw [gauss_eq_gauss_in_coordinates ιE B X hX.2.1 hd v α,
    ← hperm (n × X.Φ) π (fun a => ArtinAllFieldsProofs.Z.X.metricSubfieldCoords ιE B X (v ((X.ord n).symm a))) _]
  simp [π]
