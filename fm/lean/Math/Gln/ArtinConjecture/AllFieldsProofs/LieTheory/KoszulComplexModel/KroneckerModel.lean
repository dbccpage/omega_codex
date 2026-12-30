import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosQ AutomorphicCohomology.UnipotentRadicalStructureProof

namespace ArtinAllFieldsLemmas.KroneckerModel

theorem deg_kron {κ κ' δ : Type} [Fintype κ] [Fintype δ] [DecidableEq δ] (A : Matrix (Finset κ') (Finset κ) ℂ)
    (hA : ∀ S T, S.card ≠ T.card → A S T = 0) (i : ℕ) (v : Finset κ × δ → ℂ) (hv : ∀ S r, S.card ≠ i → v (S, r) = 0)
    (S : Finset κ') (r : δ) (hS : S.card ≠ i) :
    (Matrix.kroneckerMap (· * ·) A (1 : Matrix δ δ ℂ) *ᵥ v) (S, r) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : p.1.card = i
  · simp [Matrix.kroneckerMap_apply, hA S p.1 (h ▸ hS)]
  · have : v p = 0 := hv p.1 p.2 h
    simp [this]

theorem FM_cix_eq_Ebm {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} (l : ArtinGalois.RCt.WeightWithModels E (a + b))
    (c : (Fin a × Fin b) × (E →+* ℂ)) :
    KoszulModelOperators l (complexCoordinateIndex E a b c) = Ebm l c.2 (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2) := by
  simp [KoszulModelOperators, blockOperatorAtRoot, complexCoordinateIndex]

theorem Pe_mul_apply_cix {E : CharactersWithLocalConditions.Fld} [NumberField E] {a b : ℕ} {κ : Type}
    (Pn : Matrix ((Fin a × Fin b) × (E →+* ℂ)) κ ℂ)
    (c : (Fin a × Fin b) × (E →+* ℂ)) (j : κ) : (IndexPermutationMatrix₂ E a b * Pn) (complexCoordinateIndex E a b c) j = Pn c j := by
  simp [IndexPermutationMatrix₂, Matrix.mul_apply, Matrix.one_apply]

end ArtinAllFieldsLemmas.KroneckerModel

open ArtinAllFieldsLemmas.KroneckerModel in
theorem ArtinAllFieldsProofs.P3_11.glM_holds : ArtinAllFieldsProofs.P3_11.GlM := by
  unfold ArtinAllFieldsProofs.P3_11.GlM
  intro hK hD E _ _ a b l κ _ _ U W' hL i δ'' _ _ W'' z hz
  obtain ⟨Pm, Pn, h, h', hU, hW⟩ := hL
  obtain ⟨z1, z2, z3⟩ := hz
  have hPn : (IndexPermutationMatrix₂ E a b * Pn) * (Pm * Pe' E a b) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pn, h, Matrix.one_mul, Pe_mul_rightInverse]
  have hPm : (Pm * Pe' E a b) * (IndexPermutationMatrix₂ E a b * Pn) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Pe' E a b), inv_mul_indexPermutationMatrix, Matrix.one_mul, h']
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK κ (Fin (rE E * (a * b))) l.δ _ _ hPn hPm (KoszulModelOperators l)
  set Φ := Matrix.kroneckerMap (· * ·) (MinorMatrix₂ (Pm * Pe' E a b)ᵀ) (1 : Matrix l.δ l.δ ℂ) with hΦ
  set Ψ := Matrix.kroneckerMap (· * ·) (MinorMatrix₂ (IndexPermutationMatrix₂ E a b * Pn)ᵀ) (1 : Matrix l.δ l.δ ℂ) with hΨ
  have hkos : koszulDifferentialMatrix U = koszulOperatorMatrix (fun j => ∑ c, (IndexPermutationMatrix₂ E a b * Pn) c j • KoszulModelOperators l c) := by
    have e : ∀ j, CoordinateDerivativeAtZero U j = ∑ c, (IndexPermutationMatrix₂ E a b * Pn) c j • KoszulModelOperators l c := by
      intro j
      rw [hD E a b l κ Pn U hU j, ← Equiv.sum_comp (complexCoordinateIndex E a b)]
      simp only [Pe_mul_apply_cix, FM_cix_eq_Ebm]
    ext p q
    simp only [koszulDifferentialMatrix, koszulOperatorMatrix, koszulIndexSign, Matrix.of_apply, e]
  rw [← hkos] at k4
  have hdΨ : koszulDifferentialMatrix U * Ψ = Ψ * koszulOperatorMatrix (KoszulModelOperators l) := by
    calc koszulDifferentialMatrix U * Ψ = (Ψ * Φ) * (koszulDifferentialMatrix U * Ψ) := by rw [k2, Matrix.one_mul]
      _ = Ψ * (Φ * koszulDifferentialMatrix U) * Ψ := by simp only [Matrix.mul_assoc]
      _ = Ψ * (koszulOperatorMatrix (KoszulModelOperators l) * (Φ * Ψ)) := by rw [k4]; simp only [Matrix.mul_assoc]
      _ = Ψ * koszulOperatorMatrix (KoszulModelOperators l) := by rw [k1, Matrix.mul_one]
  have dΨ : ∀ v, Deg i v → Deg i (Ψ *ᵥ v) := by
    intro v hv
    exact deg_kron _ (fun S T hST => dif_neg (Ne.symm hST)) i v hv
  have dΦ : ∀ v, Deg i v → Deg i (Φ *ᵥ v) := by
    intro v hv
    exact deg_kron _ k3 i v hv
  have cΨ : ∀ v, koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0 → koszulDifferentialMatrix U *ᵥ (Ψ *ᵥ v) = 0 := by
    intro v hv
    rw [Matrix.mulVec_mulVec, hdΨ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  refine ⟨z ∘ₗ Ψ.mulVecLin, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨v, v1, v2, v3⟩ := z1 w
    refine ⟨Φ *ᵥ v, dΦ v v1, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← k4, ← Matrix.mulVec_mulVec, v2, Matrix.mulVec_zero]
    · simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, k2, Matrix.one_mulVec, v3]
  · intro v v1 v2
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [z2 _ (dΨ v v1) (cΨ v v2)]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨Φ *ᵥ u, ?_⟩
      rw [Matrix.mulVec_mulVec, ← k4, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec, k1, Matrix.one_mulVec]
    · rintro ⟨u, hu⟩
      refine ⟨Ψ *ᵥ u, ?_⟩
      rw [Matrix.mulVec_mulVec, hdΨ, ← Matrix.mulVec_mulVec, hu]
  · intro g v v1 v2
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [← z3 g _ (dΨ v v1) (cΨ v v2)]
    congr 1
    have e : Φ * W' g = RcM l (tP g) * Φ := by
      rw [hW g]
      simp only [RcM, tP, LeviExteriorRep, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← k5]
      congr 4
      simp only [complexifiedBlockAction]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Pe' E a b) (IndexPermutationMatrix₂ E a b), inv_mul_indexPermutationMatrix, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Pe' E a b) (IndexPermutationMatrix₂ E a b), inv_mul_indexPermutationMatrix, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc Ψ * RcM l (tP g) = Ψ * (RcM l (tP g) * Φ) * Ψ := by
          simp only [Matrix.mul_assoc, k1, Matrix.mul_one]
      _ = Ψ * (Φ * W' g) * Ψ := by rw [e]
      _ = W' g * Ψ := by rw [← Matrix.mul_assoc, k2, Matrix.one_mul]
