import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing
def LandherrRankFour : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F),
  UnitaryLift.Unr F → βᴴ = β →
  (∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex 2 → ℂ), Module.finrank ℂ P = 2 ∧ Module.finrank ℂ N = 2 ∧
    (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0)) →
  (∃ (x : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F), x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) →
  ∃ γ : GL (UnitaryLift.EvenUnitaryIndex 2) F, γ.valᴴ * β * γ.val = UnitaryLift.EvenFormMatrix 2 F
end MiddleDegreeVanishing
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.LandherrRankFour
def signatureSigns₂ : UnitaryLift.EvenUnitaryIndex 2 → ℂ := Sum.elim (fun _ => 1) fun _ => -1
def SignatureMatrixTwoTwo : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := diagonal signatureSigns₂
theorem signatureMatrix_mul_self₂ : SignatureMatrixTwoTwo * SignatureMatrixTwoTwo = 1 := by
  rw [SignatureMatrixTwoTwo, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext k; rcases k with k | k <;> simp [signatureSigns₂]
theorem signatureMatrix_conjTranspose₂ : SignatureMatrixTwoTwoᴴ = SignatureMatrixTwoTwo := by
  rw [SignatureMatrixTwoTwo, diagonal_conjTranspose]; congr 1; funext k; rcases k with k | k <;> simp [signatureSigns₂]
variable {n : Type} [Fintype n] [DecidableEq n]
theorem le_card (M : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] (P : Submodule ℂ (n → ℂ))
    (hP : ∀ v ∈ P, v ≠ 0 → ∃ k, p k ∧ (M *ᵥ v) k ≠ 0) : Module.finrank ℂ P ≤ Fintype.card {k // p k} := by
  by_contra hlt
  rw [not_le] at hlt
  let L : P →ₗ[ℂ] ({k // p k} → ℂ) :=
    LinearMap.pi fun k => (LinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ) k.1).comp (M.mulVecLin.comp P.subtype)
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by rwa [Module.finrank_fintype_fun_eq_card])
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨k, hk, hne⟩ := hP w.1 w.2 (fun e => hw0 (Subtype.ext e))
  exact hne (congrFun (LinearMap.mem_ker.1 hw) ⟨k, hk⟩)
section gen
variable {H : Matrix n n ℂ} (hH : H.IsHermitian)
include hH
abbrev eigenvectorMatrix₂ : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
theorem spec : H = eigenvectorMatrix₂ hH * diagonal (fun k => (hH.eigenvalues k : ℂ)) * star (eigenvectorMatrix₂ hH) := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl
theorem form_re (v : n → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).re =
    ∑ k, hH.eigenvalues k * Complex.normSq ((star (eigenvectorMatrix₂ hH) *ᵥ v) k) := by
  have e : star v ⬝ᵥ (H *ᵥ v) = star (star (eigenvectorMatrix₂ hH) *ᵥ v) ⬝ᵥ
      (diagonal (fun k => (hH.eigenvalues k : ℂ)) *ᵥ (star (eigenvectorMatrix₂ hH) *ᵥ v)) := by
    conv_lhs => rw [spec hH]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
  rw [e, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, ← mul_assoc, mul_comm (star _), mul_assoc]
  rw [show ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) from fun z => Complex.normSq_eq_conj_mul_self.symm,
    ← Complex.ofReal_mul, Complex.ofReal_re]
theorem card_pos (P : Submodule ℂ (n → ℂ)) (hP : ∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) :
    Module.finrank ℂ P ≤ Fintype.card {k // 0 < hH.eigenvalues k} := by
  refine le_card (star (eigenvectorMatrix₂ hH)) _ P fun v hv h0 => ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have h := hP v hv h0
  rw [form_re hH] at h
  refine h.not_ge (Finset.sum_nonpos fun k _ => ?_)
  by_cases hk : 0 < hH.eigenvalues k
  · rw [hc k hk, map_zero, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (Complex.normSq_nonneg _)
theorem card_neg (N : Submodule ℂ (n → ℂ)) (hN : ∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (H *ᵥ v)).re < 0) :
    Module.finrank ℂ N ≤ Fintype.card {k // hH.eigenvalues k < 0} := by
  refine le_card (star (eigenvectorMatrix₂ hH)) _ N fun v hv h0 => ?_
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have h := hN v hv h0
  rw [form_re hH] at h
  refine h.not_ge (Finset.sum_nonneg fun k _ => ?_)
  by_cases hk : hH.eigenvalues k < 0
  · rw [hc k hk, map_zero, mul_zero]
  · exact mul_nonneg (not_lt.1 hk) (Complex.normSq_nonneg _)
end gen
theorem exists_congruent_of_signature_sylvester {H : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (hH : H.IsHermitian) (P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex 2 → ℂ))
    (hp : Module.finrank ℂ P = 2) (hn : Module.finrank ℂ N = 2)
    (hP : ∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) (hN : ∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (H *ᵥ v)).re < 0) :
    ∃ z : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ, H = z.valᴴ * SignatureMatrixTwoTwo * z.val := by
  have c1 := card_pos hH P hP
  have c2 := card_neg hH N hN
  rw [hp, Fintype.card_subtype] at c1
  rw [hn, Fintype.card_subtype] at c2
  set l := hH.eigenvalues
  have dj : Disjoint (Finset.univ.filter fun k => 0 < l k) (Finset.univ.filter fun k => l k < 0) :=
    Finset.disjoint_filter.2 fun k _ h1 h2 => lt_asymm h1 h2
  have cu := Finset.card_union_of_disjoint dj
  have c4 : (Finset.univ.filter fun k => 0 < l k ∨ l k < 0).card = 4 := by
    by_contra h
    have := Finset.card_le_univ (Finset.univ.filter fun k => 0 < l k ∨ l k < 0)
    rw [Finset.filter_or] at h this
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have sgn_of : ∀ k, ¬ 0 < l k → l k < 0 := by
    intro k hk
    by_contra hk'
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun k => 0 < l k ∨ l k < 0) (x := k)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]; exact ⟨hk, hk'⟩)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  rw [Finset.filter_or] at c4
  have h1 : Fintype.card {k // 0 < l k} = 2 := by rw [Fintype.card_subtype]; omega
  have h2 : Fintype.card {k // ¬ 0 < l k} = 2 := by
    rw [Fintype.card_subtype_compl, h1]; rfl
  let e : UnitaryLift.EvenUnitaryIndex 2 ≃ UnitaryLift.EvenUnitaryIndex 2 := (Equiv.sumCongr (Fintype.equivFinOfCardEq h1).symm
    (Fintype.equivFinOfCardEq h2).symm).trans (Equiv.sumCompl fun k => 0 < l k)
  have he : ∀ k, signatureSigns₂ k * ((|l (e k)| : ℝ) : ℂ) = l (e k) := by
    rintro (a | a)
    · have := ((Fintype.equivFinOfCardEq h1).symm a).2
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, signatureSigns₂,
        Sum.elim_inl, one_mul, abs_of_pos this]
    · have := sgn_of _ ((Fintype.equivFinOfCardEq h2).symm a).2
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, signatureSigns₂,
        Sum.elim_inr, abs_of_neg this]
      push_cast; ring
  let s : UnitaryLift.EvenUnitaryIndex 2 → ℂ := fun m => ((Real.sqrt |l m| : ℝ) : ℂ)
  let A : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ := diagonal s * star (eigenvectorMatrix₂ hH)
  have hd : diagonal (star s) * diagonal (signatureSigns₂ ∘ e.symm) * diagonal s = diagonal fun k => (l k : ℂ) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext m
    have h3 := he (e.symm m)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3]
    simp only [s, Pi.star_apply, Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm _ (signatureSigns₂ _), mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  have key : H = (A.submatrix e id)ᴴ * SignatureMatrixTwoTwo * A.submatrix e id := by
    have hS : SignatureMatrixTwoTwo = (diagonal (signatureSigns₂ ∘ e.symm)).submatrix e e := by
      rw [SignatureMatrixTwoTwo, submatrix_diagonal_equiv]; congr 1; funext k
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hS, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
    conv_lhs => rw [spec hH, ← hd]
    simp only [A, conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hdet : (A.submatrix e id).det ≠ 0 := by
    intro h0
    have h4 : H.det = 0 := by rw [key, det_mul, det_mul, h0, mul_zero]
    rw [hH.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at h4
    obtain ⟨k, -, hk⟩ := h4
    have hk' : l k = 0 := Complex.ofReal_eq_zero.1 hk
    by_cases h : 0 < l k
    · exact h.ne' hk'
    · exact (sgn_of k h).ne hk'
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hdet, key⟩
end LandherrRankFour
end MiddleDegreeVanishing
end
end
