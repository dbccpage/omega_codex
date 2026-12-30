import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.LowestComponents
open Matrix Module Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.DualCoefficientModule
open UnitaryBaseChange.UnitaryModuleCohomology
theorem standardInner_apply {J : Type} [Fintype J] (x y : J → ℂ) : ipU J x y = ∑ p, starRingEnd ℂ (x p) * y p := rfl
theorem standardInner_posDef (J : Type) [Fintype J] : LocalHarmonicAnalysis.PD (ipU J) := by
  refine ⟨fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
    have e : ipU J x x = ((∑ q, Complex.normSq (x q) : ℝ) : ℂ) := by
      rw [standardInner_apply]; push_cast; exact Finset.sum_congr rfl fun q _ => (Complex.normSq_eq_conj_mul_self).symm
    rw [e, Complex.ofReal_re]
    exact Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _) ⟨p, Finset.mem_univ p, Complex.normSq_pos.2 hp⟩
  · simp only [standardInner_apply, map_sum, map_mul, Complex.conj_conj]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
theorem standardInner_toLin_conjTranspose {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (v u : J → ℂ) :
    ipU J (Matrix.toLin' A v) u = ipU J v (Matrix.toLin' Aᴴ u) := by
  simp only [standardInner_apply, Matrix.toLin'_apply, mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [RCLike.star_def]; ring
variable {ι : Type} [Fintype ι] [LinearOrder ι] {δ : Type} [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem toLin_alg (M : Matrix δ δ ℂ) : Matrix.toLin' M = Matrix.toLinAlgEquiv' M := rfl
theorem gl_xi (w : Coef δ lam) : GlRelations fun a b => w.ξ (single a b 1) := fun a b c d => by
  have e : ∀ a b c d : ι, (single a b 1 : Matrix ι ι ℂ) * single c d 1 = if b = c then single a d 1 else 0 := by
    intro a b c d
    split_ifs with h
    · subst h; simp [single_mul_single_same]
    · simp [single_mul_single_of_ne, h]
  rw [← w.br, e, e]
  split_ifs <;> simp
theorem gl_eta (w : Coef δ lam) : GlRelations (dualCoefficientAction w) := fun a b c d => by
  have hM := gl_xi w a b c d
  simp only at hM
  have key : (-(w.ξ (single a b 1))ᵀ) * (-(w.ξ (single c d 1))ᵀ) - (-(w.ξ (single c d 1))ᵀ) * (-(w.ξ (single a b 1))ᵀ) =
      (if b = c then -(w.ξ (single a d 1))ᵀ else 0) - (if d = a then -(w.ξ (single c b 1))ᵀ else 0) := by
    have : (-(w.ξ (single a b 1))ᵀ) * (-(w.ξ (single c d 1))ᵀ) - (-(w.ξ (single c d 1))ᵀ) * (-(w.ξ (single a b 1))ᵀ) =
        -(w.ξ (single a b 1) * w.ξ (single c d 1) - w.ξ (single c d 1) * w.ξ (single a b 1))ᵀ := by
      simp only [neg_mul_neg, ← transpose_mul, transpose_sub]; abel
    rw [this, hM]
    split_ifs <;> simp [transpose_sub]
    all_goals abel
  simp only [dualCoefficientAction, toLin_alg]
  rw [← map_mul, ← map_mul, ← map_sub, key]
  split_ifs <;> simp
theorem adj_eta (w : Coef δ lam) (a b : ι) (v u : δ → ℂ) : ipU δ (dualCoefficientAction w a b v) u = ipU δ v (dualCoefficientAction w b a u) := by
  simp only [dualCoefficientAction]
  rw [standardInner_toLin_conjTranspose]
  congr 3
  rw [conjTranspose_neg, ← w.adj a b]
  ext i j; simp
theorem trace_eta (w : Coef δ lam) (m : ℕ) : (of (dualCoefficientAction w) ^ m).trace = Matrix.toLin' (UnitaryWhittaker.pp lam m • (1 : Matrix δ δ ℂ)) := by
  have e1 : of (dualCoefficientAction w) = ((Matrix.toLinAlgEquiv' : Matrix δ δ ℂ ≃ₐ[ℂ] _) : Matrix δ δ ℂ →+* End ℂ (δ → ℂ)).mapMatrix
      (Matrix.of fun a b => -(w.ξ (single a b 1))ᵀ) := by
    ext1 a b; rfl
  rw [e1, ← map_pow, ← w.inf m]
  exact (AddMonoidHom.map_trace (((Matrix.toLinAlgEquiv' : Matrix δ δ ℂ ≃ₐ[ℂ] _) : Matrix δ δ ℂ →+* End ℂ (δ → ℂ))).toAddMonoidHom _).symm
end UnitaryBaseChange.DualCoefficientModule
namespace UnitaryBaseChange.UnitaryModuleCohomology
open UnitaryBaseChange.DualCoefficientModule
theorem stEta : StEta := by
  intro ι _ _ δ _ _ lam w
  refine ⟨{ ip := ipU δ, pd := ipU_posDef δ, E := dualCoefficientAction w, gl := gl_eta w, adj := fun a b v u => ?_,
            fin := fun v => ⟨⊤, inferInstance, trivial, fun _ _ _ _ _ => trivial⟩ }, rfl, rfl, fun v => ?_⟩
  · simp [adj_eta]
  · refine mem_Inf.2 fun m => ?_
    show (of (dualCoefficientAction w) ^ m).trace v = _
    rw [trace_eta]; simp
end UnitaryBaseChange.UnitaryModuleCohomology
