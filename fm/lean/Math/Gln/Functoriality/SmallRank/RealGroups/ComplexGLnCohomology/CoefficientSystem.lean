import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsPrincipalSeries
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
def IsCoef (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (dW : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ∀ Z p q, HasDerivAt (fun t : ℝ => (ξ (matrixExpGL Z t) ⊗ₖ ξ (Sy.cartanInvolutionGL (matrixExpGL Z t))) p q) (dW Z p q) 0
theorem cartanInvolutionGL_expG (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Sy.cartanInvolutionGL (matrixExpGL Z t) = matrixExpGL (-Zᴴ) t := by
  have e : (matrixExpGL Z t)⁻¹ = matrixExpGL Z (-t) := inv_eq_of_mul_eq_one_left (by rw [← expG_add, neg_add_cancel, expG_zero])
  refine Units.ext ?_
  rw [Sy.cTu_val, e, expG_val, expG_val, ← Matrix.exp_conjTranspose, conjTranspose_smul]
  simp
variable {dW : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
theorem dW_eq_kronecker_sum (h : Alg ξ) (hc : IsCoef ξ dW) (Z) : dW Z = dX ξ Z ⊗ₖ 1 + 1 ⊗ₖ dX ξ (-Zᴴ) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  have a := (h.has Z p1 q1).mul (h.has (-Zᴴ) p2 q2)
  refine (hc Z (p1, p2) (q1, q2)).unique ((a.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_)
  · simp only [kroneckerMap_apply, cartanInvolutionGL_expG]; rfl
  · simp [expG_zero, Matrix.add_apply, kroneckerMap_apply, add_comm]
theorem dX_smul (h : Alg ξ) (c : ℂ) (X) : dX ξ (c • X) = c • dX ξ X := by
  obtain ⟨L, hL⟩ := h.lin
  rw [← hL, ← hL, map_smul]
theorem dX_map_neg (h : Alg ξ) (X) : dX ξ (-X) = -dX ξ X := by
  obtain ⟨L, hL⟩ := h.lin
  rw [← hL, ← hL, map_neg]
theorem eI (a b : Fin n) : -(I • (single a b (1 : ℂ)))ᴴ = I • single b a 1 := by
  rw [conjTranspose_smul, conjTranspose_single, star_one]
  simp only [Complex.star_def, conj_I, neg_smul, neg_neg]
theorem dWE (h : Alg ξ) (hc : IsCoef ξ dW) (a b) : dW (single a b 1) = MatrixUnitDerivativeMatrix ξ a b ⊗ₖ 1 + (-1 : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ MatrixUnitDerivativeMatrix ξ b a) ∧
    dW (I • single a b 1) = I • (MatrixUnitDerivativeMatrix ξ a b ⊗ₖ 1) + I • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ MatrixUnitDerivativeMatrix ξ b a) := by
  refine ⟨?_, ?_⟩
  · rw [dW_eq_kronecker_sum h hc, conjTranspose_single, star_one, dX_map_neg h, ← neg_one_smul ℂ (dX ξ _), kronecker_smul]; rfl
  · rw [dW_eq_kronecker_sum h hc, eI, dX_smul h, dX_smul h, smul_kronecker, kronecker_smul]; rfl
theorem hol_W (h : Alg ξ) (hc : IsCoef ξ dW) (a b) : holomorphicPartMatrix (A := Matrix _ _ ℂ) dW a b = MatrixUnitDerivativeMatrix ξ a b ⊗ₖ 1 := by
  obtain ⟨e1, e2⟩ := dWE h hc a b
  simp only [holomorphicPartMatrix, of_apply, e1, e2]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
theorem anti_W (h : Alg ξ) (hc : IsCoef ξ dW) (a b) : antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW a b = (-1 : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ MatrixUnitDerivativeMatrix ξ b a) := by
  obtain ⟨e1, e2⟩ := dWE h hc a b
  simp only [antiholomorphicPartMatrix, of_apply, e1, e2]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_mul_I | linear_combination (-1 / 2 : ℂ) * I_mul_I
def k1 : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun x := x ⊗ₖ 1
  map_one' := by simp
  map_mul' x y := by rw [← mul_kronecker_mul]; simp
  map_zero' := by simp
  map_add' x y := by simp [add_kronecker]
def k2 : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ where
  toFun x := 1 ⊗ₖ x
  map_one' := by simp
  map_mul' x y := by rw [← mul_kronecker_mul]; simp
  map_zero' := by simp
  map_add' x y := by simp [kronecker_add]
theorem tr_map {ι B C : Type} [Fintype ι] [DecidableEq ι] [Ring B] [Ring C] (f : B →+* C) (M : Matrix ι ι B) (k : ℕ) :
    ((M.map f) ^ k).trace = f (M ^ k).trace := by
  have : (M.map f) ^ k = (M ^ k).map f := (map_pow f.mapMatrix M k).symm
  rw [this, Matrix.trace, Matrix.trace, map_sum]; rfl
theorem k_sc (f : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hf : ∀ (c : ℂ) x, f (c • x) = c • f x) (c : ℂ) :
    f (c • 1) = c • 1 := by rw [hf, map_one]
theorem W_lie (h : Alg ξ) (hc : IsCoef ξ dW) : IsRealLieHom (A := Matrix _ _ ℂ) dW := fun X Y => by
  have e : -(X * Y - Y * X)ᴴ = (-Xᴴ) * (-Yᴴ) - (-Yᴴ) * (-Xᴴ) := by
    simp [conjTranspose_mul]
  have c : ∀ x y : Matrix (Fin d) (Fin d) ℂ, k2 y * k1 x = k1 x * k2 y := fun x y => by
    show (1 ⊗ₖ y) * (x ⊗ₖ 1) = (x ⊗ₖ 1) * (1 ⊗ₖ y)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have q : ∀ Z, dW Z = k1 (dX ξ Z) + k2 (dX ξ (-Zᴴ)) := dW_eq_kronecker_sum h hc
  simp only [q, e, lie_dX_commutator h, map_sub, map_mul, add_mul, mul_add, c]
  abel
theorem W_val {a : Fin n → ℤ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hc : IsCoef ξ dW) (m : ℕ) :
    ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i)) m • 1 ∧
    ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) m • 1 := by
  have hA : Alg ξ := h.1
  have e1 : -(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ = (-(MatrixUnitDerivativeMatrix ξ)ᵀ).map k1 := by
    ext1 x y
    simp only [Matrix.neg_apply, transpose_apply, hol_W hA hc, Matrix.map_apply]
    show _ = k1 _
    rw [map_neg]; rfl
  have e2 : -(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ = (MatrixUnitDerivativeMatrix ξ).map k2 := by
    ext1 x y
    simp only [Matrix.neg_apply, transpose_apply, anti_W hA hc, Matrix.map_apply]
    show _ = k2 _
    rw [neg_one_smul, neg_neg]; rfl
  rw [e1, e2, tr_map, tr_map, val_dual h, val_self h]
  exact ⟨k_sc _ (fun c x => smul_kronecker _ _ _) _, k_sc _ (fun c x => kronecker_smul _ _ _) _⟩
section w3
variable {ν κ V : Type} [Fintype ν] [LinearOrder ν] [Fintype κ] [AddCommGroup V] [Module ℂ V] (B : RealCartanDecompositionBases (Fin n) ν κ)
  (D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Module.End ℂ V)
theorem w3v (W : W1) {a : Fin n → ℤ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hc : IsCoef ξ dW) (hD : IsRealLieHom D) (cl : ∀ c, B.Inv D dW c → B.d D dW c = 0)
    {c} (hi : B.Inv D dW c) (m : ℕ) (S : Finset ν) (p) :
    ((holomorphicPartMatrix D) ^ m).trace (c (S, p)) = UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i)) m • c (S, p) ∧
    ((antiholomorphicPartMatrix D) ^ m).trace (c (S, p)) = UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) m • c (S, p) := by
  obtain ⟨w1, w2⟩ := W (Fin n) ν κ (Fin d × Fin d) V B D dW hD (W_lie h.1 hc) cl c hi m S p
  obtain ⟨v1, v2⟩ := W_val h hc m
  rw [v1] at w1
  rw [v2] at w2
  refine ⟨w1.trans ?_, w2.trans ?_⟩ <;>
  · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
end w3
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem continuous_alg_entry (h : Alg ξ) (i j) : Continuous fun g => ξ g i j := LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (h.sm i j)
def HermitianIntegrand (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (k : MaximalCompactGL ℂ n) : Matrix (Fin d) (Fin d) ℂ := (ξ k.1⁻¹)ᴴ * ξ k.1⁻¹
theorem continuous_hermitianIntegrand (h : Alg ξ) (i j) : Continuous fun k : MaximalCompactGL ℂ n => HermitianIntegrand ξ k i j := by
  simp only [HermitianIntegrand, Matrix.mul_apply, conjTranspose_apply]
  refine continuous_finsetSum _ fun c _ => ?_
  have q : ∀ a b, Continuous fun k : MaximalCompactGL ℂ n => ξ k.1⁻¹ a b := fun a b => (continuous_alg_entry h a b).comp (continuous_subtype_val.inv)
  exact (continuous_star.comp (q c i)).mul (q c j)
theorem integrable_hermitianIntegrand (h : Alg ξ) (i j) : Integrable (fun k : MaximalCompactGL ℂ n => HermitianIntegrand ξ k i j) (hm _) :=
  have := hm_isHaarMeasure (MaximalCompactGL ℂ n)
  (continuous_hermitianIntegrand h i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def AveragedHermitianMatrix₂ (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : Matrix (Fin d) (Fin d) ℂ := of fun i j => ∫ k : MaximalCompactGL ℂ n, HermitianIntegrand ξ k i j ∂hm _
theorem Hi_conj (h : Alg ξ) (A B : Matrix (Fin d) (Fin d) ℂ) (i j) : (A * AveragedHermitianMatrix₂ ξ * B) i j = ∫ k : MaximalCompactGL ℂ n, (A * HermitianIntegrand ξ k * B) i j ∂hm _ := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun b _ => ?_]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => ((integrable_hermitianIntegrand h a b).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const, integral_const_mul]; rfl
  · exact integrable_finsetSum _ fun a _ => ((integrable_hermitianIntegrand h a b).const_mul _).mul_const _
theorem Hi_inv (h : Alg ξ) (k₀ : MaximalCompactGL ℂ n) : (ξ k₀.1)ᴴ * AveragedHermitianMatrix₂ ξ * ξ k₀.1 = AveragedHermitianMatrix₂ ξ := by
  have := hm_isHaarMeasure (MaximalCompactGL ℂ n)
  ext i j
  rw [Hi_conj h]
  have e : ∀ k : MaximalCompactGL ℂ n, ((ξ k₀.1)ᴴ * HermitianIntegrand ξ k * ξ k₀.1) i j = HermitianIntegrand ξ (k₀⁻¹ * k) i j := fun k => by
    simp only [HermitianIntegrand, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, map_mul, conjTranspose_mul, Matrix.mul_assoc]
  simp only [e]
  exact integral_mul_left_eq_self (fun k : MaximalCompactGL ℂ n => HermitianIntegrand ξ k i j) k₀⁻¹
theorem hermitianIntegrand_conjTranspose (k : MaximalCompactGL ℂ n) : (HermitianIntegrand ξ k)ᴴ = HermitianIntegrand ξ k := by simp [HermitianIntegrand, conjTranspose_mul]
theorem Hi_herm (h : Alg ξ) : (AveragedHermitianMatrix₂ ξ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, AveragedHermitianMatrix₂, of_apply]
  rw [show star (∫ k : MaximalCompactGL ℂ n, HermitianIntegrand ξ k j i ∂hm _) = ∫ k : MaximalCompactGL ℂ n, star (HermitianIntegrand ξ k j i) ∂hm _ from (integral_conj).symm]
  refine integral_congr_ae (.of_forall fun k => ?_)
  have := congrFun (congrFun (hermitianIntegrand_conjTranspose (ξ := ξ) k) i) j
  simpa [conjTranspose_apply] using this
def nf (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (x : Fin d → ℂ) (k : MaximalCompactGL ℂ n) : ℝ := ∑ c, ‖(ξ k.1⁻¹ *ᵥ x) c‖ ^ 2
theorem nf_eq (x : Fin d → ℂ) (k : MaximalCompactGL ℂ n) : star x ⬝ᵥ (HermitianIntegrand ξ k *ᵥ x) = (nf ξ x k : ℂ) := by
  rw [HermitianIntegrand, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, nf, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl
theorem continuous_nf₂ (h : Alg ξ) (x : Fin d → ℂ) : Continuous (nf ξ x) := by
  have q : ∀ a b, Continuous fun k : MaximalCompactGL ℂ n => ξ k.1⁻¹ a b := fun a b => (continuous_alg_entry h a b).comp (continuous_subtype_val.inv)
  have : nf ξ x = fun k : MaximalCompactGL ℂ n => ∑ c, ‖∑ b, ξ k.1⁻¹ c b * x b‖ ^ 2 := rfl
  rw [this]
  exact continuous_finsetSum _ fun c _ => ((continuous_finsetSum _ fun b _ => (q c b).mul continuous_const).norm).pow 2
theorem nf_pos {x : Fin d → ℂ} (hx : x ≠ 0) (k : MaximalCompactGL ℂ n) : 0 < nf ξ x k := by
  have y0 : ξ k.1⁻¹ *ᵥ x ≠ 0 := fun e => hx (by
    have : ξ k.1 *ᵥ ξ k.1⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    rw [e, mulVec_zero] at this; exact this.symm)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 y0
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨c, Finset.mem_univ _, by
    have : ‖(ξ k.1⁻¹ *ᵥ x) c‖ ≠ 0 := norm_ne_zero_iff.2 hc
    positivity⟩
theorem Hi_pos (h : Alg ξ) : (AveragedHermitianMatrix₂ ξ).PosDef := .of_dotProduct_mulVec_pos (Hi_herm h) fun x hx => by
  have := hm_isHaarMeasure (MaximalCompactGL ℂ n)
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ n)
  have f1 : star x ⬝ᵥ (AveragedHermitianMatrix₂ ξ *ᵥ x) = ∫ k : MaximalCompactGL ℂ n, star x ⬝ᵥ (HermitianIntegrand ξ k *ᵥ x) ∂hm _ := by
    simp only [dotProduct, mulVec, AveragedHermitianMatrix₂, of_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((integrable_hermitianIntegrand h i j).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((integrable_hermitianIntegrand h i j).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_mul_const]
  obtain ⟨k₀, -, hk⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_nf₂ (ξ := ξ) h x).continuousOn
  have ce : ∫ k : MaximalCompactGL ℂ n, (nf ξ x k : ℂ) ∂hm _ = ((∫ k : MaximalCompactGL ℂ n, nf ξ x k ∂hm _ : ℝ) : ℂ) := integral_ofReal
  simp only [nf_eq] at f1
  rw [f1, ce]
  have : nf ξ x k₀ ≤ ∫ k : MaximalCompactGL ℂ n, nf ξ x k ∂hm _ := by
    have i2 : Integrable (nf ξ x) (hm (MaximalCompactGL ℂ n)) := (continuous_nf₂ h x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc nf ξ x k₀ = ∫ k : MaximalCompactGL ℂ n, nf ξ x k₀ ∂hm _ := by simp
      _ ≤ _ := integral_mono (integrable_const _) i2 fun k => hk (Set.mem_univ k)
  exact_mod_cast (nf_pos hx k₀).trans_le this
theorem ex_P (h : Alg ξ) : ∃ P P' : Matrix (Fin d) (Fin d) ℂ, P * P' = 1 ∧ P' * P = 1 ∧
    ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (P * ξ k * P')ᴴ * (P * ξ k * P') = 1 := by
  have hp := Hi_pos h
  obtain ⟨X, hX, -, e⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts (a := AveragedHermitianMatrix₂ ξ) hp.isHermitian
    (QuasispectrumRestricts.nnreal_of_nonneg hp.posSemidef.nonneg)
  have hs : Xᴴ = X := hX
  have dn : IsUnit X.det := by
    have : (AveragedHermitianMatrix₂ ξ).det ≠ 0 := hp.det_pos.ne'
    rw [← e, det_mul] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul this)
  have hs' : (X⁻¹)ᴴ = X⁻¹ := by rw [conjTranspose_nonsing_inv, hs]
  refine ⟨X, X⁻¹, mul_nonsing_inv X dn, nonsing_inv_mul X dn, fun k hk => ?_⟩
  have hi := Hi_inv h ⟨k, hk⟩
  simp only at hi
  rw [conjTranspose_mul, conjTranspose_mul, hs, hs']
  calc X⁻¹ * ((ξ k)ᴴ * X) * (X * ξ k * X⁻¹) = X⁻¹ * ((ξ k)ᴴ * (X * X) * ξ k) * X⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [e, hi, ← e, ← Matrix.mul_assoc, nonsing_inv_mul X dn, Matrix.one_mul, mul_nonsing_inv X dn]
def cjH (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) {P P' : Matrix (Fin d) (Fin d) ℂ} (h2 : P' * P = 1) (h1 : P * P' = 1) : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ where
  toFun g := P * ξ g * P'
  map_one' := by rw [map_one, Matrix.mul_one, h1]
  map_mul' x y := by
    rw [map_mul]
    calc P * (ξ x * ξ y) * P' = P * ξ x * 1 * ξ y * P' := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]
variable {a : Fin n → ℤ} {P P' : Matrix (Fin d) (Fin d) ℂ} (h2 : P' * P = 1) (h1 : P * P' = 1)
theorem cjH_apply₂ (g) : cjH ξ h2 h1 g = P * ξ g * P' := rfl
theorem isHW_cjH (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : DefiniteUnitaryGroup.IsHighestWeightRep a (cjH ξ h2 h1) := by
  obtain ⟨⟨N, Q, e⟩, hI, v, v0, hv⟩ := h
  refine ⟨⟨N, fun i j => ∑ x, ∑ y, MvPolynomial.C (P i x * P' y j) * Q x y, fun g i j => ?_⟩, ⟨hI.1, fun V hV => ?_⟩, P *ᵥ v, ?_, fun b hb => ?_⟩
  · simp only [cjH_apply₂, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C, ← e, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · have sb : ∀ u, P *ᵥ (P' *ᵥ u) = u := fun u => by rw [mulVec_mulVec, h1, one_mulVec]
    have sb' : ∀ u, P' *ᵥ (P *ᵥ u) = u := fun u => by rw [mulVec_mulVec, h2, one_mulVec]
    have st : ∀ g, ∀ u ∈ V.comap P.mulVecLin, ξ g *ᵥ u ∈ V.comap P.mulVecLin := fun g u hu => by
      have := hV g _ hu
      show P.mulVecLin _ ∈ V
      have e' : cjH ξ h2 h1 g *ᵥ P.mulVecLin u = P *ᵥ (ξ g *ᵥ u) := by
        simp only [mulVecLin_apply, cjH_apply₂, mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [e'] at this
      simpa using this
    rcases hI.2 (V.comap P.mulVecLin) st with q | q
    · left
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      have : P' *ᵥ u ∈ V.comap P.mulVecLin := by
        show P.mulVecLin _ ∈ V
        simpa [sb] using hu
      rw [q] at this
      rw [← sb u, (Submodule.mem_bot ℂ).1 this, mulVec_zero]
    · right
      refine (Submodule.eq_top_iff').2 fun u => ?_
      have : P' *ᵥ u ∈ V.comap P.mulVecLin := q ▸ Submodule.mem_top
      simpa [sb] using (show P.mulVecLin _ ∈ V from this)
  · intro e0
    exact v0 (by rw [← one_mulVec v, ← h2, ← mulVec_mulVec, e0, mulVec_zero])
  · rw [cjH_apply₂, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, ← mulVec_mulVec, hv b hb, mulVec_smul]
theorem uni (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ, DefiniteUnitaryGroup.IsHighestWeightRep a ξ' ∧ (∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ' k)ᴴ * ξ' k = 1) ∧
    ∀ g, (ξ' g).trace = (ξ g).trace := by
  obtain ⟨P, P', h1, h2, hu⟩ := ex_P (ξ := ξ) h.1
  refine ⟨cjH ξ h2 h1, isHW_cjH h2 h1 h, hu, fun g => ?_⟩
  rw [cjH_apply₂, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
end UnitaryBaseChange.Wt
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem expG_neg_eq_inv₂ (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : matrixExpGL (-Z) t = (matrixExpGL Z t)⁻¹ := by
  rw [← expG_neg]
  refine Units.ext ?_
  simp only [expG_val]
  congr 1
  simp
theorem conjTranspose_dX_of_skew (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = -Z) :
    (dX ξ Z)ᴴ = -dX ξ Z := by
  ext i j
  have a := (h.has Z j i).star
  have b := h.has (-Z) i j
  have e : ∀ t, star (ξ (matrixExpGL Z t) j i) = ξ (matrixExpGL (-Z) t) i j := fun t => by
    have : (ξ (matrixExpGL Z t))ᴴ = ξ (matrixExpGL (-Z) t) := by
      rw [expG_neg_eq_inv₂]
      have k := hu _ (LocalHarmonicAnalysis.Lr.P.sk_K hZ t)
      refine (Matrix.inv_eq_left_inv k).symm.trans ?_
      exact Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])
    rw [← this]; rfl
  have := a.unique (b.congr_of_eventuallyEq (.of_forall fun t => (e t).symm ▸ rfl) |>.congr_deriv rfl)
  rw [conjTranspose_apply, this, dX_map_neg h]
theorem conjTranspose_dX (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) (X : Matrix (Fin n) (Fin n) ℂ) : (dX ξ X)ᴴ = dX ξ Xᴴ := by
  obtain ⟨L, hL⟩ := h.lin
  have sk : ∀ Z : Matrix (Fin n) (Fin n) ℂ, Zᴴ = -Z → (L Z)ᴴ = L Zᴴ := fun Z hZ => by
    rw [hL, conjTranspose_dX_of_skew h hu hZ, hZ, hL, dX_map_neg h]
  have s1 : (X - Xᴴ)ᴴ = -(X - Xᴴ) := by simp
  have s2 : (I • (X + Xᴴ))ᴴ = -(I • (X + Xᴴ)) := by
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    simp
    abel
  have e1 := sk _ s1
  have e2 := sk _ s2
  rw [map_smul, conjTranspose_smul, s2, map_neg, map_smul] at e2
  have e3 : (L (X + Xᴴ))ᴴ = L (X + Xᴴ) := by
    have : star I • (L (X + Xᴴ))ᴴ = star I • L (X + Xᴴ) := by
      rw [e2]; simp
      abel
    exact smul_right_injective _ (by simp) this
  have ex : L X = (1 / 2 : ℂ) • (L (X - Xᴴ) + L (X + Xᴴ)) := by
    rw [← map_add, ← map_smul]; congr 1; ext i j; simp; ring
  have ex' : L Xᴴ = (1 / 2 : ℂ) • (L (X + Xᴴ) - L (X - Xᴴ)) := by
    rw [← map_sub, ← map_smul]; congr 1; ext i j; simp; ring
  rw [← hL, ← hL, ex, ex', conjTranspose_smul, conjTranspose_add, e1, e3]
  simp [sub_eq_neg_add, add_comm, s1]
end UnitaryBaseChange.Wt
end
end
