import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CoefficientSystem.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CoefficientFactorBound
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open scoped TensorProduct Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [hp : Fact p.Prime]

def complexConjRingHom (k : Type) [Field k] [NumberField k] [IsCMField k] : k →+* k := (IsCMField.complexConj k).toRingEquiv.toRingHom

theorem finiteAdeleEmbeddingHom_algebraMap (τ : k →+* Ql p) (e : k) : finiteAdeleEmbeddingHom τ (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) e) = τ e := completionExtension_algebraMap₂ τ e

theorem norm_finiteAdeleEmbeddingHom_le_pow (τ : k →+* Ql p) (N : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ k)
    (h : Valued.v ((y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹) (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) ≤ 1) :
    ‖finiteAdeleEmbeddingHom τ y‖ ≤ ‖(p : Ql p)‖ ^ N := by
  have hle : ‖finiteAdeleEmbeddingHom τ (y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹)‖ ≤ 1 := (valued_le_one_iff_norm_completionExtension_le_one τ _).1 h
  rw [map_mul, finiteAdeleEmbeddingHom_algebraMap, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow,
    mul_inv_le_iff₀ (pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) N), one_mul] at hle
  exact hle

theorem finiteAdeleEmbeddingHom_conj_star (τ : k →+* Ql p) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) : finiteAdeleEmbeddingHom (τ.comp (complexConjRingHom k)) (star a) = finiteAdeleEmbeddingHom τ a := by
  set w := DefiniteUnitaryGroup.placeOfEmbedding₄ τ with hw
  by_contra hne
  have hd : 0 < ‖finiteAdeleEmbeddingHom (τ.comp (complexConjRingHom k)) (star a) - finiteAdeleEmbeddingHom τ a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))
  let c : Fv k w := algebraMap k (Fv k w) ((p : k) ^ N)⁻¹
  have ho : IsOpen {x : Fv k w | Valued.v ((AutomorphicRepresentationsGL.ev w a - x) * c) ≤ 1} :=
    (DefiniteUnitaryGroup.int_open w).preimage ((continuous_const.sub continuous_id).mul continuous_const : Continuous fun x : Fv k w => (AutomorphicRepresentationsGL.ev w a - x) * c)
  have hne' : {x : Fv k w | Valued.v ((AutomorphicRepresentationsGL.ev w a - x) * c) ≤ 1}.Nonempty := by
    refine ⟨AutomorphicRepresentationsGL.ev w a, ?_⟩
    rw [Set.mem_setOf_eq, sub_self, zero_mul, map_zero]
    exact zero_le
  obtain ⟨e, he⟩ := (HeightOneSpectrum.denseRange_algebraMap k w).exists_mem_open ho hne'
  rw [Set.mem_setOf_eq] at he
  set y := a - algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) e with hy
  have h1 : Valued.v ((y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹) w) ≤ 1 := by
    show Valued.v (AutomorphicRepresentationsGL.ev w (y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹)) ≤ 1
    rw [hy, map_mul, map_sub]
    exact he
  have h2 : Valued.v ((star y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹) (DefiniteUnitaryGroup.placeOfEmbedding₄ (τ.comp (complexConjRingHom k)))) ≤ 1 := by
    have e1 : star y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹ =
        star (y * algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) ((p : k) ^ N)⁻¹) := by
      rw [star_mul', ← UnitaryBaseChange.MatrixAlgebraFrames.alg_star]
      congr 2
      simp
    rw [e1, show complexConjRingHom k = (IsCMField.complexConj k).toRingEquiv.toRingHom from rfl, ArtinGaloisProofs.CoefficientPlaceEmbedding.placeOf_comp_complexConj τ]
    exact le_of_eq_of_le ((UnitaryLift.cA k).val _ w) h1
  have n1 := norm_finiteAdeleEmbeddingHom_le_pow τ N y h1
  have n2 := norm_finiteAdeleEmbeddingHom_le_pow (τ.comp (complexConjRingHom k)) N (star y) h2
  have e2 : finiteAdeleEmbeddingHom (τ.comp (complexConjRingHom k)) (star a) - finiteAdeleEmbeddingHom τ a =
      finiteAdeleEmbeddingHom (τ.comp (complexConjRingHom k)) (star y) - finiteAdeleEmbeddingHom τ y := by
    rw [hy, star_sub, ← UnitaryBaseChange.MatrixAlgebraFrames.alg_star, map_sub, map_sub, finiteAdeleEmbeddingHom_algebraMap, finiteAdeleEmbeddingHom_algebraMap,
      show (τ.comp (complexConjRingHom k)) (star e) = τ e from by
        show τ (IsCMField.complexConj k (star e)) = τ e
        congr 1
        exact IsCMField.complexConj_apply_apply k e]
    ring
  refine absurd hN (not_lt.2 ?_)
  rw [e2]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_neg]
  exact max_le n2 n1

theorem adelicMatrixCoordinates_star (x : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k)) : adelicMatrixCoordinates k n (star x) = (adelicMatrixCoordinates k n x)ᴴ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [TensorProduct.star_tmul, adelicMatrixCoordinates_tmul, adelicMatrixCoordinates_tmul]
    refine Matrix.ext fun r s => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_mul', ← UnitaryBaseChange.MatrixAlgebraFrames.alg_star]
    rfl
  | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add]

theorem Gm_conj (τ : k →+* Ql p) (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) : MatrixAtEmbedding (τ.comp (complexConjRingHom k)) g = ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom₂ (MatrixAtEmbedding τ g) := by
  apply inv_injective
  apply Units.ext
  rw [ArtinGaloisProofs.CoefficientPlaceEmbedding.invTransposeHom_inv_val, ← map_inv]
  show (adelicMatrixCoordinates k n ((g⁻¹ : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)).1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k))).map (finiteAdeleEmbeddingHom (τ.comp (complexConjRingHom k))) =
    ((adelicMatrixCoordinates k n (g.1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k))).map (finiteAdeleEmbeddingHom τ))ᵀ
  have e : ((g⁻¹ : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)).1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k)) = star (g.1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k)) := by
    have h : ((g⁻¹ : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)).1) = star g.1 := by
      rw [InvMemClass.coe_inv]
      exact inv_eq_of_mul_eq_one_left g.2
    rw [h]
    rfl
  rw [e, adelicMatrixCoordinates_star]
  refine Matrix.ext fun r s => ?_
  exact finiteAdeleEmbeddingHom_conj_star τ _

end ArtinAllFieldsProofs.CoefficientFactorBound
