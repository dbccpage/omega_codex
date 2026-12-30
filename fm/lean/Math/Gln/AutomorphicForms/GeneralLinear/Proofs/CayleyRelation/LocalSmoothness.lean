import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open NumberField Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyLocalIdentity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ccH (𝕜 : Type) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun := cc
  map_one' := (GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).2.1
  map_mul' x y := ((GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).1 x y).2.1
  map_zero' := by simp [cc]
  map_add' x y := ((GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜).1 x y).1

def sH (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) : EE k →+* ℂ where
  toFun := sS σ
  map_one' := (hS k σ).1
  map_mul' := (hS k σ).2.1
  map_zero' := by have := (hS k σ).2.2.1 0 0; simpa using this
  map_add' := (hS k σ).2.2.1

def LocalMatrixEmbedding₃ (σ : k →+* ℂ) (x : Mx n 𝕜) : Matrix (Fin n) (Fin n) (EE k) :=
  1 + Matrix.of fun a c => uS σ (cc (x a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c))

theorem localMatrixEmbedding_map_placeProjection (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hcc : ∀ t : 𝕜, sS σ (uS σ (cc t)) = cc t) (x : Mx n 𝕜) :
    (LocalMatrixEmbedding₃ σ x).map (sH hS σ) = (Matrix.of x).map (ccH 𝕜) := by
  ext a c
  simp only [LocalMatrixEmbedding₃, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
  have h1 : sH hS σ (uS σ (cc (x a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c)))
      = cc (x a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c) := hcc _
  have h2 : cc (x a c - (1 : Matrix (Fin n) (Fin n) 𝕜) a c)
      = ccH 𝕜 (x a c) - ccH 𝕜 ((1 : Matrix (Fin n) (Fin n) 𝕜) a c) := map_sub (ccH 𝕜) _ _
  rw [h1, h2]
  by_cases h : a = c <;> simp [h, Matrix.one_apply]

theorem of_vec_finProdFinEquiv {R : Type} (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun a c => MatrixZetaIntegrals.vec M (finProdFinEquiv (a, c))) = M := by
  ext a c
  have h : finProdFinEquiv.symm (finProdFinEquiv (a, c)) = (a, c) := Equiv.symm_apply_apply _ _
  have h1 : (finProdFinEquiv (a, c)).divNat = a := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (a, c)).modNat = c := congrArg Prod.snd h
  simp only [Matrix.of_apply, MatrixZetaIntegrals.vec, h1, h2]

theorem unit_of (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hcc : ∀ t : 𝕜, sS σ (uS σ (cc t)) = cc t)
    (Y : Matrix (Fin n) (Fin n) (EE k)) (x : Mx n 𝕜) (h : IsUnit (coordinateDet (aS σ Y x))) : IsUnit (Matrix.of x) := by
  have e : coordinateDet (aS σ Y x) = Y.det * (LocalMatrixEmbedding₃ σ x).det := by
    show (Matrix.of fun a c => MatrixZetaIntegrals.vec (Y * LocalMatrixEmbedding₃ σ x) (finProdFinEquiv (a, c))).det = _
    rw [of_vec_finProdFinEquiv, Matrix.det_mul]
  rw [e] at h
  have h1 : IsUnit (LocalMatrixEmbedding₃ σ x).det := isUnit_of_mul_isUnit_right h
  have h2 := h1.map (sH hS σ)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, localMatrixEmbedding_map_placeProjection hS σ hcc, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at h2
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, map_zero] at h2
  exact not_isUnit_zero h2

def complexToRCLike (z : ℂ) : 𝕜 := (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I

theorem cinv_cc_cancel (t : 𝕜) : complexToRCLike (cc t) = t := by
  simp [complexToRCLike, cc]

theorem continuous_cinv : Continuous (complexToRCLike : ℂ → 𝕜) := by
  unfold complexToRCLike
  exact ((RCLike.continuous_ofReal.comp Complex.continuous_re).add
    ((RCLike.continuous_ofReal.comp Complex.continuous_im).mul continuous_const))

def ret (σ : k →+* ℂ) (Yi : Matrix (Fin n) (Fin n) (EE k)) (v : Fin (n * n) → EE k) : Mx n 𝕜 :=
  fun a c => complexToRCLike (sS σ ((Yi * Matrix.of fun a c => v (finProdFinEquiv (a, c))) a c))

theorem ret_aS (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hcc : ∀ t : 𝕜, sS σ (uS σ (cc t)) = cc t)
    (Y Yi : Matrix (Fin n) (Fin n) (EE k)) (hY : Yi * Y = 1) (x : Mx n 𝕜) : ret σ Yi (aS σ Y x) = x := by
  funext a c
  have e : (Yi * Matrix.of fun a c => aS σ Y x (finProdFinEquiv (a, c))) = LocalMatrixEmbedding₃ σ x := by
    have : (Matrix.of fun a c => aS σ Y x (finProdFinEquiv (a, c))) = Y * LocalMatrixEmbedding₃ σ x := of_vec_finProdFinEquiv (Y * LocalMatrixEmbedding₃ σ x)
    rw [this, ← Matrix.mul_assoc, hY, Matrix.one_mul]
  have e2 : sS σ (LocalMatrixEmbedding₃ σ x a c) = cc (x a c) := congrFun (congrFun (localMatrixEmbedding_map_placeProjection hS σ hcc x) a) c
  show complexToRCLike (sS σ ((Yi * Matrix.of fun a c => aS σ Y x (finProdFinEquiv (a, c))) a c)) = x a c
  rw [e, e2, cinv_cc_cancel]

theorem ret_cont (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (Yi : Matrix (Fin n) (Fin n) (EE k)) :
    Continuous (ret (𝕜 := 𝕜) σ Yi) := by
  refine continuous_pi fun a => continuous_pi fun c => continuous_cinv.comp ((hS k σ).2.2.2.1.comp ?_)
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply _)

def PlaceSectionLinearMap (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) : 𝕜 →ₗ[ℝ] EE k where
  toFun t := uS σ (cc t)
  map_add' x y := by
    have : cc (x + y) = cc x + cc y := map_add (ccH 𝕜) x y
    rw [this]; exact (hS k σ).2.2.2.2.2.2.1 _ _
  map_smul' r t := by
    have : cc (r • t) = (r : ℂ) * cc t := by
      rw [RCLike.real_smul_eq_coe_mul]
      have h := map_mul (ccH 𝕜) (r : 𝕜) t
      have h' : cc ((r : 𝕜)) = (r : ℂ) := by simp [cc]
      exact h.trans (by show cc ((r : 𝕜)) * cc t = _; rw [h'])
    rw [this]; exact (hS k σ).2.2.2.2.2.2.2.1 _ _

theorem contDiff_aS (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) :
    ContDiff ℝ (⊤ : ℕ∞) (aS (𝕜 := 𝕜) σ Y) := by
  refine contDiff_pi.2 fun i => ?_
  have e : (fun x : Mx n 𝕜 => aS σ Y x i) = fun x => ∑ r, Y i.divNat r *
      ((1 : Matrix (Fin n) (Fin n) (EE k)) r i.modNat + LinearMap.toContinuousLinearMap (PlaceSectionLinearMap hS σ)
        (x r i.modNat - (1 : Matrix (Fin n) (Fin n) 𝕜) r i.modNat)) := by
    funext x
    simp only [aS, MatrixZetaIntegrals.vec, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply]
    rfl
  rw [e]
  refine ContDiff.sum fun r _ => contDiff_const.mul (contDiff_const.add
    ((LinearMap.toContinuousLinearMap (PlaceSectionLinearMap (𝕜 := 𝕜) hS σ)).contDiff.comp
      ((contDiff_apply_apply ℝ 𝕜 r i.modNat).sub contDiff_const)))

end GeneralLinearForms.Proofs₂.CayleyLocalIdentity
