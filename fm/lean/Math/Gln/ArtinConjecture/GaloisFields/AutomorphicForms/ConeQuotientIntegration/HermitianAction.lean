import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
set_option autoImplicit false
open Matrix Complex ArtinGalois.Z
open scoped ComplexOrder Kronecker
noncomputable section
namespace ArtinGaloisProofs.z6quo
variable {N : ℕ}

theorem hermitianMatrix_add₆ (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp [hm]; ring

theorem hermitianMatrix_smul₅ (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b; simp [hm]; ring

theorem isHermitian_hm₂ (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  ext a b; simp [hm, Complex.ext_iff, conjTranspose_apply] <;> constructor <;> ring

theorem realCoords_hermitianMatrix (x : Fin N → Fin N → ℝ) : un (hm x) = x := by
  funext a b; simp [hm, un]; ring

theorem hermitianMatrix_realCoords₂ {M : Matrix (Fin N) (Fin N) ℂ} (h : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have e := h.apply a b
  rw [← e]
  simp [hm, un, Complex.ext_iff]
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp at e1 e2
  constructor <;> linarith

def hermitianCongruence (G : Matrix (Fin N) (Fin N) ℂ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun x := un (G * hm x * Gᴴ)
  map_add' x y := by
    funext a b; simp [hermitianMatrix_add₆, Matrix.mul_add, Matrix.add_mul, un]; ring
  map_smul' r x := by
    funext a b; simp [hermitianMatrix_smul₅, un]; ring

theorem hm_conjL_eq_mul_conjTranspose (G : Matrix (Fin N) (Fin N) ℂ) (x) : hm (hermitianCongruence G x) = G * hm x * Gᴴ :=
  hermitianMatrix_realCoords₂ (Matrix.isHermitian_mul_mul_conjTranspose G (isHermitian_hm₂ x))

theorem hermitianCongruence_mul (G G' : Matrix (Fin N) (Fin N) ℂ) (x) : hermitianCongruence (G * G') x = hermitianCongruence G (hermitianCongruence G' x) := by
  show un _ = un (G * hm (hermitianCongruence G' x) * Gᴴ)
  rw [hm_conjL_eq_mul_conjTranspose, conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem hermitianCongruence_one (x : Fin N → Fin N → ℝ) : hermitianCongruence 1 x = x := by
  show un _ = x
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, realCoords_hermitianMatrix]

def bv (j : Fin N × Fin N) : Fin N → Fin N → ℝ := fun a b => if (a, b) = j then 1 else 0

def hmH : (Fin N → Fin N → ℝ) →+ Matrix (Fin N) (Fin N) ℂ := AddMonoidHom.mk' hm hermitianMatrix_add₆

theorem eq_sum_smul_bv (x : Fin N → Fin N → ℝ) : x = ∑ i : Fin N × Fin N, x i.1 i.2 • bv i := by
  funext a b
  simp [bv, Finset.sum_apply, Fintype.sum_prod_type, ite_and]

theorem hm_apply_eq_sum_bv (x : Fin N → Fin N → ℝ) (a b : Fin N) :
    hm x a b = ∑ i : Fin N × Fin N, hm (bv i) a b * (x i.1 i.2 : ℂ) := by
  have h : hm x = hmH x := rfl
  rw [h]; conv_lhs => rw [eq_sum_smul_bv x]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show hm _ a b = _
  rw [hermitianMatrix_smul₅, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem det_hermitianCongruence (G : Matrix (Fin N) (Fin N) ℂ) : LinearMap.det (hermitianCongruence G) = ‖G.det‖ ^ (2 * N) := by
  let e : (Fin N → Fin N → ℝ) ≃ₗ[ℝ] (Fin N × Fin N → ℝ) := (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).symm
  let L := e.toLinearMap ∘ₗ hermitianCongruence G ∘ₗ e.symm.toLinearMap
  have hdet : LinearMap.det L = LinearMap.det (hermitianCongruence G) := LinearMap.det_conj _ _
  rw [← hdet, ← LinearMap.det_toMatrix']
  let R := LinearMap.toMatrix' L
  have hR : ∀ i j, R i j = hermitianCongruence G (bv j) i.1 i.2 := fun i j => by
    simp only [R, L, LinearMap.toMatrix'_apply]
    have : e.symm (Pi.single j 1) = bv j := by
      funext a b; simp [e, bv, LinearEquiv.curry, Pi.single_apply, Function.curry]
    show hermitianCongruence G (e.symm _) i.1 i.2 = _
    rw [this]
  let P : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of fun i j => hm (bv j) i.1 i.2
  let Q : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of fun i j =>
    (if j = i then (1 - I) / 2 else 0) + if j = (i.2, i.1) then (1 + I) / 2 else 0
  have hQP : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, P, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e := congrFun (congrFun (realCoords_hermitianMatrix (bv j)) i.1) i.2
    have h := (isHermitian_hm₂ (bv j)).apply i.2 i.1
    rw [← h]
    have : ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) i j) = ((bv j i.1 i.2 : ℝ) : ℂ) := by
      simp [bv, Matrix.one_apply, apply_ite Complex.ofReal]
    rw [this, ← e]
    simp [un, Complex.ext_iff]
    constructor <;> ring
  have hP : P * R.map (fun t : ℝ => (t : ℂ)) = (G ⊗ₖ G.map (starRingEnd ℂ)) * P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.map_apply, hR]
    rw [← hm_apply_eq_sum_bv, hm_conjL_eq_mul_conjTranspose, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, kroneckerMap_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    show _ * star _ = _ * (starRingEnd ℂ) _ * _
    rw [starRingEnd_apply]; ring
  have hd := congrArg Matrix.det hP
  have hP0 : P.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hQP
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at hd
  have hd' := mul_right_cancel₀ hP0 hd
  rw [show R.map (fun t : ℝ => (t : ℂ)) = Complex.ofRealHom.mapMatrix R from rfl, ← RingHom.map_det,
    Matrix.det_kronecker, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← mul_pow, Fintype.card_fin,
    Complex.mul_conj'] at hd'
  apply Complex.ofReal_injective
  refine hd'.trans ?_
  push_cast
  rw [← pow_mul]

theorem posDef_hermitianCongruence {G : Matrix (Fin N) (Fin N) ℂ} (hG : IsUnit G) {x : Fin N → Fin N → ℝ} (h : (hm x).PosDef) :
    (hm (hermitianCongruence G x)).PosDef := by
  rw [hm_conjL_eq_mul_conjTranspose]
  exact h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.2 hG)

theorem continuous_hermitianMatrix₂ : Continuous (hm (N := N)) := by
  refine continuous_matrix fun a b => ?_
  show Continuous fun x : Fin N → Fin N → ℝ => (((x a b + x b a) / 2 : ℝ) : ℂ) + I * ((x a b - x b a) / 2 : ℝ)
  fun_prop

theorem measurable_posDef : MeasurableSet {x : Fin N → Fin N → ℝ | (hm x).PosDef} := by
  have e : {x : Fin N → Fin N → ℝ | (hm x).PosDef} =
      (⋂ v : Fin N → ℂ, {x | 0 ≤ (star v ⬝ᵥ hm x *ᵥ v).re ∧ (star v ⬝ᵥ hm x *ᵥ v).im = 0}) ∩
        {x | (hm x).det ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨fun v => ?_, h.det_pos.ne'⟩
      have := h.posSemidef.dotProduct_mulVec_nonneg v
      exact ⟨(Complex.nonneg_iff.1 this).1, (Complex.nonneg_iff.1 this).2.symm⟩
    · rintro ⟨h, hd⟩
      have hs : (hm x).PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hm₂ x) fun v =>
        Complex.nonneg_iff.2 ⟨(h v).1, (h v).2.symm⟩
      exact hs.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  rw [e]
  refine (IsClosed.measurableSet (isClosed_iInter fun v => ?_)).inter
    (isOpen_ne_fun (continuous_hermitianMatrix₂.matrix_det) continuous_const).measurableSet
  have c : Continuous fun x : Fin N → Fin N → ℝ => star v ⬝ᵥ hm x *ᵥ v :=
    continuous_const.dotProduct (continuous_hermitianMatrix₂.matrix_mulVec continuous_const)
  exact (isClosed_le continuous_const (continuous_re.comp c)).inter (isClosed_eq (continuous_im.comp c) continuous_const)

end ArtinGaloisProofs.z6quo
