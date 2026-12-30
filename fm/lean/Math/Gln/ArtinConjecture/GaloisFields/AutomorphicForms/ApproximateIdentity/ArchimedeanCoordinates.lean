import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key06
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem ed {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) (X i j) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let L : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.proj j ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) i)
  have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) = ⇑L ∘ fun u : ℝ => NormedSpace.exp (u • X) := by
    funext t
    simp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap', Complex.coe_smul]
    rfl
  rw [e]
  exact h2
end

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

variable (k r) in
abbrev ArchimedeanMatrixTuple : Type := InfinitePlace k → Fin r → Fin r → ℂ

def eC (w : InfinitePlace k) : w.Completion ≃+* ℂ :=
  NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

def ArchimedeanCoordinates (g : RamanujanSelberg.G k r) : ArchimedeanMatrixTuple k r := fun w i j => eC w ((g.val i j).1 w)

variable (k r) in
def archTupleOne : ArchimedeanMatrixTuple k r := fun _ i j => if i = j then 1 else 0

theorem inf_sum (s : Finset (Fin r)) (f : Fin r → InfiniteAdeleRing k) (w : InfinitePlace k) :
    (∑ l ∈ s, f l) w = ∑ l ∈ s, f l w :=
  map_sum (Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) w) f s

theorem inf_mul (a b : InfiniteAdeleRing k) (w : InfinitePlace k) : (a * b) w = a w * b w := rfl
theorem inf_one (w : InfinitePlace k) : (1 : InfiniteAdeleRing k) w = 1 := rfl
theorem inf_zero (w : InfinitePlace k) : (0 : InfiniteAdeleRing k) w = 0 := rfl

def archTupleMul (P Q : ArchimedeanMatrixTuple k r) : ArchimedeanMatrixTuple k r := fun w i j => ∑ l, P w i l * Q w l j

theorem Ac_mul (g h : RamanujanSelberg.G k r) (w : InfinitePlace k) (i j : Fin r) :
    ArchimedeanCoordinates (g * h) w i j = ∑ l, ArchimedeanCoordinates g w i l * ArchimedeanCoordinates h w l j := by
  simp only [ArchimedeanCoordinates, Units.val_mul, Matrix.mul_apply, ad_fst_sum, ad_fst_mul]
  rw [inf_sum, map_sum]
  simp only [inf_mul, map_mul]

theorem Ac_of_fst (c : RamanujanSelberg.G k r) (hc : ∀ i j, (c.val i j).1 = if i = j then 1 else 0) : ArchimedeanCoordinates c = archTupleOne k r := by
  funext w i j
  simp only [ArchimedeanCoordinates, hc, archTupleOne]
  split_ifs <;> simp [inf_one, inf_zero]

theorem archimedeanCoordinates_complexEmbedding (w0 : InfinitePlace k) (M : GL (Fin r) ℂ) (w : InfinitePlace k) (i j : Fin r) :
    ArchimedeanCoordinates (complexPlaceInclusion₂ w0 M : RamanujanSelberg.G k r) w i j = if w = w0 then M.val i j else if i = j then 1 else 0 := by
  simp only [ArchimedeanCoordinates, complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, Units.map, MonoidHom.mk'_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, ad_fst_add]
  rw [one_fst]
  change eC w ((if i = j then (1 : InfiniteAdeleRing k) else 0) w + Pi.single (M := fun w : InfinitePlace k => w.Completion)
    w0 ((eC w0).symm (M.val i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j)) w) = _
  by_cases hw : w = w0
  · subst hw
    rw [if_pos rfl, Pi.single_eq_same, map_add, RingEquiv.apply_symm_apply, Matrix.one_apply]
    split_ifs <;> simp [inf_one, inf_zero]
  · rw [Pi.single_eq_of_ne hw, if_neg hw]
    split_ifs <;> simp [inf_one, inf_zero]

theorem Ac_cont : Continuous (ArchimedeanCoordinates : RamanujanSelberg.G k r → ArchimedeanMatrixTuple k r) := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (eC w) :=
    (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).continuous
  refine h1.comp ?_
  have h2 : Continuous fun g : RamanujanSelberg.G k r => g.val i j := (Units.continuous_val.matrix_elem i j)
  exact (continuous_apply w).comp (continuous_fst.comp h2)


theorem Pt_zero (a : LieAlgebraBasisIndex k r) : Pt a 0 = 1 := by
  unfold Pt
  have : (Matrix.isUnit_exp (((0 : ℝ) : ℂ) • a.X)).unit = 1 := Units.ext (by simp)
  rw [this, map_one]

theorem Pt_inv (a : LieAlgebraBasisIndex k r) (t : ℝ) : (Pt a t)⁻¹ = Pt a (-t) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← Pt_add, add_neg_cancel, Pt_zero]

theorem Ac_Pt (a : LieAlgebraBasisIndex k r) (t : ℝ) (w : InfinitePlace k) (i j : Fin r) :
    ArchimedeanCoordinates (Pt a t) w i j = if w = a.1 then NormedSpace.exp ((t : ℂ) • a.X) i j else if i = j then 1 else 0 := by
  unfold Pt
  rw [archimedeanCoordinates_complexEmbedding, IsUnit.unit_spec]

def DirectionAtPlace (a : LieAlgebraBasisIndex k r) : ArchimedeanMatrixTuple k r := fun w i j => if w = a.1 then a.X i j else 0

theorem hasDerivAt_archimedeanCoordinates_entry (a : LieAlgebraBasisIndex k r) (w : InfinitePlace k) (l j : Fin r) :
    HasDerivAt (fun t => ArchimedeanCoordinates (Pt a t) w l j) (DirectionAtPlace a w l j) 0 := by
  simp only [Ac_Pt, DirectionAtPlace]
  split_ifs <;> first | exact ed _ _ _ | exact hasDerivAt_const _ _

theorem hasDerivAt_archimedeanCoordinates_mul_right (y : RamanujanSelberg.G k r) (a : LieAlgebraBasisIndex k r) :
    HasDerivAt (fun t => ArchimedeanCoordinates (y * Pt a t)) (archTupleMul (ArchimedeanCoordinates y) (DirectionAtPlace a)) 0 := by
  refine hasDerivAt_pi.2 fun w => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Ac_mul, archTupleMul]
  exact HasDerivAt.fun_sum fun l _ => (hasDerivAt_archimedeanCoordinates_entry a w l j).const_mul _

theorem hasDerivAt_archimedeanCoordinates_inv (y : RamanujanSelberg.G k r) (a : LieAlgebraBasisIndex k r) :
    HasDerivAt (fun t => ArchimedeanCoordinates ((y * Pt a t)⁻¹)) (-archTupleMul (DirectionAtPlace a) (ArchimedeanCoordinates y⁻¹)) 0 := by
  refine hasDerivAt_pi.2 fun w => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [mul_inv_rev, Pt_inv, Ac_mul, archTupleMul, Pi.neg_apply, ← Finset.sum_neg_distrib, ← neg_mul]
  refine HasDerivAt.fun_sum fun l _ => HasDerivAt.mul_const ?_ _
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' (0 : ℝ)
  have h2 : HasDerivAt (fun t => ArchimedeanCoordinates (Pt a t) w i l) (DirectionAtPlace a w i l) (-(0 : ℝ)) := by
    rw [neg_zero]; exact hasDerivAt_archimedeanCoordinates_entry a w i l
  have h3 := h2.scomp (0 : ℝ) h1
  simpa [Function.comp_def] using h3

def IsSmoothInCoordinates (χ f : RamanujanSelberg.G k r → ℂ) : Prop :=
  ∃ Φ : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r → ℂ, ContDiff ℝ ∞ Φ ∧ ∀ g, f g = Φ (ArchimedeanCoordinates g, ArchimedeanCoordinates g⁻¹) * χ g

def IsArchInvariantContinuous (χ : RamanujanSelberg.G k r → ℂ) : Prop := Continuous χ ∧ ∀ g (w : InfinitePlace k) (M : GL (Fin r) ℂ), χ (g * complexPlaceInclusion₂ w M) = χ g

theorem continuous_of_isSmoothInCoordinates {χ f : RamanujanSelberg.G k r → ℂ} (hχ : IsArchInvariantContinuous χ) (hf : IsSmoothInCoordinates χ f) : Continuous f := by
  obtain ⟨Φ, hΦ, e⟩ := hf
  rw [show f = fun g => Φ (ArchimedeanCoordinates g, ArchimedeanCoordinates g⁻¹) * χ g from funext e]
  exact (hΦ.continuous.comp (Ac_cont.prodMk (Ac_cont.comp continuous_inv))).mul hχ.1

def V (a : LieAlgebraBasisIndex k r) (z : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r) : ArchimedeanMatrixTuple k r × ArchimedeanMatrixTuple k r := (archTupleMul z.1 (DirectionAtPlace a), -archTupleMul (DirectionAtPlace a) z.2)

theorem contDiff_coordinateVectorField (a : LieAlgebraBasisIndex k r) : ContDiff ℝ ∞ (V a) := by
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [archTupleMul]
    refine ContDiff.sum fun l _ => ContDiff.mul ?_ contDiff_const
    exact (contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ w).comp contDiff_fst))
  · refine ContDiff.neg (contDiff_pi.2 fun w => contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
    simp only [archTupleMul]
    refine ContDiff.sum fun l _ => ContDiff.mul contDiff_const ?_
    exact (contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ _ l).comp ((contDiff_apply ℝ _ w).comp contDiff_snd))

theorem exists_isSmoothInCoordinates_hasDerivAt {χ f : RamanujanSelberg.G k r → ℂ} (hχ : IsArchInvariantContinuous χ) (hf : IsSmoothInCoordinates χ f) (a : LieAlgebraBasisIndex k r) :
    ∃ f', IsSmoothInCoordinates χ f' ∧ ∀ y, HasDerivAt (fun t => f (y * Pt a t)) (f' y) 0 := by
  obtain ⟨Φ, hΦ, e⟩ := hf
  refine ⟨fun y => fderiv ℝ Φ (ArchimedeanCoordinates y, ArchimedeanCoordinates y⁻¹) (V a (ArchimedeanCoordinates y, ArchimedeanCoordinates y⁻¹)) * χ y,
    ⟨fun z => fderiv ℝ Φ z (V a z), (hΦ.fderiv_right (by simp)).clm_apply (contDiff_coordinateVectorField a), fun g => rfl⟩, fun y => ?_⟩
  have hp : HasDerivAt (fun t => (ArchimedeanCoordinates (y * Pt a t), ArchimedeanCoordinates ((y * Pt a t)⁻¹))) (V a (ArchimedeanCoordinates y, ArchimedeanCoordinates y⁻¹)) 0 :=
    (hasDerivAt_archimedeanCoordinates_mul_right y a).prodMk (hasDerivAt_archimedeanCoordinates_inv y a)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (ArchimedeanCoordinates y, ArchimedeanCoordinates y⁻¹)) (ArchimedeanCoordinates y, ArchimedeanCoordinates y⁻¹) :=
    (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h3 := hΦd.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp [Pt_zero])
  have h4 : (fun t => f (y * Pt a t)) = fun t => (Φ ∘ fun t => (ArchimedeanCoordinates (y * Pt a t), ArchimedeanCoordinates ((y * Pt a t)⁻¹))) t * χ y := by
    funext t
    rw [e]
    unfold Pt
    rw [hχ.2]
    rfl
  rw [h4]
  exact h3.mul_const _

theorem Smo_of_InS_of_isArchInvariantContinuous {χ f : RamanujanSelberg.G k r → ℂ} (hχ : IsArchInvariantContinuous χ) (hf : IsSmoothInCoordinates χ f) : IsSmoothAtInfinity₃ f := by
  rw [smo_iff_aSmo]
  have key : ∀ l, IsSmoothInCoordinates χ (iteratedFlowDeriv Pt l f) := by
    intro l
    induction l with
    | nil => exact hf
    | cons a l ih =>
      obtain ⟨f', hf', hd⟩ := exists_isSmoothInCoordinates_hasDerivAt hχ ih a
      have : iteratedFlowDeriv Pt (a :: l) f = f' := by
        funext y
        exact (hd y).deriv
      rw [this]; exact hf'
  intro l
  refine ⟨continuous_of_isSmoothInCoordinates hχ (key l), fun a y => ?_⟩
  obtain ⟨f', -, hd⟩ := exists_isSmoothInCoordinates_hasDerivAt hχ (key l) a
  exact (hd y).differentiableAt

end ArtinGaloisProofs.SmoothL2Approximation
