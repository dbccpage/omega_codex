import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.BaseChange
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.UnitsNearOne
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.Integers

open scoped TensorProduct

noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Z PadicHodge.G
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB bdRPlusPadicIntAlgebra

variable (p) in
def dA : BdRPlus p →ₐ[ℤ_[p]] BdR p := { W.dD p with commutes' := fun _ => rfl }
variable (p) in
def iA : B0 p →ₐ[ℤ_[p]] BdRPlus p := (lin (p := p)).ιA

variable (E : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] E]

def toE {X : Type} [CommRing X] [Algebra ℤ_[p] X] (f : X →ₐ[ℤ_[p]] BdR p) :
    X ⊗[ℤ_[p]] UnitBallSubalgebra E →ₐ[ℤ_[p]] E ⊗[ℤ_[p]] BdR p :=
  (Algebra.TensorProduct.map (UnitBallSubalgebra E).val f).comp (Algebra.TensorProduct.comm ℤ_[p] X (UnitBallSubalgebra E)).toAlgHom

theorem latticeEmbedding_tmul {X : Type} [CommRing X] [Algebra ℤ_[p] X] (f : X →ₐ[ℤ_[p]] BdR p) (x : X) (o : UnitBallSubalgebra E) :
    toE E f (x ⊗ₜ o) = (o : E) ⊗ₜ f x := rfl

theorem latticeEmbedding_algebraMap {X : Type} [CommRing X] [Algebra ℤ_[p] X] (f : X →ₐ[ℤ_[p]] BdR p) (x : X) :
    toE E f (algebraMap X (X ⊗[ℤ_[p]] UnitBallSubalgebra E) x) = (1 : E) ⊗ₜ f x := rfl

theorem latticeEmbedding_eq_sum_basis {X : Type} [CommRing X] [Algebra ℤ_[p] X] (f : X →ₐ[ℤ_[p]] BdR p) {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℤ_[p] (UnitBallSubalgebra E)) (x : X ⊗[ℤ_[p]] UnitBallSubalgebra E) :
    toE E f x = ∑ i, (b i : E) ⊗ₜ f (tensorBasisCoord b X x i) := by
  conv_lhs => rw [← sum_coord_tmul_basis b x]
  simp [latticeEmbedding_tmul]

theorem latticeEmbedding_baseChangeAlgHom (x : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E) :
    toE E (dA p) (baseChangeAlgHom₂ (iA p) x) = toE E ((dA p).comp (iA p)) x := by
  induction x with
  | zero => simp
  | tmul a o => rfl
  | add a c ha hc => simp [ha, hc]

theorem bdR_flat_padicInt : Module.Flat ℤ_[p] (BdR p) := by
  have : Module.IsTorsionFree ℤ_[p] (BdR p) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a x h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    refine h.imp_left fun h1 => ?_
    by_contra ha
    have e : algebraMap ℤ_[p] (BdR p) a = W.dD p (ιp (W.zB p ℤ_[p] a)) := congrArg (W.dD p) (ιp_i _).symm
    exact (((isUnit_bmaxPlus_padicInt_of_ne_zero ha).map (ιp (p := p))).map (W.dD p)).ne_zero (e.symm.trans h1)
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem latticeEmbedding_injective : Function.Injective (toE E (dA p)) := by
  have := bdR_flat_padicInt (p := p)
  have := integers_module_finite E
  have := integers_module_free E
  show Function.Injective (⇑(Algebra.TensorProduct.map (UnitBallSubalgebra E).val (dA p)) ∘
    ⇑(Algebra.TensorProduct.comm ℤ_[p] (BdRPlus p) (UnitBallSubalgebra E)))
  refine Function.Injective.comp ?_ (Algebra.TensorProduct.comm ℤ_[p] (BdRPlus p) (UnitBallSubalgebra E)).injective
  have e : (⇑(Algebra.TensorProduct.map (UnitBallSubalgebra E).val (dA p)) : UnitBallSubalgebra E ⊗[ℤ_[p]] BdRPlus p → E ⊗[ℤ_[p]] BdR p) =
      ((UnitBallSubalgebra E).val.toLinearMap.rTensor (BdR p)) ∘ ((dA p).toLinearMap.lTensor (UnitBallSubalgebra E)) := by
    funext z
    induction z with
    | zero => simp
    | tmul a c => rfl
    | add a c ha hc => simp only [Function.comp_apply, map_add] at ha hc ⊢; rw [ha, hc]
  rw [e]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ W.dD_injective)

theorem q_move (q : ℚ_[p]) : (algebraMap ℚ_[p] E q) ⊗ₜ[ℤ_[p]] (1 : BdR p) = (1 : E) ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.qq q := by
  let f : ℚ_[p] →+* E ⊗[ℤ_[p]] BdR p :=
    (Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap ℚ_[p] E)
  let g : ℚ_[p] →+* E ⊗[ℤ_[p]] BdR p :=
    (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := E)).toRingHom.comp (ArtinSoluble.P.DeRhamPeriods₂.qq (p := p)).toRingHom
  have : f = g := IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun a => by
    show (algebraMap ℚ_[p] E (algebraMap ℤ_[p] ℚ_[p] a)) ⊗ₜ (1 : BdR p) =
      (1 : E) ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.qq (algebraMap ℤ_[p] ℚ_[p] a)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  exact RingHom.congr_fun this q

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
