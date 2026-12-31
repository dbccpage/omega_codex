import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

section Readback
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem flat_Λ_κ : Module.Flat E.Λ E.κ := by
  let _ : Algebra (FractionRing E.Λ) E.κ :=
    (IsFractionRing.lift (K := FractionRing E.Λ) (FaithfulSMul.algebraMap_injective E.Λ E.κ)).toAlgebra
  have _ : IsScalarTower E.Λ (FractionRing E.Λ) E.κ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsFractionRing.lift_algebraMap]
  have _ : Module.Flat E.Λ (FractionRing E.Λ) := IsLocalization.flat _ (nonZeroDivisors E.Λ)
  exact Module.Flat.trans E.Λ (FractionRing E.Λ) E.κ

variable (E) in
def tensorFractionInclusion : E.κ ⊗[E.Λ] MC.𝕆 E.Λ →ₗ[E.κ] E.W :=
  TensorProduct.AlgebraTensorModule.lTensor E.κ E.κ
    (IsScalarTower.toAlgHom E.Λ (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ))).toLinearMap

theorem tensorFractionInclusion_tmul (c : E.κ) (a : MC.𝕆 E.Λ) :
    tensorFractionInclusion E (c ⊗ₜ a) = c ⊗ₜ algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a := rfl

theorem tensorFractionInclusion_injective : Function.Injective (tensorFractionInclusion E) := by
  have _ := flat_Λ_κ (E := E)
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := E.κ)
    (IsScalarTower.toAlgHom E.Λ (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ))).toLinearMap
    (IsFractionRing.injective (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)))
  have e : ⇑(tensorFractionInclusion E) = ⇑((IsScalarTower.toAlgHom E.Λ (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ))).toLinearMap.lTensor E.κ) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c a => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [e]; exact h

variable (E) in
def tensorCoeffForm (k : ℤ) : E.κ ⊗[E.Λ] MC.𝕆 E.Λ →ₗ[E.κ] E.κ :=
  (TensorProduct.AlgebraTensorModule.rid E.Λ E.κ E.κ).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.lTensor E.κ E.κ (IsLinearMap.mk' _ (MC.𝕆.isLinear_coeff (R := E.Λ) k))

theorem tensorCoeffForm_tmul (k : ℤ) (c : E.κ) (a : MC.𝕆 E.Λ) : tensorCoeffForm E k (c ⊗ₜ a) = MC.𝕆.coeff k a • c := rfl

theorem exists_extension_tensorCoeffForm (k : ℤ) : ∃ g : E.W →ₗ[E.κ] E.κ, ∀ x, g (tensorFractionInclusion E x) = tensorCoeffForm E k x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((tensorCoeffForm E k).comp (LinearEquiv.ofInjective (tensorFractionInclusion E) tensorFractionInclusion_injective).symm.toLinearMap)
  refine ⟨g, fun x => ?_⟩
  have e : (LinearEquiv.ofInjective (tensorFractionInclusion E) tensorFractionInclusion_injective) x = ⟨tensorFractionInclusion E x, x, rfl⟩ := Subtype.ext rfl
  have := LinearMap.congr_fun hg ⟨tensorFractionInclusion E x, x, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe] at this
  rw [this, ← e, LinearEquiv.symm_apply_apply]

def baseChangeCoeffForm (g : E.W →ₗ[E.κ] E.κ) : R ⊗[E.κ] E.W →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid E.κ R R).toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.lTensor R R g

theorem baseChangeCoeffForm_tmul (g : E.W →ₗ[E.κ] E.κ) (r : R) (w : E.W) : baseChangeCoeffForm (R := R) g (r ⊗ₜ w) = g w • r := rfl

end Readback

theorem hasCoeff_zero_right {E : Scal O} {R : ArtinLocalAlgebra E.κ} {c : ℤ → R} (h : HasCoeff (0 : R ⊗[E.κ] E.W) c) : c = 0 := by
  funext k
  obtain ⟨g, hg⟩ := exists_extension_tensorCoeffForm (E := E) k
  let L : (R ⊗[E.κ] E.W) × (ℤ → R) →ₗ[R] R :=
    baseChangeCoeffForm g ∘ₗ LinearMap.fst R _ _ - (LinearMap.proj (R := R) (φ := fun _ : ℤ => R) k) ∘ₗ LinearMap.snd R _ _
  have hL : ∀ x, HasCoeff x.1 x.2 → L x = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => L x = 0) ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hx
    rintro _ ⟨a, rfl⟩
    have e1 : ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) a : E.W) = tensorFractionInclusion E ((1 : E.κ) ⊗ₜ a) := rfl
    simp only [L, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.proj_apply]
    rw [baseChangeCoeffForm_tmul, e1, hg, tensorCoeffForm_tmul, sub_eq_zero, Algebra.smul_def, mul_one, ← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply]
  have := hL (0, c) h
  simpa [L, baseChangeCoeffForm] using this


end ArtinAllFieldsProofs.KuranishiAtP
