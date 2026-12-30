import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.QuadraticFunctionField
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om : Type u} [Field Om]

theorem algebraMap_comp_mapRingHom_injective (σ : Om →+* Om) :
    Function.Injective ((algebraMap Om[X] (RatFunc Om)).comp (mapRingHom σ)) :=
  (IsFractionRing.injective Om[X] (RatFunc Om)).comp (map_injective σ σ.injective)

def RatFuncCoeffwiseRingHom (σ : Om →+* Om) : RatFunc Om →+* RatFunc Om :=
  IsFractionRing.lift (algebraMap_comp_mapRingHom_injective σ)

theorem ratFuncCoeffwiseRingHom_alg (σ : Om →+* Om) (a : Om[X]) :
    RatFuncCoeffwiseRingHom σ (algebraMap Om[X] (RatFunc Om) a) = algebraMap Om[X] (RatFunc Om) (a.map σ) :=
  IsFractionRing.lift_algebraMap _ _

theorem ratFuncCoeffwiseRingHom_comp (σ τ ρ : Om →+* Om) (h : ρ = σ.comp τ) :
    RatFuncCoeffwiseRingHom ρ = (RatFuncCoeffwiseRingHom σ).comp (RatFuncCoeffwiseRingHom τ) := by
  subst h
  refine IsFractionRing.ringHom_ext (A := Om[X]) fun a => ?_
  simp only [RingHom.comp_apply, ratFuncCoeffwiseRingHom_alg, Polynomial.map_map]

theorem ratFuncCoeffwiseRingHom_id (ρ : Om →+* Om) (h : ρ = RingHom.id Om) :
    RatFuncCoeffwiseRingHom ρ = RingHom.id (RatFunc Om) := by
  subst h
  refine IsFractionRing.ringHom_ext (A := Om[X]) fun a => ?_
  simp only [RingHom.id_apply, ratFuncCoeffwiseRingHom_alg, Polynomial.map_id]

theorem ratFuncCoeffwiseRingHom_const (σ : Om →+* Om) (c : Om) :
    RatFuncCoeffwiseRingHom σ (algebraMap Om (RatFunc Om) c) = algebraMap Om (RatFunc Om) (σ c) := by
  rw [IsScalarTower.algebraMap_apply Om Om[X] (RatFunc Om), ratFuncCoeffwiseRingHom_alg,
    IsScalarTower.algebraMap_apply Om Om[X] (RatFunc Om) (σ c)]
  simp

theorem ratFuncCoeffwiseRingHom_X (σ : Om →+* Om) : RatFuncCoeffwiseRingHom σ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncCoeffwiseRingHom_alg, Polynomial.map_X]

variable (f : Om[X])

theorem hyperellipticDefiningPoly_map (σ : Om →+* Om) (hσ : f.map σ = f) :
    (HyperellipticDefiningPoly f).map (RatFuncCoeffwiseRingHom σ) = HyperellipticDefiningPoly f := by
  simp only [HyperellipticDefiningPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    ratFuncCoeffwiseRingHom_alg, hσ]

def HyperellipticLiftHom (σ : Om →+* Om) (hσ : f.map σ = f) :
    AdjoinRoot (HyperellipticDefiningPoly f) →+* AdjoinRoot (HyperellipticDefiningPoly f) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (RatFuncCoeffwiseRingHom σ)) (AdjoinRoot.root _)
    (by rw [← eval₂_map, hyperellipticDefiningPoly_map f σ hσ, AdjoinRoot.eval₂_root])

theorem hyperellipticLiftHom_of (σ : Om →+* Om) (hσ : f.map σ = f) (r : RatFunc Om) :
    HyperellipticLiftHom f σ hσ (AdjoinRoot.of _ r) = AdjoinRoot.of _ (RatFuncCoeffwiseRingHom σ r) :=
  AdjoinRoot.lift_of _

theorem hyperellipticLiftHom_root (σ : Om →+* Om) (hσ : f.map σ = f) :
    HyperellipticLiftHom f σ hσ (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

theorem hyperellipticLiftHom_comp (σ τ ρ : Om →+* Om) (hσ : f.map σ = f) (hτ : f.map τ = f)
    (hρ : f.map ρ = f) (h : ρ = σ.comp τ) :
    HyperellipticLiftHom f ρ hρ = (HyperellipticLiftHom f σ hσ).comp (HyperellipticLiftHom f τ hτ) := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
  · simp only [RingHom.comp_apply, hyperellipticLiftHom_of, ratFuncCoeffwiseRingHom_comp σ τ ρ h]
  · simp only [RingHom.comp_apply, hyperellipticLiftHom_root]

theorem hyperellipticLiftHom_id (ρ : Om →+* Om) (hρ : f.map ρ = f) (h : ρ = RingHom.id Om) :
    HyperellipticLiftHom f ρ hρ = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
  · simp only [RingHom.comp_apply, hyperellipticLiftHom_of, ratFuncCoeffwiseRingHom_id ρ h, RingHom.id_apply]
  · simp only [hyperellipticLiftHom_root, RingHom.id_apply]

theorem polynomial_map_symm_eq_self (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) :
    f.map (σ.symm : Om →+* Om) = f := by
  conv_lhs => rw [← hσ]
  rw [Polynomial.map_map]
  convert Polynomial.map_id
  ext c; simp

def HyperellipticLiftEquiv (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) :
    AdjoinRoot (HyperellipticDefiningPoly f) ≃+* AdjoinRoot (HyperellipticDefiningPoly f) :=
  RingEquiv.ofRingHom (HyperellipticLiftHom f σ hσ) (HyperellipticLiftHom f σ.symm (polynomial_map_symm_eq_self f σ hσ))
    (by rw [← hyperellipticLiftHom_comp f _ _ (RingHom.id Om) _ _ (by simp) (by ext c; simp),
      hyperellipticLiftHom_id f _ _ rfl])
    (by rw [← hyperellipticLiftHom_comp f _ _ (RingHom.id Om) _ _ (by simp) (by ext c; simp),
      hyperellipticLiftHom_id f _ _ rfl])

theorem hyperellipticLiftEquiv_apply (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) (z) :
    HyperellipticLiftEquiv f σ hσ z = HyperellipticLiftHom f σ hσ z := rfl

theorem hyperellipticLiftEquiv_symm_apply (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) (z) :
    (HyperellipticLiftEquiv f σ hσ).symm z = HyperellipticLiftHom f σ.symm (polynomial_map_symm_eq_self f σ hσ) z := rfl

theorem hyperellipticLiftHom_const (σ : Om →+* Om) (hσ : f.map σ = f) (c : Om) :
    HyperellipticLiftHom f σ hσ (algebraMap Om (AdjoinRoot (HyperellipticDefiningPoly f)) c) =
      algebraMap Om (AdjoinRoot (HyperellipticDefiningPoly f)) (σ c) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, RingHom.comp_apply, hyperellipticLiftHom_of,
    ratFuncCoeffwiseRingHom_const]

variable [Fact (Irreducible (HyperellipticDefiningPoly f))]

theorem hyperellipticLiftEquiv_lifts (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) :
    (HyperellipticAdjoinRootCurve f).Lifts σ (HyperellipticLiftEquiv f σ hσ) := by
  refine ⟨fun c => hyperellipticLiftHom_const f σ hσ c, ?_, hyperellipticLiftHom_root f σ hσ⟩
  show HyperellipticLiftHom f σ hσ (algebraMap (RatFunc Om) _ RatFunc.X) = algebraMap (RatFunc Om) _ RatFunc.X
  rw [AdjoinRoot.algebraMap_eq, hyperellipticLiftHom_of, ratFuncCoeffwiseRingHom_X]

def HyperellipticLiftAut (σ : Om ≃+* Om) (hσ : f.map (σ : Om →+* Om) = f) :
    B.ConstantPreservingAut₃ Om (AdjoinRoot (HyperellipticDefiningPoly f)) :=
  ⟨HyperellipticLiftEquiv f σ hσ, fun c => ⟨σ c, hyperellipticLiftHom_const f σ hσ c⟩,
    fun c => ⟨σ.symm c, hyperellipticLiftHom_const f σ.symm (polynomial_map_symm_eq_self f σ hσ) c⟩⟩

end K
end PadicSections

end
