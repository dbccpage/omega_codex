import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Lifts
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GaloisConjHomeo {K M : Type} [Field K] [Field M] [Algebra K M] [Algebra.IsIntegral K M]
    (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M) where
  toMulEquiv := GaloisConjMulEquiv τ h
  continuous_toFun := galoisConjMulEquiv_cont τ h
  continuous_invFun := galoisConjMulEquiv_cont τ.symm h.symm

theorem galoisConjHomeo_apply {K M : Type} [Field K] [Field M] [Algebra K M]
    [Algebra.IsIntegral K M] (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M) (x : M) :
    GaloisConjHomeo τ h g x = τ (g (τ.symm x)) := rfl

end G
end PadicSections
