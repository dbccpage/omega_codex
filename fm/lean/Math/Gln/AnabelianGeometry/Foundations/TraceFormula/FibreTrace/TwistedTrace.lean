import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TrFibC

variable {R : Type} [CommRing R] {B : Type} [CommRing B] [Algebra R B]

def twistedTraceMap (φ : B ≃ₐ[R] B) : B →ₗ[R] R :=
  (LinearMap.trace R B).comp
    ((LinearMap.llcomp R B B B φ.symm.toLinearEquiv.toLinearMap).comp (LinearMap.mul R B))

lemma twistedTraceMap_apply (φ : B ≃ₐ[R] B) (b : B) : twistedTraceMap φ b =
    LinearMap.trace R B (φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R b) := rfl

lemma tau_kill [Module.Free R B] [Module.Finite R B] (φ : B ≃ₐ[R] B) (b c : B) :
    twistedTraceMap φ (b * (φ c - c)) = 0 := by
  have h1 : φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * φ c) =
      LinearMap.mulLeft R c ∘ₗ (φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R b) := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply]
    rw [show b * φ c * z = φ c * (b * z) by ring, map_mul, AlgEquiv.symm_apply_apply]
  have h2 : (φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R b) ∘ₗ LinearMap.mulLeft R c =
      φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * c) := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
    rw [mul_assoc]
  rw [mul_sub, map_sub, twistedTraceMap_apply, twistedTraceMap_apply, h1, LinearMap.trace_comp_comm', h2, sub_self]

lemma tau_idem [Module.Free R B] [Module.Finite R B] (φ : B ≃ₐ[R] B) (x : B →ₐ[R] R) (e : B)
    (he : ∀ c, c * e = algebraMap R B (x c) * e) (hx : x e = 1) (hfix : ∀ c, x (φ c) = x c)
    (b : B) : twistedTraceMap φ (b * e) = x b := by
  have hf : ∀ c, c * φ.symm e = algebraMap R B (x c) * φ.symm e := by
    intro c
    have h := congrArg φ.symm (he (φ c))
    rw [map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.commutes, hfix] at h
    exact h
  have hxf : x (φ.symm e) = 1 := by
    rw [← hfix, AlgEquiv.apply_symm_apply, hx]
  have hfe : φ.symm e = e := by
    have h1 := hf e
    rw [hx, map_one, one_mul] at h1
    have h2 := he (φ.symm e)
    rw [hxf, map_one, one_mul] at h2
    rw [← h1, mul_comm, h2]
  have hmap : φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * e) =
      ((x.toLinearMap).comp (LinearMap.mulLeft R b)).smulRight e := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply, LinearMap.smulRight_apply,
      AlgHom.toLinearMap_apply]
    rw [show b * e * z = (b * z) * e by ring, he, map_mul, AlgEquiv.commutes, hfe,
      Algebra.smul_def]
  rw [twistedTraceMap_apply, hmap, LinearMap.trace_smulRight]
  simp [hx]

end TrFibC
end G
end PadicSections
