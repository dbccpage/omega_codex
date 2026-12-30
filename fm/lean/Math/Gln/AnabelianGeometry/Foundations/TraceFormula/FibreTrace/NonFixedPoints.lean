import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.SubfieldProduct
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.TwistedTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.ResidueFieldProduct

noncomputable section

namespace PadicSections
namespace G
namespace TrFib2B

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB PadicSections.G.TrFibC PadicSections.G.TrFibD PadicSections.G.TrFib2A

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {G : R[X]}

omit [Finite R] in
lemma frob_pt (p Q : ℕ) (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G)
    (hφ : ∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ Q = p * c)
    (x : AdjoinRoot G →ₐ[R] R) :
    x (φ (AdjoinRoot.root G)) - (rt x) ^ Q ∈ IsLocalRing.maximalIdeal R := by
  obtain ⟨c, hc⟩ := hφ
  have h1 := congrArg x hc
  rw [map_sub, map_pow, map_mul, map_natCast] at h1
  rw [hm]; unfold rt; rw [h1]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

lemma fixed_of_pow (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) (p Q : ℕ)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G)
    (hφ : ∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ Q = p * c)
    (x : AdjoinRoot G →ₐ[R] R) (hx : rt x ^ Q - rt x ∈ IsLocalRing.maximalIdeal R) :
    x.comp φ.toAlgHom = x := by
  symm
  apply eq_of_mem hu
  have h3 := (IsLocalRing.maximalIdeal R).add_mem (frob_pt p Q hm φ hφ x) hx
  have h4 : rt (x.comp φ.toAlgHom) = x (φ (AdjoinRoot.root G)) := rfl
  rw [h4]
  simpa using h3

omit [Finite R] in
lemma pow_of_fixed (p Q : ℕ) (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G)
    (hφ : ∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ Q = p * c)
    (x : AdjoinRoot G →ₐ[R] R) (hx : x.comp φ.toAlgHom = x) :
    rt x ^ Q - rt x ∈ IsLocalRing.maximalIdeal R := by
  have h2 := frob_pt p Q hm φ hφ x
  have h4 : x (φ (AdjoinRoot.root G)) = rt x := by
    have h5 := congrArg (fun y : AdjoinRoot G →ₐ[R] R => rt y) hx
    exact h5
  rw [h4] at h2
  have h6 := (IsLocalRing.maximalIdeal R).neg_mem h2
  simpa using h6

lemma tau_other [Module.Free R (AdjoinRoot G)] [Module.Finite R (AdjoinRoot G)]
    (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G)))
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G) (x : AdjoinRoot G →ₐ[R] R)
    (hx : x.comp φ.toAlgHom ≠ x) (b : AdjoinRoot G) : twistedTraceMap φ (b * idem x) = 0 := by
  set e := idem x with he
  have hz : x (φ e) = 0 := pt_idem_other (x.comp φ.toAlgHom) x (unit_diff hu x _ (Ne.symm hx))
  have hφe : φ e * e = 0 := by rw [he, mul_idem x (φ (idem x)), ← he, hz, map_zero, zero_mul]
  have h1 : φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * e) =
      (φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * e)) ∘ₗ
        LinearMap.mulLeft R e := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
    rw [show b * e * (e * z) = b * (e * e) * z by ring, he, idem_sq x hu]
  have h2 : LinearMap.mulLeft R e ∘ₗ
      (φ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (b * e)) = 0 := by
    ext z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply, LinearMap.zero_apply]
    have h8 : e * φ.symm (b * e * z) = φ.symm (φ e * (b * e * z)) := by
      rw [map_mul φ.symm (φ e) (b * e * z), AlgEquiv.symm_apply_apply]
    rw [h8, show φ e * (b * e * z) = (φ e * e) * (b * z) by ring, hφe, zero_mul, map_zero]
  rw [twistedTraceMap_apply, h1, LinearMap.trace_comp_comm', h2, map_zero]

end TrFib2B
end G
end PadicSections
