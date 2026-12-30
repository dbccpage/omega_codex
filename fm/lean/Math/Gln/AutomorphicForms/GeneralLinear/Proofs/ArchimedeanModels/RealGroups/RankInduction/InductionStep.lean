import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedKernels

namespace GeneralLinearForms.Proofs₂.RankInductionStep₃
open GeneralLinearForms.ArchimedeanModels

theorem main : LowerBlockRestrictionSmooth → DominatedFunctionalCoefficients → St_low → ConvolvedKernelMellinTransforms → LowerBlockFunctionalEquation → St_next := by
  intro rsL pkI low nxK nxF 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR x ℓ' hμ hS hP hFE hK
  have hI := pkI 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR ℓ' hS hP.ct hK
  obtain ⟨p₁, p₁', e1, e2, hlow⟩ := low 𝕜 l X R 𝒱 𝔑 z p p' x ℓ' hS.toSmoothVectorSpace hP hI
  have hL := (nxK 𝕜 μ kL x hμ hS.kl hS.zl).1
  have hR := (nxK 𝕜 μ kR x hμ hS.kr hS.zr).2
  refine ⟨p₁, p₁', e1, e2,
    { toSmoothVectorSpace := (rsL 𝕜 l X R 𝒱 𝔑 hS.toSmoothVectorSpace).1, ct := hP.ct, ne := hP.ne, ty := hP.ty, ia := fun v hv => (hlow v hv).1, ib := fun v hv => (hlow v hv).2,
      kl := hL.1, kr := hR.1, fe := nxF 𝕜 μ l X R 𝒱 𝔑 z kL kR x ℓ' hμ hS.toSmoothVectorSpace hP hS.kl hS.kr hFE, zl := hL.2, zr := hR.2 }⟩

end GeneralLinearForms.Proofs₂.RankInductionStep₃
