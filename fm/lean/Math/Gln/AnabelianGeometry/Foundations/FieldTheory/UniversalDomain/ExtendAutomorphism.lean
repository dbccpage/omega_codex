import Mathlib

noncomputable section

namespace PadicSections.G.AutomorphismExtension

open MvPolynomial

theorem ext_aut {Ω F F' ι : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (v : ι → Ω) (hv : IsTranscendenceBasis F v) (hv' : IsTranscendenceBasis F' v)
    (φ : MvPolynomial ι F ≃+* MvPolynomial ι F') :
    ∃ σ : Ω ≃+* Ω, ∀ q : MvPolynomial ι F, σ (aeval v q) = aeval v (φ q) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv'
  let e : Algebra.adjoin F (Set.range v) ≃+* Algebra.adjoin F' (Set.range v) :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans hv'.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun q => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (hv.1.aevalEquiv q)
  rw [AlgebraicIndependent.algebraMap_aevalEquiv] at h1
  rw [h1]
  simp [e]

end PadicSections.G.AutomorphismExtension
