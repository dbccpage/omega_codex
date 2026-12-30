import Mathlib

noncomputable section

namespace PadicSections.G.AutomorphismExtensionTrdeg

open MvPolynomial Cardinal

theorem ext2 {Ω F F' ι : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (v v' : ι → Ω) (hv : IsTranscendenceBasis F v) (hv' : IsTranscendenceBasis F' v')
    (e : F ≃+* F') :
    ∃ σ : Ω ≃+* Ω, ∀ a : F, σ (algebraMap F Ω a) = algebraMap F' Ω (e a) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v' hv'
  let f : Algebra.adjoin F (Set.range v) ≃+* Algebra.adjoin F' (Set.range v') :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv ι e).trans hv'.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω f, fun a => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω f (hv.1.aevalEquiv (C a))
  rw [AlgebraicIndependent.algebraMap_aevalEquiv, aeval_C] at h1
  rw [h1]
  simp [f]

theorem trdeg_top {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra F Ω]
    [Algebra K Ω] [IsScalarTower K F Ω] (hF : Algebra.trdeg K F < aleph0)
    (hΩ : aleph0 ≤ Algebra.trdeg K Ω) : Algebra.trdeg F Ω = Algebra.trdeg K Ω := by
  have : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K F).injective
  have : FaithfulSMul F Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap F Ω).injective
  have h := (trdeg_add_eq K F (A := Ω))
  have hb : aleph0 ≤ Algebra.trdeg F Ω := by
    by_contra hb
    rw [not_le] at hb
    exact absurd (h ▸ Cardinal.add_lt_aleph0 hF hb) (not_lt.2 hΩ)
  rw [← h, Cardinal.add_eq_right hb (hF.le.trans hb)]

end PadicSections.G.AutomorphismExtensionTrdeg
