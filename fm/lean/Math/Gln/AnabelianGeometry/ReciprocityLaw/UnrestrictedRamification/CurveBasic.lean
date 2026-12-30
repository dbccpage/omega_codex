import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Extension

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong

theorem conj_mem_cuspidal_of_isCurve (K : Type) [Field K] [NumberField K] (X : Extension K)
    (h : X.IsCurve) : ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal :=
  let ⟨_, ⟨I⟩⟩ := (Complements.isCurve_iff X).1 h
  Complements.conj_mem_cuspidal I

theorem nonempty_model_of_isCurve (K : Type) [Field K] [NumberField K] (X : Extension K)
    (h : X.IsCurve) : Nonempty (X.Model K) :=
  (curveOverIffModel K K X).1 ((curveIffCurveOver K X).1 h)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
