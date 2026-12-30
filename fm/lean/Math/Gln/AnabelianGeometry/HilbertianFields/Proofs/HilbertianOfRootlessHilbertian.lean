import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Filter

theorem hilbertianOfRootlessHilbertian_of_genericUltrafilter (gen : HilbertianFields.GenericUltrafilterExists) (rootlessSpecializationsManyVariables_of_addVariable : HilbertianFields.RootlessSpecializationsManyVariables) (auxiliaryFullCondition : HilbertianFields.GenericUltrafilterKeepsIrreducibility) : HilbertianFields.HilbertianOfRootlessHilbertian := by
  intro K _ n r F g g0 hF
  obtain ⟨U, hU⟩ := gen K _ ((rootlessSpecializationsManyVariables_of_addVariable K n).2 r)
  obtain ⟨φ, h1, h2⟩ := ((hU.1 g g0).and ((eventually_all_finset F).2 fun f hf => auxiliaryFullCondition K _ U f hU (hF f hf).1 (hF f hf).2)).exists
  have e : MvPolynomial.eval (fun i => φ (MvPolynomial.X i)) = φ.toRingHom :=
    MvPolynomial.ringHom_ext (fun c => (MvPolynomial.eval_C c).trans (φ.commutes c).symm) fun i => MvPolynomial.eval_X i
  exact ⟨fun i => φ (MvPolynomial.X i), by rw [e]; exact h1, by rw [e]; exact h2⟩

end HilbertianFields.HilbertianProofs
