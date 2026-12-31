import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
open Polynomial Filter
theorem HilbertianFields.HilbertianProofs.algebraically_closed_in_ultrapower : HilbertianFields.AlgebraicallyClosedInUltrapower := by
  intro I E _ U z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p, hp, h0⟩ := hz
  have h1 : HilbertianFields.ultrapowerMk₂ U (aeval x p) = HilbertianFields.ultrapowerMk₂ U 0 := by
    rw [map_zero]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ E (HilbertianFields.ultrafilterNullIdeal₈ U E)) x p).symm.trans h0
  have h2 : ∀ᶠ i in U, ∃ a ∈ {a : E | p.IsRoot a}, x i = a := by
    refine ((HilbertianFields.ultrapower_eq_iff U _ _).1 h1).mono fun i hi => ⟨x i, ?_, rfl⟩
    have h3 := aeval_algHom_apply (Pi.evalAlgHom E (fun _ : I => E) i) x p
    have h4 : aeval (x i) p = 0 := h3.trans hi
    simpa [coe_aeval_eq_eval] using h4
  obtain ⟨a, -, ha⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_setOf_isRoot hp)).1 h2
  exact ⟨a, (HilbertianFields.ultrapower_eq_iff U (fun _ => a) x).2 (ha.mono fun i h => h.symm)⟩
