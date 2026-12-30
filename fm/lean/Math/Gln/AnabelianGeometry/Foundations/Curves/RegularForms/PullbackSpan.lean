import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.DerivativeOrder
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.CyclicRamification
import Gln.AnabelianGeometry.Foundations.Curves.PRank.RegularForms
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V PadicSections.H

theorem differential_unif_ne_zero_and_spans {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {V : HPlace k F} {t : F} (ht : IsUnif V t) :
    dd (k := k) t ≠ 0 ∧ ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t := by
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V t ht
  have hΩ : Module.finrank F (KaehlerDifferential k F) = 1 := (CBaseT_base k F hF).2.2.2.2.2.2
  have hne : dd (k := k) t ≠ 0 := by
    intro h0
    have hall : ∀ a : F, KaehlerDifferential.D k F a = 0 := fun a => by
      obtain ⟨u, hu, -⟩ := laurentExpansion_auxiliary_holds k F hF V t φ hφ a
      have : dd (k := k) a = 0 := by rw [hu, h0, smul_zero]
      exact this
    have hsub : Subsingleton (KaehlerDifferential k F) := by
      refine ⟨fun x y => ?_⟩
      have hx : ∀ z : KaehlerDifferential k F, z = 0 := by
        intro z
        have hz : z ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        have hle : Submodule.span F (Set.range (KaehlerDifferential.D k F)) ≤ ⊥ := by
          rw [Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          rw [hall a]; exact Submodule.zero_mem _
        simpa using hle hz
      rw [hx x, hx y]
    rw [Module.finrank_zero_of_subsingleton] at hΩ
    exact zero_ne_one hΩ
  refine ⟨hne, fun ω => ?_⟩
  obtain ⟨h, hh⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hΩ ω
  exact ⟨h, hh.symm⟩

end G
end PadicSections
