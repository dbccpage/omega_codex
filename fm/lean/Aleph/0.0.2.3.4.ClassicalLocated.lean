import Aleph.«0.0.2.3.1.PrimitiveCore»

/-!
# Classical realizations of the four located cells

AuthorityEffect: None.

Classical pointwise decidability supplies the Boolean classifiers.
The constructive matrix records the excluded-middle lower bounds.
-/

set_option autoImplicit false

namespace PrimitiveCore

/-- Classical decisions give existence in Prop for every relation.
The cost is classical decidability of each `r x y`, not a choice of
witnesses: a uniform choice-free A-to-Bl implication would give excluded
middle (`em_of_uniform_a_bl`). -/
theorem located_classical {X : Type} (r : X → X → Prop) : Located r := by
  classical
  exact located_of_decidable r

theorem imp_a_bl_classical (S : Setting) (h : A S) : Bl S :=
  ⟨h, located_classical S.r⟩

theorem imp_bc_bl_classical (S : Setting) (h : Bc S) : Bl S :=
  ⟨h.1, located_classical S.r⟩

theorem imp_bs_bl_classical (S : Setting) (h : Bs S) : Bl S :=
  ⟨h.1, located_classical S.r⟩

theorem imp_f_bl_classical (S : Setting) (h : F S) : Bl S :=
  ⟨h.1, located_classical S.r⟩

end PrimitiveCore

/-! ## Public theorem axiom census -/

#print axioms PrimitiveCore.imp_a_bl_classical
#print axioms PrimitiveCore.imp_bc_bl_classical
#print axioms PrimitiveCore.imp_bs_bl_classical
#print axioms PrimitiveCore.imp_f_bl_classical
#print axioms PrimitiveCore.located_classical
