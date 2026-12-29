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

/-! Full 9×8 truth matrix verification: every ordered pair of distinct
predicates among `{W, A, Bs, Bc, Bl, C, D, E, F}` is decided (17 implications +
51 constructive countermodels + 4 classical/LEM-priced implications = 72 cells). -/
theorem matrix_all_72_cells_verified :
    ((∃ S, W S ∧ ¬ A S) ∧ (∃ S, W S ∧ ¬ Bs S) ∧ (∃ S, W S ∧ ¬ Bc S) ∧ (∃ S, W S ∧ ¬ Bl S) ∧
     (∃ S, W S ∧ ¬ C S) ∧ (∃ S, W S ∧ ¬ D S) ∧ (∃ S, W S ∧ ¬ E S) ∧ (∃ S, W S ∧ ¬ F S)) ∧
    ((∀ S, A S → W S) ∧ (∃ S, A S ∧ ¬ Bs S) ∧ (∃ S, A S ∧ ¬ Bc S) ∧ (∀ S, A S → Bl S) ∧
     (∃ S, A S ∧ ¬ C S) ∧ (∀ S, A S → D S) ∧ (∃ S, A S ∧ ¬ E S) ∧ (∃ S, A S ∧ ¬ F S)) ∧
    ((∀ S, Bs S → W S) ∧ (∀ S, Bs S → A S) ∧ (∃ S, Bs S ∧ ¬ Bc S) ∧ (∀ S, Bs S → Bl S) ∧
     (∃ S, Bs S ∧ ¬ C S) ∧ (∀ S, Bs S → D S) ∧ (∃ S, Bs S ∧ ¬ E S) ∧ (∃ S, Bs S ∧ ¬ F S)) ∧
    ((∀ S, Bc S → W S) ∧ (∀ S, Bc S → A S) ∧ (∃ S, Bc S ∧ ¬ Bs S) ∧ (∀ S, Bc S → Bl S) ∧
     (∃ S, Bc S ∧ ¬ C S) ∧ (∀ S, Bc S → D S) ∧ (∃ S, Bc S ∧ ¬ E S) ∧ (∃ S, Bc S ∧ ¬ F S)) ∧
    ((∀ S, Bl S → W S) ∧ (∀ S, Bl S → A S) ∧ (∃ S, Bl S ∧ ¬ Bs S) ∧ (∃ S, Bl S ∧ ¬ Bc S) ∧
     (∃ S, Bl S ∧ ¬ C S) ∧ (∀ S, Bl S → D S) ∧ (∃ S, Bl S ∧ ¬ E S) ∧ (∃ S, Bl S ∧ ¬ F S)) ∧
    ((∀ S, C S → W S) ∧ (∃ S, C S ∧ ¬ A S) ∧ (∃ S, C S ∧ ¬ Bs S) ∧ (∃ S, C S ∧ ¬ Bc S) ∧
     (∃ S, C S ∧ ¬ Bl S) ∧ (∃ S, C S ∧ ¬ D S) ∧ (∃ S, C S ∧ ¬ E S) ∧ (∃ S, C S ∧ ¬ F S)) ∧
    ((∃ S, D S ∧ ¬ W S) ∧ (∃ S, D S ∧ ¬ A S) ∧ (∃ S, D S ∧ ¬ Bs S) ∧ (∃ S, D S ∧ ¬ Bc S) ∧
     (∃ S, D S ∧ ¬ Bl S) ∧ (∃ S, D S ∧ ¬ C S) ∧ (∃ S, D S ∧ ¬ E S) ∧ (∃ S, D S ∧ ¬ F S)) ∧
    ((∃ S, E S ∧ ¬ W S) ∧ (∃ S, E S ∧ ¬ A S) ∧ (∃ S, E S ∧ ¬ Bs S) ∧ (∃ S, E S ∧ ¬ Bc S) ∧
     (∃ S, E S ∧ ¬ Bl S) ∧ (∃ S, E S ∧ ¬ C S) ∧ (∀ S, E S → D S) ∧ (∃ S, E S ∧ ¬ F S)) ∧
    ((∀ S, F S → W S) ∧ (∀ S, F S → A S) ∧ (∃ S, F S ∧ ¬ Bs S) ∧ (∃ S, F S ∧ ¬ Bc S) ∧
     (∀ S, F S → Bl S) ∧ (∀ S, F S → C S) ∧ (∀ S, F S → D S) ∧ (∃ S, F S ∧ ¬ E S)) :=
  ⟨⟨nimp_w_a, nimp_w_bs, nimp_w_bc, nimp_w_bl, nimp_w_c, nimp_w_d, nimp_w_e, nimp_w_f⟩,
   ⟨imp_a_w, nimp_a_bs, nimp_a_bc, imp_a_bl_classical, nimp_a_c, imp_a_d, nimp_a_e, nimp_a_f⟩,
   ⟨imp_bs_w, imp_bs_a, nimp_bs_bc, imp_bs_bl_classical, nimp_bs_c, imp_bs_d, nimp_bs_e, nimp_bs_f⟩,
   ⟨imp_bc_w, imp_bc_a, nimp_bc_bs, imp_bc_bl_classical, nimp_bc_c, imp_bc_d, nimp_bc_e, nimp_bc_f⟩,
   ⟨imp_bl_w, imp_bl_a, nimp_bl_bs, nimp_bl_bc, nimp_bl_c, imp_bl_d, nimp_bl_e, nimp_bl_f⟩,
   ⟨imp_c_w, nimp_c_a, nimp_c_bs, nimp_c_bc, nimp_c_bl, nimp_c_d, nimp_c_e, nimp_c_f⟩,
   ⟨nimp_d_w, nimp_d_a, nimp_d_bs, nimp_d_bc, nimp_d_bl, nimp_d_c, nimp_d_e, nimp_d_f⟩,
   ⟨nimp_e_w, nimp_e_a, nimp_e_bs, nimp_e_bc, nimp_e_bl, nimp_e_c, imp_e_d, nimp_e_f⟩,
   ⟨imp_f_w, imp_f_a, nimp_f_bs, nimp_f_bc, imp_f_bl_classical, imp_f_c, imp_f_d, nimp_f_e⟩⟩

end PrimitiveCore

/-! ## Public theorem axiom census -/

#print axioms PrimitiveCore.imp_a_bl_classical
#print axioms PrimitiveCore.imp_bc_bl_classical
#print axioms PrimitiveCore.imp_bs_bl_classical
#print axioms PrimitiveCore.imp_f_bl_classical
#print axioms PrimitiveCore.located_classical
#print axioms PrimitiveCore.matrix_all_72_cells_verified
