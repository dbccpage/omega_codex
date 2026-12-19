/-
Paper 000, Tier 2: closure descent is well-defined.

Changing a representative by an exact repair h' = h + d0 alpha does not
change d1 h, provided d1 is additive and d1(d0 alpha)=0.
-/

theorem kappa_well_defined {C0 C1 C2 : Type}
    [Add C1] [Add C2] [Zero C2]
    (d0 : C0 → C1) (d1 : C1 → C2)
    (d1_add : ∀ x y : C1, d1 (x + y) = d1 x + d1 y)
    (d1_d0_zero : ∀ α : C0, d1 (d0 α) = 0)
    (zero_right : ∀ z : C2, z + 0 = z)
    (h h' : C1) (α : C0)
    (hrep : h' = h + d0 α) :
    d1 h' = d1 h := by
  rw [hrep, d1_add, d1_d0_zero, zero_right]

#print axioms kappa_well_defined
