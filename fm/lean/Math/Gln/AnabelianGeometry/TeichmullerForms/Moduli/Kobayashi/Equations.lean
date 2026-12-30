import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Admissible

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Series Polynomial

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {A : Type} [CommRing A]

omit [Group G] [Fintype G] in
theorem coeff_prod_mem_degreeLE {J : Type} {w : J → Series G n A} {N : ℕ} (h : ∀ j, w j ∈ degreeLE G n A N)
    (s : Finset J) (k : ℕ) : (∏ j ∈ s, (X - C (w j))).coeff k ∈ degreeLE G n A (N * (s.card - k)) := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    rcases k with _ | k
    · simpa using poly_mem_degreeLE (G := G) (n := n) (1 : A[X])
    · simp [coeff_one]
  | cons j s _ ih =>
    rw [Finset.prod_cons, sub_mul, coeff_sub, coeff_C_mul, Finset.card_cons]
    refine sub_mem ?_ (degreeLE_mono (by push_cast; linarith) (mul_mem_degreeLE (h j) (ih k)))
    cases k <;> simp [ih]

theorem exists_equation (W : Cover G n A) (hn : 0 < n) {w : Series G n A} (hw : w ∈ W.ring) {N : ℕ}
    (hN : w ∈ degreeLE G n A N) : ∃ p : A[X][X], p.Monic ∧
      (∀ i, (p.coeff i).natDegree ≤ N * (p.natDegree - i)) ∧ p.eval₂ (poly (G := G) (n := n)).toRingHom w = 0 := by
  obtain ⟨p, hp, e⟩ := W.exists_charpoly hw
  refine ⟨p, hp, fun k => natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_, ext_sheet fun i => ?_⟩
  · nontriviality A
    have hd := congrArg natDegree e
    rw [hp.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at hd
    have := coeff_prod_mem_degreeLE (G := G) (n := n) (w := fun i => Series.mk fun _ => sheet i w) (N := N)
      (fun i _ => hN i) .univ k (1, ⟨0, hn⟩) (-j) (neg_lt_neg (lt_of_le_of_lt (by
        rw [← hd, Nat.cast_mul]; gcongr; omega) (Nat.cast_lt.2 hj)))
    rw [← coeff_poly_neg (G := G) (1, ⟨0, hn⟩), coeff_apply, sheet_poly, ← Polynomial.coeff_map, e]
    rw [coeff_apply, ← Polynomial.coeff_map] at this
    simpa [Polynomial.map_prod] using this
  · rw [hom_eval₂, show (sheet i).comp poly.toRingHom = _ from RingHom.ext (sheet_poly i), ← eval_map, e, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
