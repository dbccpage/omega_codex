import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.ResidueDegreeBound

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def boundedExponentVector {g d : ℕ} (a : Fin g → Fin (d + 1)) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j : ℕ))

theorem boundedExponentVector_injective {g d : ℕ} : Function.Injective (boundedExponentVector (g := g) (d := d)) := by
  intro a a' h
  funext j
  have := congrArg (fun s : Fin g →₀ ℕ => s j) h
  simp only [boundedExponentVector, Finsupp.coe_equivFunOnFinite_symm] at this
  exact Fin.ext this

def boundedMonomialPoly (S : gaussFieldSetting p CC) (n d : ℕ) (t : Fin n × (Fin S.g → Fin (d + 1))) :
    Polynomial (MvPolynomial (Fin S.g) S.C') :=
  Polynomial.monomial (t.1 : ℕ) (MvPolynomial.monomial (boundedExponentVector t.2) 1)

def boundedMonomialValue (S : gaussFieldSetting p CC) (x : CC) (n d : ℕ) (t : Fin n × (Fin S.g → Fin (d + 1))) : CC :=
  (boundedMonomialPoly S n d t).eval₂ (ev S) x

def boundedMonomialSpan (S : gaussFieldSetting p CC) (x : CC) (n d : ℕ) : Submodule S.C' CC :=
  Submodule.span S.C' (Set.range (boundedMonomialValue S x n d))

theorem exists_poly_of_mem_boundedMonomialSpan (S : gaussFieldSetting p CC) (x : CC) (n d : ℕ) (hn : 1 ≤ n) (E : Subfield CC)
    (hE1 : ∀ P, ev S P ∈ E) (hx : x ∈ E) (w : CC) (hw : w ∈ boundedMonomialSpan S x n d) :
    w ∈ E ∧ ∃ Z : Polynomial (MvPolynomial (Fin S.g) S.C'), Z.natDegree < n ∧
      (∀ j, DegLe d (Z.coeff j)) ∧ w = Z.eval₂ (ev S) x := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    refine ⟨?_, boundedMonomialPoly S n d t, ?_, ?_, rfl⟩
    · unfold boundedMonomialValue boundedMonomialPoly; rw [Polynomial.eval₂_monomial]; exact E.mul_mem (hE1 _) (E.pow_mem hx _)
    · unfold boundedMonomialPoly; exact (Polynomial.natDegree_monomial_le _).trans_lt t.1.2
    · intro j i; unfold boundedMonomialPoly; rw [Polynomial.coeff_monomial]; split_ifs
      · rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
        simp only [boundedExponentVector, Finsupp.coe_equivFunOnFinite_symm]
        exact Nat.lt_succ_iff.mp (t.2 i).2
      · simp
  | zero => exact ⟨E.zero_mem, 0, by rw [Polynomial.natDegree_zero]; omega, fun j i => by simp, by simp⟩
  | add w w' _ _ h h' =>
    obtain ⟨hwE, Z, hZ1, hZ2, rfl⟩ := h
    obtain ⟨hwE', Z', hZ1', hZ2', rfl⟩ := h'
    refine ⟨E.add_mem hwE hwE', Z + Z',
      (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hZ1 hZ1'), fun j i => ?_,
      by rw [Polynomial.eval₂_add]⟩
    rw [Polynomial.coeff_add]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hZ2 j i) (hZ2' j i))
  | smul c w _ h =>
    obtain ⟨hwE, Z, hZ1, hZ2, rfl⟩ := h
    have hc : ((c : S.C') : CC) ∈ E := by simpa [ev] using hE1 (MvPolynomial.C c)
    refine ⟨?_, Polynomial.C (MvPolynomial.C c) * Z,
      (Polynomial.natDegree_C_mul_le _ _).trans_lt hZ1, fun j i => ?_, ?_⟩
    · rw [Algebra.smul_def]; exact E.mul_mem hc hwE
    · rw [Polynomial.coeff_C_mul]; exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hZ2 j i)
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Algebra.smul_def]
      simp [ev, Subfield.algebraMap_ofSubfield]

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
