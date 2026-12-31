import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.SingleVariable
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.PowerCoefficients

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

theorem c_vars_eta (p : ℕ) [Fact p.Prime] {k : Type} [Field k] {σ : Type} [DecidableEq σ]
    (η : MvPolynomial σ k) (υ : k) (v : σ) (hv : v ∈ η.vars) :
    v ∈ (η ^ p + C υ * η).vars := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [mem_vars_iff_degreeOf_ne_zero, ← c_natDegree_Psi] at hv ⊢
  rw [map_add, map_pow, map_mul, c_Psi_C]
  have he : 0 < (c_Psi k v η).natDegree := Nat.pos_of_ne_zero hv
  obtain ⟨h1, _⟩ := c_top_coeff p hp1 (c_Psi k v η) (C υ) he
  have hQ : c_Psi k v η ≠ 0 := by intro h; rw [h] at he; simp at he
  have hne : ((c_Psi k v η) ^ p + Polynomial.C (C υ) * c_Psi k v η).coeff
      (p * (c_Psi k v η).natDegree) ≠ 0 := by
    rw [h1]; exact pow_ne_zero p (Polynomial.leadingCoeff_ne_zero.2 hQ)
  have := Polynomial.le_natDegree_of_ne_zero hne
  have : 0 < p * (c_Psi k v η).natDegree := Nat.mul_pos (by omega) he
  omega

theorem c_supp_delta {k : Type} [Field k] {g : ℕ} (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k)
    (hT : IsTriangularPolyLaw F) (j : Fin g) (κ : k) (φ : MvPolynomial (Fin g) k)
    (hφ : φ ∈ MvPolynomial.supported k {l : Fin g | l < j}) :
    MvPolynomial.bind₁ F (C κ * X j + φ) - rename Sum.inl (C κ * X j + φ) -
      rename Sum.inr (C κ * X j + φ) ∈ MvPolynomial.supported k (lowerDoubledVariables j) := by
  classical
  set A := MvPolynomial.supported k (lowerDoubledVariables j)
  have hinl : ∀ i : Fin g, i < j → X (Sum.inl i) ∈ A := fun i hi =>
    MvPolynomial.X_mem_supported.2 (by simpa [lowerDoubledVariables] using hi)
  have hinr : ∀ i : Fin g, i < j → X (Sum.inr i) ∈ A := fun i hi =>
    MvPolynomial.X_mem_supported.2 (by simpa [lowerDoubledVariables] using hi)
  have hFi : ∀ i : Fin g, i < j → F i ∈ A := by
    intro i hi
    have h0 : F i - X (Sum.inl i) - X (Sum.inr i) ∈ A := by
      refine MvPolynomial.supported_mono ?_ (hT i)
      intro v hv; simp only [lowerDoubledVariables, Set.mem_ofPred_eq] at hv ⊢; exact lt_trans hv hi
    have : F i = (F i - X (Sum.inl i) - X (Sum.inr i)) + X (Sum.inl i) + X (Sum.inr i) := by ring
    rw [this]; exact A.add_mem (A.add_mem h0 (hinl i hi)) (hinr i hi)
  rw [MvPolynomial.mem_supported] at hφ
  have hb : MvPolynomial.bind₁ F φ ∈ A := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_bind₁ F φ hv)
    exact (MvPolynomial.mem_supported.1 (hFi i (hφ hi))) hvi
  have hl : rename Sum.inl φ ∈ A := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ φ hv)
    simpa [lowerDoubledVariables] using hφ hi
  have hr : rename Sum.inr φ ∈ A := by
    rw [MvPolynomial.mem_supported]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ φ hv)
    simpa [lowerDoubledVariables] using hφ hi
  have hj : F j - X (Sum.inl j) - X (Sum.inr j) ∈ A := hT j
  have heq : MvPolynomial.bind₁ F (C κ * X j + φ) - rename Sum.inl (C κ * X j + φ) -
      rename Sum.inr (C κ * X j + φ) = C κ * (F j - X (Sum.inl j) - X (Sum.inr j)) +
        (MvPolynomial.bind₁ F φ - rename Sum.inl φ - rename Sum.inr φ) := by
    simp only [map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, rename_C,
      rename_X]
    ring
  rw [heq]
  exact A.add_mem (A.mul_mem (A.algebraMap_mem κ) hj) (A.sub_mem (A.sub_mem hb hl) hr)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
