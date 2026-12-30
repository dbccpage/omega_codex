import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.Specialization

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

variable {k : Type} [Field k] {g : ℕ} (j : Fin g)

theorem c_psi_F (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k) (hT : IsTriangularPolyLaw F)
    (hF0 : ∀ i : Fin g, MvPolynomial.bind₁
      (Sum.elim (fun l : Fin g => (MvPolynomial.X l : MvPolynomial (Fin g) k)) (fun _ : Fin g => 0))
      (F i) = MvPolynomial.X i)
    (i : Fin g) (hi : i ≤ j) : c_psi k j (F i) = c_eps k j i := by
  set r := F i - X (Sum.inl i) - X (Sum.inr i) with hr
  have hrs : r ∈ MvPolynomial.supported k (lowerDoubledVariables i) := hT i
  have hψr : c_psi k j r = 0 := by
    have key : (c_psi k j).toRingHom r = ((Polynomial.C.comp (c_Psi k j).toRingHom).comp
        (MvPolynomial.bind₁ (Sum.elim (fun l : Fin g => (X l : MvPolynomial (Fin g) k))
          (fun _ : Fin g => 0))).toRingHom) r := by
      apply MvPolynomial.hom_congr_vars
      · ext a; simp [c_psi, Polynomial.algebraMap_apply]
      · intro v hv _
        rw [MvPolynomial.mem_supported] at hrs
        have hv' := hrs hv
        simp only [lowerDoubledVariables, Set.mem_ofPred_eq] at hv'
        rcases v with l | l
        · simp [c_psi]
        · have hl : l ≠ j := by
            intro h; subst h; simp at hv'; exact absurd (lt_of_lt_of_le hv' hi) (lt_irrefl _)
          simp [c_psi, hl]
      · rfl
    have h2 := hF0 i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply] at key
    have hb : MvPolynomial.bind₁ (Sum.elim (fun l : Fin g => (X l : MvPolynomial (Fin g) k))
        (fun _ : Fin g => 0)) r = 0 := by
      rw [hr, map_sub, map_sub, h2]; simp
    rw [key, hb]; simp
  have hF : F i = X (Sum.inl i) + X (Sum.inr i) + r := by rw [hr]; ring
  rw [hF, map_add, map_add, hψr, add_zero]
  simp [c_psi, c_eps]

theorem c_psi_bind (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k) (hT : IsTriangularPolyLaw F)
    (hF0 : ∀ i : Fin g, MvPolynomial.bind₁
      (Sum.elim (fun l : Fin g => (MvPolynomial.X l : MvPolynomial (Fin g) k)) (fun _ : Fin g => 0))
      (F i) = MvPolynomial.X i)
    (f : MvPolynomial (Fin g) k) (hf : ∀ i ∈ f.vars, i ≤ j) :
    c_psi k j (MvPolynomial.bind₁ F f) =
      Polynomial.taylor Polynomial.X ((c_Psi k j f).map Polynomial.C) := by
  rw [← c_aeval_eps, c_psi, MvPolynomial.aeval_bind₁]
  have : (aeval (fun i => aeval (Sum.elim (fun i => Polynomial.C (c_Psi k j (X i)))
      (fun i => if i = j then Polynomial.X else 0)) (F i))).toRingHom f =
      (aeval (c_eps k j)).toRingHom f := by
    apply MvPolynomial.hom_congr_vars
    · ext a; simp
    · intro i hi _
      have := c_psi_F j F hT hF0 i (hf i hi)
      simp only [c_psi] at this
      simpa using this
    · rfl
  simpa using this

end

end AbsoluteGrothendieck.UltrametricPolydiscs
