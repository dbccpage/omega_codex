import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TriangularReduction.SingleVariable

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPolynomial

noncomputable section

variable {k : Type} [Field k] {g : ℕ}

def c_psi (k : Type) [Field k] {g : ℕ} (j : Fin g) : MvPolynomial (Fin g ⊕ Fin g) k →ₐ[k]
    Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k)) :=
  aeval (Sum.elim (fun i => Polynomial.C (c_Psi k j (X i)))
    (fun i => if i = j then Polynomial.X else 0))

def c_eps (k : Type) [Field k] {g : ℕ} (j : Fin g) (i : Fin g) :
    Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k)) :=
  Polynomial.C (c_Psi k j (X i)) + if i = j then Polynomial.X else 0

variable (j : Fin g)

theorem c_psi_inl (f : MvPolynomial (Fin g) k) :
    c_psi k j (rename Sum.inl f) = Polynomial.C (c_Psi k j f) := by
  rw [c_psi, aeval_rename, Sum.elim_comp_inl]
  have : ((aeval fun i => Polynomial.C (c_Psi k j (X i))).toRingHom :
      MvPolynomial (Fin g) k →+* Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k))) =
      Polynomial.C.comp (c_Psi k j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [Polynomial.algebraMap_apply]
    · intro i; simp
  exact congrArg (fun φ => φ f) this

theorem c_psi_inr (f : MvPolynomial (Fin g) k) :
    c_psi k j (rename Sum.inr f) = (c_Psi k j f).map
      (Polynomial.C.comp ((algebraMap k (MvPolynomial {b // b ≠ j} k)).comp constantCoeff)) := by
  rw [c_psi, aeval_rename, Sum.elim_comp_inr]
  have : ((aeval fun i : Fin g => if i = j then
      (Polynomial.X : Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k))) else 0).toRingHom :
      MvPolynomial (Fin g) k →+* Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k))) =
      (Polynomial.mapRingHom (Polynomial.C.comp
        ((algebraMap k (MvPolynomial {b // b ≠ j} k)).comp constantCoeff))).comp
        (c_Psi k j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [Polynomial.algebraMap_apply]
    · intro i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi, c_Psi_X_ne j i hi]
  exact congrArg (fun φ => φ f) this

theorem c_aeval_eps (f : MvPolynomial (Fin g) k) :
    aeval (c_eps k j) f = Polynomial.taylor Polynomial.X ((c_Psi k j f).map Polynomial.C) := by
  have : ((aeval (c_eps k j)).toRingHom :
      MvPolynomial (Fin g) k →+* Polynomial (Polynomial (MvPolynomial {b // b ≠ j} k))) =
      ((Polynomial.taylorAlgHom Polynomial.X).toRingHom.comp
        (Polynomial.mapRingHom Polynomial.C)).comp (c_Psi k j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [Polynomial.algebraMap_apply]
    · intro i
      by_cases hi : i = j
      · subst hi; simp [c_eps, add_comm]
      · simp [c_eps, hi, c_Psi_X_ne j i hi]
  exact congrArg (fun φ => φ f) this

end

end AbsoluteGrothendieck.UltrametricPolydiscs
