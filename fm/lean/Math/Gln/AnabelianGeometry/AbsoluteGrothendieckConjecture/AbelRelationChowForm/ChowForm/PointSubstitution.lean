import Mathlib.Algebra.MvPolynomial.Equiv
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.AlgebraicIndependent.Defs

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section

variable {R Ω : Type} [CommRing R] [CommRing Ω] [Algebra R Ω] {n : ℕ}

def substFirstVars (P : MvPolynomial (Fin n ⊕ Fin n) R) (t : Fin n → Ω) : MvPolynomial (Fin n) Ω :=
  aeval (Sum.elim (fun j => C (t j)) X) P

def iteratedPolynomialEquiv : MvPolynomial (Fin n ⊕ Fin n) R ≃ₐ[R] MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
  (renameEquiv R (Equiv.sumComm (Fin n) (Fin n))).trans (sumAlgEquiv R (Fin n) (Fin n))

theorem E_X_inl (j : Fin n) : iteratedPolynomialEquiv (X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) R) = C (X j) := by
  simp [iteratedPolynomialEquiv, sumAlgEquiv_X_inr]

theorem E_X_inr (j : Fin n) : iteratedPolynomialEquiv (X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) R) = X j := by
  simp [iteratedPolynomialEquiv, sumAlgEquiv_X_inl]

theorem iteratedPolynomialEquiv_C (a : R) : iteratedPolynomialEquiv (C a : MvPolynomial (Fin n ⊕ Fin n) R) = C (C a) := by
  simp [iteratedPolynomialEquiv, sumAlgEquiv_C_inl]

theorem substFirstVars_eq_map (P : MvPolynomial (Fin n ⊕ Fin n) R) (t : Fin n → Ω) :
    substFirstVars P t = map (aeval t).toRingHom (iteratedPolynomialEquiv P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substFirstVars, iteratedPolynomialEquiv_C]
  | add p q hp hq =>
    rw [show substFirstVars (p + q) t = substFirstVars p t + substFirstVars q t by simp [substFirstVars], hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    rw [show substFirstVars (p * X i) t = substFirstVars p t * substFirstVars (X i : MvPolynomial (Fin n ⊕ Fin n) R) t by simp [substFirstVars], hp]
    congr 1
    rcases i with j | j
    · simp [substFirstVars, E_X_inl]
    · simp [substFirstVars, E_X_inr]

theorem substFirstVars_injective {θ : Fin n → Ω} (hθ : AlgebraicIndependent R θ) :
    Function.Injective (fun P : MvPolynomial (Fin n ⊕ Fin n) R => substFirstVars P θ) := by
  intro P Q h
  simp only [substFirstVars_eq_map] at h
  exact iteratedPolynomialEquiv.injective (map_injective _ hθ h)

theorem E_rename_inl (f : MvPolynomial (Fin n) R) :
    iteratedPolynomialEquiv (rename Sum.inl f : MvPolynomial (Fin n ⊕ Fin n) R) = C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [iteratedPolynomialEquiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, E_X_inl]

theorem at_rename_inl (f : MvPolynomial (Fin n) R) (t : Fin n → Ω) :
    substFirstVars (rename Sum.inl f) t = C (aeval t f) := by
  rw [substFirstVars_eq_map, E_rename_inl, map_C]; rfl

theorem at_rename_inr (g : MvPolynomial (Fin n) R) (t : Fin n → Ω) :
    substFirstVars (rename Sum.inr g) t = map (algebraMap R Ω) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [substFirstVars, algebraMap_eq]
  | add p q hp hq => simp only [map_add, ← hp, ← hq]; simp [substFirstVars]
  | mul_X p i hp =>
    simp only [map_mul, ← hp, map_X]
    simp [substFirstVars]

theorem coeff_substFirstVars (P : MvPolynomial (Fin n ⊕ Fin n) R) (t : Fin n → Ω) (μ : Fin n →₀ ℕ) :
    coeff μ (substFirstVars P t) = aeval t (coeff μ (iteratedPolynomialEquiv P)) := by
  rw [substFirstVars_eq_map, CompatibilityTheory.MvPolynomial.coeff_map]; rfl

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
