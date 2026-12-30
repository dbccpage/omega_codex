import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Bihomogeneity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.PrimitiveForm

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem chAt_eq_at {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p])
    (t : Fin n → Ω) : polynomialInSecondVariables p P t = substFirstVars P t := rfl

theorem linProd_eq_C_mul_prod_linearForm {Ω : Type} [Field Ω] {n δ : ℕ} (c : Ω) (y : Fin δ → Fin n → Ω) :
    linProd c y = C c * ∏ i, pointLinearForm (y i) := rfl

variable {p}

theorem eval_substFirstVars {R Ω : Type} [CommRing R] [CommRing Ω] [Algebra R Ω] {n : ℕ}
    (P : MvPolynomial (Fin n ⊕ Fin n) R) (t w : Fin n → Ω) :
    eval w (substFirstVars P t) = aeval (Sum.elim t w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substFirstVars]
  | add p q hp hq => simp only [substFirstVars, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [substFirstVars, map_mul] at *
    rw [hp]; congr 1; rcases i with j | j <;> simp

theorem aeval_swap {R Ω : Type} [CommRing R] [CommRing Ω] [Algebra R Ω] {n : ℕ}
    (P : MvPolynomial (Fin n ⊕ Fin n) R) (t w : Fin n → Ω) :
    aeval (Sum.elim t w) (rename Sum.swap P) = aeval (Sum.elim w t) P := by
  rw [aeval_rename]; congr 2; funext i; rcases i with j | j <;> rfl

theorem substFirstVars_algebraMap {R S Ω : Type} [CommRing R] [CommRing S] [CommRing Ω] [Algebra R S] [Algebra R Ω]
    [Algebra S Ω] [IsScalarTower R S Ω] {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) R) (w : Fin n → S) :
    substFirstVars P (fun j => algebraMap S Ω (w j)) = map (algebraMap S Ω) (substFirstVars P w) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substFirstVars, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [substFirstVars, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [substFirstVars, map_mul] at *
    rw [hp]; congr 1; rcases i with j | j <;> simp

theorem map_pointLinearForm {R S : Type} [Field R] [Field S] (f : R →+* S) {n : ℕ} (y : Fin n → R) :
    map f (pointLinearForm y) = pointLinearForm (fun j => f (y j)) := by
  simp [pointLinearForm]

theorem aeval_smul_of_isHomogeneous₃ {R Ω : Type} [CommRing R] [CommRing Ω] [Algebra R Ω] {n k : ℕ}
    (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous k) (la : Ω) (x : Fin n → Ω) :
    aeval (la • x) f = la ^ k * aeval x f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : Finsupp.weight 1 m = k := hf (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_pow, Finsupp.prod_pow]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, m i = k := by
    rw [← hk, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  rw [this]; ring

theorem specialisation_refl {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (y : Fin n → Ω) : Spec p y y :=
  fun _ _ _ h => h

theorem spec_smul_right {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {n : ℕ}
    (y : Fin n → Ω) (y' : Fin n → Ω') (h : Spec p y y') (la : Ω') : Spec p y (la • y') := by
  intro k f hf h0
  rw [aeval_smul_of_isHomogeneous₃ f hf, h k f hf h0, mul_zero]

theorem spec_smul_left {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ_[p] Ω] [Algebra ℂ_[p] Ω'] {n : ℕ}
    (y : Fin n → Ω) (z : Fin n → Ω') (h : Spec p y z) (la : Ω) (hla : la ≠ 0) : Spec p (la • y) z := by
  intro k f hf h0
  rw [aeval_smul_of_isHomogeneous₃ f hf] at h0
  exact h k f hf ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hla))

theorem rat_field_smul_eq {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} (y : Fin n → Ω) (la : Ω) (hla : la ≠ 0) :
    L0.Rat p (la • y) = L0.Rat p y := by
  unfold L0.Rat
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨j, k, rfl⟩
    by_cases hk : y k = 0
    · exact ⟨j, k, by rw [hk]; simp⟩
    · exact ⟨j, k, mul_div_mul_left _ _ hla⟩
  · rintro ⟨j, k, rfl⟩
    by_cases hk : y k = 0
    · exact ⟨j, k, by rw [hk]; simp⟩
    · exact ⟨j, k, (mul_div_mul_left _ _ hla).symm⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
