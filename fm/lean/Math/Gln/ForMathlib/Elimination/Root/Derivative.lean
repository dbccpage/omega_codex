import Gln.ForMathlib.Derivation.Taylor
import Gln.ForMathlib.Elimination.Root.Basic
import Gln.ForMathlib.NumberField.Place.Average
import Gln.ForMathlib.Polynomial.Divisibility.Relations
later_mathlib

open MvPolynomial Set

namespace Size

variable {R : Type*} [CommRing R] {κ τ : Type*} [Fintype κ]
variable {σ : GrowthScale} {s g : ℕ}

section Ring

variable {S : Set R} {a : R}

theorem iterate_derivation_mem_smallPolyValues {k : Type*} [CommRing k] [Algebra k R]
    {D : Derivation k R R}
    {E j : ℕ} (hD : MapsTo D S (smallPolyValues E S)) (ha : a ∈ smallPolyValues g S)
    (size_le : g + j * (2 * E) ≤ 2 ^ E) :
    D^[j] a ∈ smallPolyValues (g + j * (2 * E)) S := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact smallPolyValues_mono
      (by lia) subset_rfl (derivation_mem_smallPolyValues_add (l := E) D (ih (by lia)) hD (by lia))

theorem iterate_derivative_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' S))) (l : ℕ) :
    Polynomial.derivative^[l] P ∈
      smallPolyValues (g * (g + 3)) (insert Polynomial.X (Polynomial.C '' S)) := by
  have degree : P.natDegree ≤ g := natDegree_le_of_mem_smallPolyValues hP
  have coeff (i) : (Polynomial.derivative^[l] P).coeff i ∈ smallPolyValues (g * g + g) S := by
    rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
    obtain le | lt := le_or_gt (i + l) g
    · refine mul_mem_smallPolyValues_add (natCast_mem_smallPolyValues_of_le_two_pow ?_)
        (polynomial_coeff_mem_smallPolyValues hP _)
      grw [Nat.descFactorial_le_pow, le, Nat.pow_le_two_pow_mul, le_of_add_le_right le]
    · simp [P.coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt), zero_mem_smallPolyValues]
  exact smallPolyValues_mono (by lia) subset_rfl <| polynomial_mem_smallPolyValues_of_coeff
    ((P.natDegree_iterate_derivative l).trans (tsub_le_self.trans degree)) coeff

theorem iterate_derivative_mem_smallPolyValues_add_two {P : Polynomial R}
    (hP : P ∈ smallPolyValues (σ s) (insert Polynomial.X (Polynomial.C '' S))) (l : ℕ) :
    Polynomial.derivative^[l] P ∈
      smallPolyValues (σ (s + 2)) (insert Polynomial.X (Polynomial.C '' S)) :=
  have size : σ s * (σ s + 3) ≤ σ (s + 2) :=
    calc σ s * (σ s + 3) ≤ σ s * σ s * (σ s * σ s) := by
          nlinarith [σ.two_le s, Nat.pow_le_pow_left (σ.two_le s) 2]
      _ ≤ σ (s + 2) := GrowthScale.mul_le (σ.mul_self_le s) (σ.mul_self_le s)
  smallPolyValues_mono size subset_rfl (iterate_derivative_mem_smallPolyValues hP l)

end Ring

section Domain

variable [IsDomain R] [CharZero R] {S : Set R} {a : R}

theorem exists_isRoot_derivative_ne_zero (ha : a ∈ smallRoots (σ s) S) :
    ∃ P ∈ smallPolyValues (σ (s + 2)) (insert Polynomial.X (Polynomial.C '' S)),
      P.IsRoot a ∧ ¬ P.derivative.IsRoot a := by
  obtain ⟨P, hP, ne, root⟩ := ha
  obtain ⟨m, hm : P.rootMultiplicity a = m + 1⟩ :=
    Nat.exists_eq_add_one.2 ((P.rootMultiplicity_pos ne).2 root)
  refine ⟨_, iterate_derivative_mem_smallPolyValues_add_two hP m,
    Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, ← hm,
    Polynomial.IsRoot, Polynomial.eval_iterate_derivative_rootMultiplicity]
  simpa [Nat.factorial_ne_zero] using P.eval_divByMonic_pow_rootMultiplicity_ne_zero a ne

omit [Fintype κ] in
theorem exists_eval_pderiv_ne_zero {x : κ → R} (ha : a ∈ smallRoots (σ s) (S ∪ range x)) :
    ∃ P ∈ smallPolysOver (σ (s + 2)) S (Option κ), eval (fun o => o.elim a x) P = 0 ∧
      eval (fun o => o.elim a x) (pderiv none P) ≠ 0 := by
  obtain ⟨_, small, root, simple⟩ := exists_isRoot_derivative_ne_zero ha
  have image : S ∪ range x = eval x '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp']
  rw [image, ← image_polynomialMap_smallPolyValues] at small
  obtain ⟨P, hP, rfl⟩ := small
  have value (Q : MvPolynomial (Option κ) R) :
      eval (fun o => o.elim a x) Q = ((optionEquivLeft R κ Q).map (eval x)).eval a :=
    aeval_optionElim Q a x
  refine ⟨(optionEquivLeft R κ).symm P,
    map_mem_smallPolyValues _ ?_ hP, by simpa [value] using root,
    by simpa [value, optionEquivLeft_pderiv_none] using simple⟩
  rintro _ (rfl | ⟨_, ⟨c, hc, rfl⟩ | ⟨j, rfl⟩, rfl⟩) <;> simp [*]

theorem derivation_mem_boundedFractions {k : Type*} [CommRing k] [Algebra k R]
    (D : Derivation k R R) (ha : a ∈ smallRoots (σ s) S) :
    D a ∈ boundedFractions (σ (s + 5)) (insert a (S ∪ D '' S)) := by
  obtain ⟨P, hP, root, simple⟩ := exists_isRoot_derivative_ne_zero ha
  let T := insert a (S ∪ D '' S)
  have generators : MapsTo (Polynomial.evalRingHom a) (insert .X (Polynomial.C '' S)) T := by
    rintro _ (rfl | ⟨c, hc, rfl⟩) <;> simp [T, *]
  have denominator : P.derivative.eval a ∈ smallPolyValues (σ (s + 4)) T :=
    map_mem_smallPolyValues _ generators (iterate_derivative_mem_smallPolyValues_add_two hP 1)
  let δ : Polynomial R →+ R :=
    .mk' (fun Q => Q.derivative.eval a * D a - D (Q.eval a)) fun Q Q' => by simp; ring
  have numerator : δ P ∈ smallPolyValues (σ (s + 2) + σ (s + 2) + σ (s + 2)) T := by
    refine map_mem_smallPolyValues_of_leibniz _ δ (fun Q Q' => ?_) generators ?_ hP
      Nat.lt_two_pow_self.le
    · simp [δ]
      ring
    · rintro _ (rfl | ⟨c, hc, rfl⟩)
      · simpa [δ] using zero_mem_smallPolyValues
      · have mem : D c ∈ T := .inr (.inr (mem_image_of_mem D hc))
        simpa [δ] using neg_mem_smallPolyValues (mem_smallPolyValues_of_mem mem)
  have size : σ (s + 2) + σ (s + 2) + σ (s + 2) ≤ σ (s + 4) := by linarith [σ.three_mul_le (s + 2)]
  exact mem_boundedFractions_of_le ⟨_, smallPolyValues_mono size subset_rfl numerator, _,
    denominator, simple, by simp [δ, root.eq_zero]⟩ (by omega)

theorem derivation_mem_smallRoots {k : Type*} [CommRing k] [Algebra k R] (D : Derivation k R R)
    (ha : a ∈ smallRoots (σ s) S) : D a ∈ smallRoots (σ (s + 20)) (S ∪ D '' S) :=
  mem_smallRoots_of_le (mem_smallRoots_insert_trans (mem_smallRoots_of_mem_boundedFractions
    (derivation_mem_boundedFractions D ha))
      (smallRoots_mono (σ.mono (by omega)) subset_union_left ha))
    (by omega)

end Domain

end Size
