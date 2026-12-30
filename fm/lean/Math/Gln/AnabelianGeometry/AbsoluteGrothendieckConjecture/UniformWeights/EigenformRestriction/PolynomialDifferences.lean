import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open MvPolynomial AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section

variable {K : Type} [Field K] [CharZero K] {m : ℕ}

def mvPolynomialDiff (a : Fin m → K) (R : MvPolynomial (Fin m) K) : MvPolynomial (Fin m) K :=
  bind₁ (fun i => X i + C (a i)) R - R

theorem eval_bind_X_add_C (a c : Fin m → K) (R : MvPolynomial (Fin m) K) :
    eval c (bind₁ (fun i => X i + C (a i)) R) = eval (c + a) R := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem eval_D (a c : Fin m → K) (R : MvPolynomial (Fin m) K) :
    eval c (mvPolynomialDiff a R) = eval (c + a) R - eval c R := by
  simp [mvPolynomialDiff, eval_bind_X_add_C]

theorem mvPolynomial_ext_of_eval {R S : MvPolynomial (Fin m) K} (h : ∀ c, eval c R = eval c S) : R = S := by
  have : Infinite K := CharZero.infinite K
  exact MvPolynomial.funext h

theorem mvPolynomialDiff_comm (a b : Fin m → K) (R : MvPolynomial (Fin m) K) :
    mvPolynomialDiff a (mvPolynomialDiff b R) = mvPolynomialDiff b (mvPolynomialDiff a R) := mvPolynomial_ext_of_eval fun c => by
  simp only [eval_D]
  rw [add_right_comm c a b]
  ring

theorem mvPolynomialDiff_add (a : Fin m → K) (R S : MvPolynomial (Fin m) K) :
    mvPolynomialDiff a (R + S) = mvPolynomialDiff a R + mvPolynomialDiff a S := by
  simp only [mvPolynomialDiff, map_add]
  abel

theorem mvPolynomialDiff_smul (a : Fin m → K) (t : K) (R : MvPolynomial (Fin m) K) :
    mvPolynomialDiff a (t • R) = t • mvPolynomialDiff a R := by
  simp only [mvPolynomialDiff, map_smul, smul_sub]

theorem mvPolynomialDiff_zero (a : Fin m → K) : mvPolynomialDiff a (0 : MvPolynomial (Fin m) K) = 0 := by
  simp [mvPolynomialDiff]

def iteratedPolyDiff (as : List (Fin m → K)) (R : MvPolynomial (Fin m) K) : MvPolynomial (Fin m) K :=
  as.foldl (fun R a => mvPolynomialDiff a R) R

theorem iteratedPolyDiff_nil (R : MvPolynomial (Fin m) K) : iteratedPolyDiff [] R = R := rfl

theorem iteratedPolyDiff_cons (a : Fin m → K) (as : List (Fin m → K)) (R : MvPolynomial (Fin m) K) :
    iteratedPolyDiff (a :: as) R = iteratedPolyDiff as (mvPolynomialDiff a R) := rfl

theorem iteratedPolyDiff_mvPolynomialDiff (as : List (Fin m → K)) (a : Fin m → K) (R : MvPolynomial (Fin m) K) :
    iteratedPolyDiff as (mvPolynomialDiff a R) = mvPolynomialDiff a (iteratedPolyDiff as R) := by
  induction as generalizing R with
  | nil => rfl
  | cons b as ih => rw [iteratedPolyDiff_cons, iteratedPolyDiff_cons, mvPolynomialDiff_comm, ih]

theorem iteratedPolyDiff_add (as : List (Fin m → K)) (R S : MvPolynomial (Fin m) K) :
    iteratedPolyDiff as (R + S) = iteratedPolyDiff as R + iteratedPolyDiff as S := by
  induction as generalizing R S with
  | nil => rfl
  | cons b as ih => rw [iteratedPolyDiff_cons, iteratedPolyDiff_cons, iteratedPolyDiff_cons, mvPolynomialDiff_add, ih]

theorem iteratedPolyDiff_smul (as : List (Fin m → K)) (t : K) (R : MvPolynomial (Fin m) K) :
    iteratedPolyDiff as (t • R) = t • iteratedPolyDiff as R := by
  induction as generalizing R with
  | nil => rfl
  | cons b as ih => rw [iteratedPolyDiff_cons, iteratedPolyDiff_cons, mvPolynomialDiff_smul, ih]

theorem iteratedPolyDiff_zero (as : List (Fin m → K)) : iteratedPolyDiff as (0 : MvPolynomial (Fin m) K) = 0 := by
  induction as with
  | nil => rfl
  | cons b as ih => rw [iteratedPolyDiff_cons, mvPolynomialDiff_zero, ih]

theorem F_append (as bs : List (Fin m → K)) (R : MvPolynomial (Fin m) K) :
    iteratedPolyDiff (as ++ bs) R = iteratedPolyDiff bs (iteratedPolyDiff as R) := List.foldl_append ..

def polysKilledByDiffs (j : ℕ) : Submodule K (MvPolynomial (Fin m) K) where
  carrier := {R | ∀ as : List (Fin m → K), as.length = j → iteratedPolyDiff as R = 0}
  add_mem' := fun hR hS as h => by rw [iteratedPolyDiff_add, hR as h, hS as h, add_zero]
  zero_mem' := fun as _ => iteratedPolyDiff_zero as
  smul_mem' := fun t R hR as h => by rw [iteratedPolyDiff_smul, hR as h, smul_zero]

theorem G_long {j : ℕ} {R : MvPolynomial (Fin m) K} (hR : R ∈ polysKilledByDiffs (m := m) j)
    (as : List (Fin m → K)) (h : j ≤ as.length) : iteratedPolyDiff as R = 0 := by
  rw [← List.take_append_drop j as, F_append, hR _ (by simp; omega), iteratedPolyDiff_zero]

theorem mvPolynomialDiff_mem_polysKilledByDiffs {j : ℕ} {R : MvPolynomial (Fin m) K} (hR : R ∈ polysKilledByDiffs (m := m) j) (a : Fin m → K) :
    mvPolynomialDiff a R ∈ polysKilledByDiffs (m := m) j := fun as h => by rw [iteratedPolyDiff_mvPolynomialDiff, hR as h, mvPolynomialDiff_zero]

theorem eigenformRestriction_G_F {j : ℕ} {R : MvPolynomial (Fin m) K} (hR : R ∈ polysKilledByDiffs (m := m) j) (bs : List (Fin m → K)) :
    iteratedPolyDiff bs R ∈ polysKilledByDiffs (m := m) j := by
  induction bs generalizing R with
  | nil => exact hR
  | cons b bs ih => rw [iteratedPolyDiff_cons]; exact ih (mvPolynomialDiff_mem_polysKilledByDiffs hR b)

theorem dif_eval_eq_eval_iteratedPolyDiff {G : Type} [Group G] (Φ : G → Fin m → K) (hΦ : ∀ x y, Φ (x * y) = Φ x + Φ y)
    (l : List G) (c : Fin m → K) (R : MvPolynomial (Fin m) K) :
    dif l (fun z => eval (Φ z + c) R) = eval c (iteratedPolyDiff (l.map Φ) R) := by
  have h1 : Φ 1 = 0 := by
    have := hΦ 1 1
    rw [one_mul] at this
    exact left_eq_add.1 this
  induction l generalizing R with
  | nil => simp [dif, h1, iteratedPolyDiff_nil]
  | cons v l ih =>
    simp only [dif, List.map_cons, iteratedPolyDiff_cons]
    rw [← ih]
    congr 1
    funext y
    rw [eval_D, hΦ]
    congr 2
    abel

theorem mem_polysKilledByDiffs_of_eval_image {G : Type} [Group G] (Φ : G → Fin m → K)
    (hind : ∀ P : MvPolynomial (Fin m) K, (∀ v, eval (Φ v) P = 0) → P = 0) (j : ℕ)
    (R : MvPolynomial (Fin m) K)
    (h : ∀ l : List G, l.length = j → ∀ y, eval (Φ y) (iteratedPolyDiff (l.map Φ) R) = 0) : R ∈ polysKilledByDiffs (m := m) j := by
  induction j generalizing R with
  | zero =>
    intro as has
    rw [List.length_eq_zero_iff.1 has, iteratedPolyDiff_nil]
    exact hind R fun v => by simpa [iteratedPolyDiff_nil] using h [] rfl v
  | succ j ih =>
    intro as has
    cases as with
    | nil => simp at has
    | cons a as' =>
      have key : ∀ v, mvPolynomialDiff (Φ v) R ∈ polysKilledByDiffs (m := m) j := fun v => ih _ fun l hl y => by
        have := h (v :: l) (by simp [hl]) y
        simpa [iteratedPolyDiff_cons] using this
      have hS : ∀ v, mvPolynomialDiff (Φ v) (iteratedPolyDiff as' R) = 0 := fun v => by
        rw [← iteratedPolyDiff_mvPolynomialDiff]
        exact key v as' (by simpa using has)
      rw [iteratedPolyDiff_cons, iteratedPolyDiff_mvPolynomialDiff]
      apply mvPolynomial_ext_of_eval
      intro c
      rw [eval_D, map_zero]
      have hSc : bind₁ (fun i => X i + C (c i)) (iteratedPolyDiff as' R) - C (eval c (iteratedPolyDiff as' R)) = 0 := by
        refine hind _ fun v => ?_
        rw [eval_sub, eval_bind_X_add_C, eval_C]
        have := congrArg (eval c) (hS v)
        rw [eval_D, map_zero] at this
        rw [add_comm]
        exact this
      have := congrArg (eval a) hSc
      rw [eval_sub, eval_bind_X_add_C, eval_C, map_zero, add_comm] at this
      exact this

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction
