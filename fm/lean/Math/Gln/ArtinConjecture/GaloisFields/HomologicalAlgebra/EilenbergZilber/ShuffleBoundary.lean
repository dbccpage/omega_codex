import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.TwoGroups
set_option autoImplicit false
namespace ArtinGaloisProofs.EilenbergZilberSlant
open ArtinSoluble.Z.K (cob)
variable {I V V' A : Type} [AddCommGroup A]

theorem cob_nil (f : List I → A) : cob f [] = 0 := rfl

theorem cob_cons (f : List I → A) (x : I) (s : List I) :
    cob f (x :: s) = f s - cob (fun t => f (x :: t)) s := rfl

theorem cob_congr (s : List I) : ∀ (f g : List I → A),
    (∀ t, t.length + 1 = s.length → f t = g t) → cob f s = cob g s := by
  induction s with
  | nil => intro f g _; rfl
  | cons x s ih =>
    intro f g h
    rw [cob_cons, cob_cons, h s rfl, ih (fun t => f (x :: t)) (fun t => g (x :: t))]
    intro t ht
    exact h _ (by simp [ht])

theorem cob_add (s : List I) : ∀ (f g : List I → A),
    cob (fun t => f t + g t) s = cob f s + cob g s := by
  induction s with
  | nil => intro f g; simp [cob_nil]
  | cons x s ih => intro f g; simp only [cob_cons, ih]; abel

theorem cob_smul (m : ℤ) (s : List I) : ∀ (f : List I → A),
    cob (fun t => m • f t) s = m • cob f s := by
  induction s with
  | nil => intro f; simp [cob_nil]
  | cons x s ih => intro f; simp only [cob_cons, ih, smul_sub]

theorem cob_zero (s : List I) : cob (fun _ => (0 : A)) s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [cob_cons, ih, sub_zero]

theorem cob_atNil (k : A) (s : List I) :
    cob (fun t => if t.length = 0 then k else 0) s = if s.length = 1 then k else 0 := by
  cases s with
  | nil => simp [cob_nil]
  | cons x s =>
    have h : (fun t : List I => if (x :: t).length = 0 then k else 0) = fun _ => (0 : A) := by simp
    rw [cob_cons, h, cob_zero]
    simp

theorem cob_ofFn : ∀ (n : ℕ) (f : List I → A) (τ : Fin (n + 1) → I),
    cob f (List.ofFn τ) = ∑ k : Fin (n + 1), ((-1 : ℤ) ^ k.val) • f (List.ofFn (τ ∘ k.succAbove)) := by
  intro n
  induction n with
  | zero => intro f τ; simp [List.ofFn_succ, cob_cons, cob_nil]
  | succ n ih =>
    intro f τ
    rw [List.ofFn_succ, cob_cons, ih, Fin.sum_univ_succ (n := n + 1)]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    conv_rhs => rw [List.ofFn_succ]
    simp [Function.comp_def]

def sh : List V → List V' → (List (V × V') → A) → A
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | x :: xs, y :: ys, c =>
    (if xs.length = 0 ∧ ys.length = 0 then c [(x, y)] else 0)
      + sh xs (y :: ys) (fun l => c ((x, y) :: l))
      + ((-1 : ℤ) ^ xs.length) • sh (x :: xs) ys (fun l => c ((x, y) :: l))
termination_by X Y => X.length + Y.length

theorem sh_nil_left (Y : List V') (c : List (V × V') → A) : sh ([] : List V) Y c = 0 := by
  simp [sh]

theorem sh_nil_right (X : List V) (c : List (V × V') → A) : sh X ([] : List V') c = 0 := by
  cases X <;> simp [sh]

theorem sh_cons (x : V) (xs : List V) (y : V') (ys : List V') (c : List (V × V') → A) :
    sh (x :: xs) (y :: ys) c =
    (if xs.length = 0 ∧ ys.length = 0 then c [(x, y)] else 0)
      + sh xs (y :: ys) (fun l => c ((x, y) :: l))
      + ((-1 : ℤ) ^ xs.length) • sh (x :: xs) ys (fun l => c ((x, y) :: l)) := by
  rw [sh]

theorem sh_sub (X : List V) : ∀ (Y : List V') (c d : List (V × V') → A),
    sh X Y (fun l => c l - d l) = sh X Y c - sh X Y d := by
  induction X with
  | nil => intro Y c d; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c d; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c d
      simp only [sh_cons, ihx, ihy, smul_sub]
      split_ifs <;> abel

theorem sh_congr (X : List V) : ∀ (Y : List V') (c d : List (V × V') → A),
    (∀ l, l.length + 1 = X.length + Y.length → c l = d l) → sh X Y c = sh X Y d := by
  induction X with
  | nil => intro Y c d _; simp [sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c d _; simp [sh_nil_right]
    | cons y ys ihy =>
      intro c d h
      rw [sh_cons, sh_cons, ihx (y :: ys) (fun l => c ((x, y) :: l)) (fun l => d ((x, y) :: l)),
        ihy (fun l => c ((x, y) :: l)) (fun l => d ((x, y) :: l))]
      · split_ifs with hh
        · rw [h [(x, y)]]
          simp [hh.1, hh.2]
        · rfl
      · intro l hl
        apply h
        simp only [List.length_cons] at hl ⊢
        omega
      · intro l hl
        apply h
        simp only [List.length_cons] at hl ⊢
        omega

theorem sh_cob (X : List V) : ∀ (Y : List V') (c : List (V × V') → A),
    sh X Y (cob c) = cob (fun t => sh t Y c) X
      + ((-1 : ℤ) ^ (X.length + 1)) • cob (fun t => sh X t c) Y
      + (if X.length = 1 ∧ Y.length = 1 then c [] else 0) := by
  induction X with
  | nil => intro Y c; simp [sh_nil_left, cob_nil, cob_zero]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c; simp [sh_nil_right, cob_nil, cob_zero]
    | cons y ys ihy =>
      intro c
      have hX : cob (fun t => sh (x :: t) (y :: ys) c) xs
          = (if xs.length = 1 ∧ ys.length = 0 then c [(x, y)] else 0)
            + cob (fun t => sh t (y :: ys) (fun l => c ((x, y) :: l))) xs
            + ((-1 : ℤ) ^ (xs.length + 1)) • cob (fun t => sh (x :: t) ys (fun l => c ((x, y) :: l))) xs := by
        rw [← cob_smul]
        have e : (if xs.length = 1 ∧ ys.length = 0 then c [(x, y)] else 0)
            = cob (fun t => if t.length = 0 then (if ys.length = 0 then c [(x, y)] else 0) else 0) xs := by
          rw [cob_atNil]; simp [ite_and]
        rw [e, ← cob_add, ← cob_add]
        apply cob_congr
        intro t ht
        rw [sh_cons, ← ht]
        simp [pow_succ, ite_and]
      have hY : cob (fun t => sh (x :: xs) (y :: t) c) ys
          = (if xs.length = 0 ∧ ys.length = 1 then c [(x, y)] else 0)
            + cob (fun t => sh xs (y :: t) (fun l => c ((x, y) :: l))) ys
            + ((-1 : ℤ) ^ xs.length) • cob (fun t => sh (x :: xs) t (fun l => c ((x, y) :: l))) ys := by
        rw [← cob_smul]
        have e : (if xs.length = 0 ∧ ys.length = 1 then c [(x, y)] else 0)
            = cob (fun t => if t.length = 0 then (if xs.length = 0 then c [(x, y)] else 0) else 0) ys := by
          rw [cob_atNil]; simp [ite_and]; split_ifs <;> rfl
        rw [e, ← cob_add, ← cob_add]
        apply cob_congr
        intro t _
        rw [sh_cons]
        by_cases h : t.length = 0 <;> simp [h]
      rw [sh_cons]
      simp only [cob_cons c, sh_sub]
      rw [ihx, ihy, cob_cons (fun t => sh t (y :: ys) c), cob_cons (fun t => sh (x :: xs) t c), hX, hY,
        cob_cons (fun t => sh xs t fun l => c ((x, y) :: l)),
        cob_cons (fun t => sh t ys fun l => c ((x, y) :: l))]
      simp only [List.length_cons, cob_nil, sub_zero, Nat.succ_ne_zero, Nat.add_eq_right]
      rcases neg_one_pow_eq_or ℤ xs.length with h | h <;>
      · simp only [pow_succ, h]
        split_ifs <;> simp_all <;> abel

end ArtinGaloisProofs.EilenbergZilberSlant
