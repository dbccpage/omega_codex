import Std

/-!
# Complete `q + 1` Mutually Unbiased Bases in Odd Prime-Power Dimension (Core-Only)

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero user-defined axioms). AuthorityEffect: None.

Full core-only port of `fm/lean/MUB/MubPrimePowerOddCharacteristic.lean`
(historical Mathlib-dependent copy preserved byte-identical), extended with
non-vacuous concrete witnesses and an odd-characteristic negative control:
1. Core algebraic structures `FinField`, `StarDomain`, and `UnitaryAddChar`,
   with permutation-invariant finite summation `sumF` via `List.Perm`.
2. General odd-characteristic Weil-sum identity (`weil_sum_mul_star`),
   orthogonality (`basis_orthogonal`), mutual unbiasedness (`basis_unbiased`),
   packaged complete family theorem (`mub_family`), and basis count
   `card_bases` (`= F.card + 1`).
3. Concrete non-vacuous witnesses:
   - `mub_family_d3`: instantiates the abstract theorem on `Fin 3` over
     `Z[ω]` (with an elementary integral-domain proof via
     `4(a^2 - ab + b^2) = (2a - b)^2 + 3b^2`), yielding 4 complete MUBs in `d = 3`.
   - `mub_family_d5_concrete`: verifies the complete 6-MUB family in `d = 5`
     over `Z[zeta_5]` directly.
4. Characteristic-2 negative controls on `Fin 2`:
   - `char_two_fails_two_ne_zero`: exhibits `1 + 1 = 0` in `GF(2)`.
   - `weil_sum_fails_char_two` and `basis_unbiased_fails_char_two`: construct
     `char2 : UnitaryAddChar finField2 starDomainZ3` (`0 ↦ ⟨1, 0⟩`, `1 ↦ ⟨-1, 0⟩`)
     and directly falsify the conclusions of `weil_sum_mul_star` (`4 ≠ 2`) and
     `basis_unbiased` (`qvec 0 1 = qvec 1 0`, `8 ≠ 4`), proving the odd-characteristic
     term `F.two ≠ F.zero` is genuinely load-bearing.
-/

namespace MUB.PrimePowerOddChar

-- ============================================================================
-- Section 1: Core-Only Finite Field, Star Domain, and Unitary Additive Character
-- ============================================================================

structure FinField (F : Type) where
  decEq : DecidableEq F
  elems : List F
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : F, x ∈ elems
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FinField

variable {FT : Type} (F : FinField FT)

def card : Nat := F.elems.length
def sub (a b : FT) : FT := F.add a (F.neg b)
def two : FT := F.add F.one F.one
def sq (x : FT) : FT := F.mul x x

theorem add_zero (a : FT) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_neg_cancel (a : FT) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

theorem mul_one (a : FT) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (a b c : FT) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : FT) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.mul_add, F.zero_add]
  have h1 := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1
  exact h1

theorem zero_mul (a : FT) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_mul (a b : FT) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have hsum : F.add (F.mul (F.neg a) b) (F.mul a b) = F.zero := by
    rw [← add_mul, F.neg_add_cancel, zero_mul]
  have h1 := congrArg (fun x => F.add x (F.neg (F.mul a b))) hsum
  rw [F.add_assoc, add_neg_cancel, add_zero, F.zero_add] at h1
  exact h1

theorem mul_neg (a b : FT) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

theorem neg_add (a b : FT) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have hsum : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc (F.neg b), F.add_comm (F.neg b) a,
        F.add_assoc a, F.neg_add_cancel, add_zero, F.neg_add_cancel]
  have h1 := congrArg (fun x => F.add x (F.neg (F.add a b))) hsum
  rw [F.add_assoc, add_neg_cancel, add_zero, F.zero_add] at h1
  exact h1.symm

theorem sub_eq_zero_iff (a b : FT) : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    unfold sub at h1
    rw [F.add_assoc, F.neg_add_cancel, add_zero, F.zero_add] at h1
    exact h1
  · intro h
    subst h
    exact add_neg_cancel F a

theorem inv_mul_cancel (a : FT) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem mul_inv_cancel_left (a b : FT) (ha : a ≠ F.zero) :
    F.mul a (F.mul (F.inv a) b) = b := by
  rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul]

theorem mul_ne_zero {a b : FT} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, inv_mul_cancel F a ha, F.one_mul, mul_zero] at h1
  exact hb h1

theorem quad_diff_identity (a a' b b' x : FT) :
    F.add (F.neg (F.add (F.mul a (F.sq x)) (F.mul b x)))
          (F.add (F.mul a' (F.sq x)) (F.mul b' x)) =
      F.add (F.mul (F.sub a' a) (F.sq x)) (F.mul (F.sub b' b) x) := by
  rw [neg_add, ← neg_mul, ← neg_mul]
  unfold sub
  rw [add_mul, add_mul, F.mul_comm a' (F.sq x), F.mul_comm (F.neg a) (F.sq x),
      F.mul_comm b' x, F.mul_comm (F.neg b) x]
  rw [F.mul_comm (F.sq x) a', F.mul_comm (F.sq x) (F.neg a),
      F.mul_comm x b', F.mul_comm x (F.neg b)]
  let A := F.mul (F.neg a) (F.sq x)
  let B := F.mul (F.neg b) x
  let C := F.mul a' (F.sq x)
  let D := F.mul b' x
  change F.add (F.add A B) (F.add C D) = F.add (F.add C A) (F.add D B)
  rw [F.add_assoc A B, F.add_comm B (F.add C D), F.add_assoc C D B,
      ← F.add_assoc A C (F.add D B), F.add_comm A C]

theorem quad_shift_identity (c d y t : FT) :
    F.add (F.add (F.mul c (F.sq (F.add y t))) (F.mul d (F.add y t)))
          (F.neg (F.add (F.mul c (F.sq y)) (F.mul d y))) =
      F.add (F.add (F.mul c (F.sq t)) (F.mul d t))
            (F.mul (F.mul (F.mul F.two c) t) y) := by
  have hsq : F.sq (F.add y t) = F.add (F.sq y) (F.add (F.sq t) (F.mul (F.mul F.two t) y)) := by
    unfold sq two
    rw [add_mul, F.mul_add, F.mul_add, add_mul, F.one_mul, add_mul]
    rw [F.mul_comm y t]
    let Y2 := F.mul y y
    let TY := F.mul t y
    let T2 := F.mul t t
    change F.add (F.add Y2 TY) (F.add TY T2) = F.add Y2 (F.add T2 (F.add TY TY))
    rw [F.add_assoc Y2 TY, F.add_comm TY T2, ← F.add_assoc TY T2 TY,
        F.add_comm TY T2, F.add_assoc T2 TY TY]
  rw [hsq, F.mul_add, F.mul_add, F.mul_add]
  have hmid : F.mul c (F.mul (F.mul F.two t) y) = F.mul (F.mul (F.mul F.two c) t) y := by
    rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm c F.two]
  rw [hmid]
  let P := F.mul c (F.sq y)
  let Q := F.mul c (F.sq t)
  let M := F.mul (F.mul (F.mul F.two c) t) y
  let U := F.mul d y
  let V := F.mul d t
  change F.add (F.add (F.add P (F.add Q M)) (F.add U V)) (F.neg (F.add P U)) =
    F.add (F.add Q V) M
  have hre : F.add (F.add P (F.add Q M)) (F.add U V) =
      F.add (F.add P U) (F.add (F.add Q V) M) := by
    rw [F.add_assoc P (F.add Q M), F.add_assoc P U]
    apply congrArg (F.add P)
    rw [F.add_assoc Q M, F.add_comm M (F.add U V), ← F.add_assoc Q (F.add U V) M,
        ← F.add_assoc Q U V, F.add_comm Q U, F.add_assoc U Q V, F.add_assoc U (F.add Q V) M]
  rw [hre, F.add_comm (F.add P U), F.add_assoc, add_neg_cancel, add_zero]

end FinField

structure StarDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  star : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star a) (star b)
  star_star : ∀ a, star (star a) = a
  star_zero : star zero = zero
  star_one : star one = one

namespace StarDomain

variable {RT : Type} (R : StarDomain RT)

def sub (a b : RT) : RT := R.add a (R.neg b)

def ofNat : Nat → RT
  | 0 => R.zero
  | n + 1 => R.add (ofNat n) R.one

theorem add_zero (a : RT) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]
theorem add_neg_cancel (a : RT) : R.add a (R.neg a) = R.zero := by rw [R.add_comm, R.neg_add_cancel]
theorem mul_one (a : RT) : R.mul a R.one = a := by rw [R.mul_comm, R.one_mul]

theorem add_mul (a b c : RT) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero (a : RT) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.mul_add, R.zero_add]
  have h1 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
  exact h1

theorem zero_mul (a : RT) : R.mul R.zero a = R.zero := by rw [R.mul_comm, mul_zero]

theorem neg_mul (a b : RT) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have hsum : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← add_mul, R.neg_add_cancel, zero_mul]
  have h1 := congrArg (fun x => R.add x (R.neg (R.mul a b))) hsum
  rw [R.add_assoc, add_neg_cancel, add_zero, R.zero_add] at h1
  exact h1

theorem sub_mul (a b c : RT) : R.mul (R.sub a b) c = R.sub (R.mul a c) (R.mul b c) := by
  unfold sub
  rw [add_mul, neg_mul]

theorem sub_eq_zero_iff (a b : RT) : R.sub a b = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => R.add x b) h
    unfold sub at h1
    rw [R.add_assoc, R.neg_add_cancel, add_zero, R.zero_add] at h1
    exact h1
  · intro h; subst h; exact add_neg_cancel R a

theorem one_ne_zero : R.one ≠ R.zero := Ne.symm R.zero_ne_one

end StarDomain

/-! ### Finite summation over `FinField` via `List.Perm` -/

def sumList {RT : Type} (R : StarDomain RT) : List RT → RT
  | [] => R.zero
  | x :: xs => R.add x (sumList R xs)

theorem sumList_perm {RT : Type} (R : StarDomain RT) {l₁ l₂ : List RT}
    (h : l₁.Perm l₂) : sumList R l₁ = sumList R l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumList, ih]
  | swap x y l =>
    simp only [sumList]
    rw [← R.add_assoc, R.add_comm y x, R.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_of_nodup_iff {α : Type} :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, hiff => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have : y ∈ ([] : List α) := (hiff y).mpr (by simp)
      cases this
  | a :: as, l₂, hnd1, hnd2, hiff => by
    have ha_mem : a ∈ l₂ := (hiff a).mp (by simp)
    rcases List.mem_iff_append.mp ha_mem with ⟨s, t, rfl⟩
    have hmid : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    have hnd_a : (a :: (s ++ t)).Nodup := (List.Perm.nodup_iff hmid).mp hnd2
    have ha_not_as : a ∉ as := (List.nodup_cons.mp hnd1).1
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_not_st : a ∉ s ++ t := (List.nodup_cons.mp hnd_a).1
    have hnd_st : (s ++ t).Nodup := (List.nodup_cons.mp hnd_a).2
    have hiff' : ∀ x, x ∈ as ↔ x ∈ s ++ t := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => ha_not_as (heq ▸ hx)
        have hmem : x ∈ s ++ a :: t := (hiff x).mp (List.mem_cons_of_mem a hx)
        have hmem' : x ∈ a :: (s ++ t) := (List.Perm.mem_iff hmid).mp hmem
        exact (List.mem_cons.mp hmem').resolve_left hne
      · intro hx
        have hne : x ≠ a := fun heq => ha_not_st (heq ▸ hx)
        have hmem : x ∈ s ++ a :: t :=
          (List.Perm.mem_iff hmid).mpr (List.mem_cons_of_mem a hx)
        have hmem' : x ∈ a :: as := (hiff x).mpr hmem
        exact (List.mem_cons.mp hmem').resolve_left hne
    have ih := perm_of_nodup_iff as (s ++ t) hnd_as hnd_st hiff'
    exact (List.Perm.cons a ih).trans hmid.symm

def sumF {FT RT : Type} (F : FinField FT) (R : StarDomain RT) (f : FT → RT) : RT :=
  sumList R (F.elems.map f)

theorem sumF_congr {FT RT : Type} (F : FinField FT) (R : StarDomain RT) {f g : FT → RT}
    (h : ∀ x, f x = g x) : sumF F R f = sumF F R g := by
  unfold sumF
  have hf : f = g := funext h
  rw [hf]

theorem sumF_perm {FT RT : Type} (F : FinField FT) (R : StarDomain RT)
    (g gInv : FT → FT) (hl : ∀ x, gInv (g x) = x) (hr : ∀ x, g (gInv x) = x)
    (f : FT → RT) :
    sumF F R (fun x => f (g x)) = sumF F R f := by
  have hinj : ∀ a b, g a = g b → a = b := fun a b hab => by
    have := congrArg gInv hab; simpa [hl] using this
  have hnd : (F.elems.map g).Nodup :=
    List.Pairwise.map g (fun a b hne hEq => hne (hinj a b hEq)) F.elems_nodup
  have hiff : ∀ x, x ∈ F.elems.map g ↔ x ∈ F.elems := by
    intro x
    constructor
    · intro _; exact F.elems_complete x
    · intro _
      exact List.mem_map.mpr ⟨gInv x, F.elems_complete (gInv x), hr x⟩
  have hperm : (F.elems.map g).Perm F.elems :=
    perm_of_nodup_iff (F.elems.map g) F.elems hnd F.elems_nodup hiff
  unfold sumF
  have hcomp : F.elems.map (fun x => f (g x)) = (F.elems.map g).map f := by
    change F.elems.map (f ∘ g) = (F.elems.map g).map f
    exact (List.map_map).symm
  rw [hcomp]
  exact sumList_perm R (hperm.map f)

theorem sumF_addLeft {FT RT : Type} (F : FinField FT) (R : StarDomain RT)
    (y : FT) (f : FT → RT) :
    sumF F R (fun x => f (F.add y x)) = sumF F R f :=
  sumF_perm F R (fun x => F.add y x) (fun x => F.add (F.neg y) x)
    (fun x => by rw [← F.add_assoc, F.neg_add_cancel, F.zero_add])
    (fun x => by rw [← F.add_assoc, F.add_neg_cancel, F.zero_add])
    f

private theorem sumList_add {α RT : Type} (R : StarDomain RT) :
    ∀ (l : List α) (f g : α → RT),
      sumList R (l.map fun x => R.add (f x) (g x)) =
        R.add (sumList R (l.map f)) (sumList R (l.map g))
  | [], _, _ => by simp [sumList, R.zero_add]
  | a :: as, f, g => by
    simp only [List.map_cons, sumList]
    rw [sumList_add R as f g]
    let X := f a
    let Y := g a
    let S := sumList R (as.map f)
    let T := sumList R (as.map g)
    change R.add (R.add X Y) (R.add S T) = R.add (R.add X S) (R.add Y T)
    rw [R.add_assoc X Y, R.add_assoc X S]
    apply congrArg (R.add X)
    rw [← R.add_assoc Y S T, R.add_comm Y S, R.add_assoc S Y T]

private theorem sumList_zero {α RT : Type} (R : StarDomain RT) :
    ∀ (l : List α), sumList R (l.map fun _ => R.zero) = R.zero
  | [] => rfl
  | _ :: as => by simp only [List.map_cons, sumList, sumList_zero R as, R.zero_add]

private theorem sumList_comm {α β RT : Type} (R : StarDomain RT) :
    ∀ (l₁ : List α) (l₂ : List β) (f : α → β → RT),
      sumList R (l₁.map fun a => sumList R (l₂.map fun b => f a b)) =
        sumList R (l₂.map fun b => sumList R (l₁.map fun a => f a b))
  | [], l₂, _ => by
    simp only [List.map_nil, sumList]
    exact (sumList_zero R l₂).symm
  | a :: as, l₂, f => by
    simp only [List.map_cons, sumList]
    rw [sumList_comm R as l₂ f, ← sumList_add R l₂]

theorem sumF_comm {FT RT : Type} (F : FinField FT) (R : StarDomain RT) (f : FT → FT → RT) :
    sumF F R (fun x => sumF F R (fun y => f x y)) =
      sumF F R (fun y => sumF F R (fun x => f x y)) :=
  sumList_comm R F.elems F.elems f

private theorem sumList_mul_left {RT : Type} (R : StarDomain RT) (c : RT) :
    ∀ (l : List RT), R.mul c (sumList R l) = sumList R (l.map (R.mul c))
  | [] => R.mul_zero c
  | a :: as => by
    simp only [List.map_cons, sumList, R.mul_add, sumList_mul_left R c as]

theorem sumF_mul_left {FT RT : Type} (F : FinField FT) (R : StarDomain RT)
    (c : RT) (f : FT → RT) :
    R.mul c (sumF F R f) = sumF F R (fun x => R.mul c (f x)) := by
  unfold sumF
  rw [sumList_mul_left R c, List.map_map]
  rfl

theorem sumF_mul_right {FT RT : Type} (F : FinField FT) (R : StarDomain RT)
    (f : FT → RT) (c : RT) :
    R.mul (sumF F R f) c = sumF F R (fun x => R.mul (f x) c) := by
  rw [R.mul_comm, sumF_mul_left]
  exact sumF_congr F R (fun x => R.mul_comm c (f x))

private theorem star_sumList {RT : Type} (R : StarDomain RT) :
    ∀ (l : List RT), R.star (sumList R l) = sumList R (l.map R.star)
  | [] => R.star_zero
  | a :: as => by simp only [List.map_cons, sumList, R.star_add, star_sumList R as]

theorem star_sumF {FT RT : Type} (F : FinField FT) (R : StarDomain RT) (f : FT → RT) :
    R.star (sumF F R f) = sumF F R (fun x => R.star (f x)) := by
  unfold sumF
  rw [star_sumList R, List.map_map]
  rfl

private theorem sumList_const_one {α RT : Type} (R : StarDomain RT) :
    ∀ (l : List α), sumList R (l.map fun _ => R.one) = R.ofNat l.length
  | [] => rfl
  | _ :: as => by
    simp only [List.map_cons, List.length_cons, sumList, StarDomain.ofNat,
      sumList_const_one R as, R.add_comm R.one]

theorem sumF_const_one {FT RT : Type} (F : FinField FT) (R : StarDomain RT) :
    sumF F R (fun _ => R.one) = R.ofNat F.card :=
  sumList_const_one R F.elems

private theorem sumList_single {α RT : Type} (R : StarDomain RT) (y : α) (f : α → RT) :
    ∀ (l : List α), l.Nodup → y ∈ l → (∀ x, x ≠ y → f x = R.zero) →
      sumList R (l.map f) = f y
  | [], _, hmem, _ => by cases hmem
  | a :: as, hnd, hmem, hzero => by
    simp only [List.map_cons, sumList]
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hmem_as
    · have hrest : sumList R (as.map f) = R.zero := by
        have hmap : as.map f = as.map (fun _ => R.zero) := by
          apply List.map_congr_left
          intro x hx
          exact hzero x (fun heq => ha_not (heq ▸ hx))
        rw [hmap, sumList_zero R as]
      rw [hrest, R.add_zero]
    · have hne : a ≠ y := fun heq => ha_not (heq ▸ hmem_as)
      rw [hzero a hne, R.zero_add]
      exact sumList_single R y f as hnd_as hmem_as hzero

theorem sumF_single {FT RT : Type} (F : FinField FT) (R : StarDomain RT)
    (y : FT) (f : FT → RT) (h : ∀ x, x ≠ y → f x = R.zero) :
    sumF F R f = f y :=
  sumList_single R y f F.elems F.elems_nodup (F.elems_complete y) h

/-- Nontrivial unitary additive character `ψ : F → R`. -/
structure UnitaryAddChar {FT RT : Type} (F : FinField FT) (R : StarDomain RT) where
  toFun : FT → RT
  map_zero : toFun F.zero = R.one
  map_add : ∀ a b, toFun (F.add a b) = R.mul (toFun a) (toFun b)
  map_neg_eq_star : ∀ a, R.star (toFun a) = toFun (F.neg a)
  nontrivial : ∃ b, toFun b ≠ R.one

-- ============================================================================
-- Section 2: General Odd-Characteristic Weil-Sum & Complete `q + 1` MUB Family
-- ============================================================================

section MUBConstruction

variable {FT RT : Type} (F : FinField FT) (R : StarDomain RT)

def pair (u v : FT → RT) : RT :=
  sumF F R (fun x => R.mul (R.star (u x)) (v x))

def stdvec (y : FT) : FT → RT :=
  letI := F.decEq
  fun x => if x = y then R.one else R.zero

def qvec (ψ : UnitaryAddChar F R) (a b : FT) : FT → RT :=
  fun x => ψ.toFun (F.add (F.mul a (F.sq x)) (F.mul b x))

def basisVec (ψ : UnitaryAddChar F R) : Option FT → FT → (FT → RT)
  | none, y => stdvec F R y
  | some a, b => qvec F R ψ a b

def basisNorm : Option FT → RT
  | none => R.one
  | some _ => R.ofNat F.card

theorem sum_mulShift_eq_zero (ψ : UnitaryAddChar F R) {c : FT} (hc : c ≠ F.zero) :
    sumF F R (fun x => ψ.toFun (F.mul c x)) = R.zero := by
  obtain ⟨b, hb⟩ := ψ.nontrivial
  have h1 : sumF F R (fun x => ψ.toFun (F.mul c (F.add (F.mul (F.inv c) b) x))) =
      sumF F R (fun x => ψ.toFun (F.mul c x)) :=
    sumF_addLeft F R (F.mul (F.inv c) b) (fun x => ψ.toFun (F.mul c x))
  have h2 : ∀ x, ψ.toFun (F.mul c (F.add (F.mul (F.inv c) b) x)) =
      R.mul (ψ.toFun b) (ψ.toFun (F.mul c x)) := by
    intro x
    rw [F.mul_add, F.mul_inv_cancel_left c b hc, ψ.map_add]
  rw [sumF_congr F R h2, ← sumF_mul_left] at h1
  have h3 : R.mul (R.sub (ψ.toFun b) R.one) (sumF F R (fun x => ψ.toFun (F.mul c x))) = R.zero := by
    rw [R.sub_mul, R.one_mul, h1]
    exact R.add_neg_cancel _
  rcases R.mul_eq_zero _ _ h3 with hne | hz
  · exact absurd ((R.sub_eq_zero_iff _ _).mp hne) hb
  · exact hz

theorem sum_mulShift (ψ : UnitaryAddChar F R) (c : FT) :
    letI := F.decEq
    sumF F R (fun x => ψ.toFun (F.mul c x)) = if c = F.zero then R.ofNat F.card else R.zero := by
  letI := F.decEq
  by_cases hc : c = F.zero
  · subst hc
    rw [if_pos rfl]
    have hconst : ∀ x, ψ.toFun (F.mul F.zero x) = R.one := fun x => by
      rw [F.zero_mul, ψ.map_zero]
    rw [sumF_congr F R hconst, sumF_const_one]
  · rw [if_neg hc]
    exact sum_mulShift_eq_zero F R ψ hc

theorem pair_std (y y' : FT) :
    letI := F.decEq
    pair F R (stdvec F R y) (stdvec F R y') = if y = y' then R.one else R.zero := by
  letI := F.decEq
  unfold pair stdvec
  rw [sumF_single F R y _ (fun x hx => by simp [hx, R.star_zero, R.zero_mul])]
  by_cases hy : y = y'
  · simp [hy, R.star_one, R.one_mul]
  · simp [hy, R.star_one, R.one_mul]

theorem pair_qvec_same (ψ : UnitaryAddChar F R) (a b b' : FT) :
    letI := F.decEq
    pair F R (qvec F R ψ a b) (qvec F R ψ a b') =
      if b = b' then R.ofNat F.card else R.zero := by
  letI := F.decEq
  unfold pair qvec
  have hterm : ∀ x, R.mul (R.star (ψ.toFun (F.add (F.mul a (F.sq x)) (F.mul b x))))
      (ψ.toFun (F.add (F.mul a (F.sq x)) (F.mul b' x))) =
      ψ.toFun (F.mul (F.sub b' b) x) := by
    intro x
    rw [ψ.map_neg_eq_star, ← ψ.map_add, F.quad_diff_identity a a b b' x,
        (F.sub_eq_zero_iff a a).mpr rfl, F.zero_mul, F.zero_add]
  rw [sumF_congr F R hterm, sum_mulShift F R ψ (F.sub b' b)]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos rfl, if_pos ((F.sub_eq_zero_iff b b).mpr rfl)]
  · have hne : F.sub b' b ≠ F.zero := fun hz =>
      hb ((F.sub_eq_zero_iff b' b).mp hz).symm
    rw [if_neg hb, if_neg hne]

theorem pair_std_qvec (ψ : UnitaryAddChar F R) (y a b : FT) :
    pair F R (stdvec F R y) (qvec F R ψ a b) =
      ψ.toFun (F.add (F.mul a (F.sq y)) (F.mul b y)) := by
  letI := F.decEq
  unfold pair stdvec qvec
  rw [sumF_single F R y _ (fun x hx => by simp [hx, R.star_zero, R.zero_mul])]
  simp [R.star_one, R.one_mul]

theorem pair_std_qvec_mul_star (ψ : UnitaryAddChar F R) (y a b : FT) :
    R.mul (pair F R (stdvec F R y) (qvec F R ψ a b))
          (R.star (pair F R (stdvec F R y) (qvec F R ψ a b))) = R.one := by
  rw [pair_std_qvec, ψ.map_neg_eq_star, ← ψ.map_add, F.add_neg_cancel, ψ.map_zero]

/-- Core-only odd-characteristic Weil-sum identity: for `F.two ≠ F.zero` and `c ≠ F.zero`,
`(∑ x, ψ (c x^2 + d x)) * star (∑ x, ψ (c x^2 + d x)) = q`. -/
theorem weil_sum_mul_star (ψ : UnitaryAddChar F R)
    (h2 : F.two ≠ F.zero) {c : FT} (hc : c ≠ F.zero) (d : FT) :
    R.mul (sumF F R (fun x => ψ.toFun (F.add (F.mul c (F.sq x)) (F.mul d x))))
          (R.star (sumF F R (fun x => ψ.toFun (F.add (F.mul c (F.sq x)) (F.mul d x))))) =
      R.ofNat F.card := by
  letI := F.decEq
  rw [star_sumF]
  rw [sumF_congr F R (fun y => ψ.map_neg_eq_star (F.add (F.mul c (F.sq y)) (F.mul d y)))]
  rw [sumF_mul_right]
  have hpush :
      sumF F R (fun x =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq x)) (F.mul d x)))
              (sumF F R (fun y => ψ.toFun (F.neg (F.add (F.mul c (F.sq y)) (F.mul d y)))))) =
      sumF F R (fun x => sumF F R (fun y =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq x)) (F.mul d x)))
              (ψ.toFun (F.neg (F.add (F.mul c (F.sq y)) (F.mul d y)))))) :=
    sumF_congr F R (fun x => sumF_mul_left F R _ _)
  rw [hpush, sumF_comm]
  have hre : ∀ y : FT,
      sumF F R (fun x =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq x)) (F.mul d x)))
              (ψ.toFun (F.neg (F.add (F.mul c (F.sq y)) (F.mul d y))))) =
      sumF F R (fun t =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq t)) (F.mul d t)))
              (ψ.toFun (F.mul (F.mul (F.mul F.two c) t) y))) := by
    intro y
    rw [← sumF_addLeft F R y]
    refine sumF_congr F R (fun t => ?_)
    rw [← ψ.map_add, ← ψ.map_add, F.quad_shift_identity c d y t]
  rw [sumF_congr F R hre, sumF_comm]
  have hpull :
      sumF F R (fun t => sumF F R (fun y =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq t)) (F.mul d t)))
              (ψ.toFun (F.mul (F.mul (F.mul F.two c) t) y)))) =
      sumF F R (fun t =>
        R.mul (ψ.toFun (F.add (F.mul c (F.sq t)) (F.mul d t)))
              (sumF F R (fun y => ψ.toFun (F.mul (F.mul (F.mul F.two c) t) y)))) :=
    sumF_congr F R (fun t => (sumF_mul_left F R _ _).symm)
  rw [hpull]
  have hin : ∀ t : FT,
      sumF F R (fun y => ψ.toFun (F.mul (F.mul (F.mul F.two c) t) y)) =
        if t = F.zero then R.ofNat F.card else R.zero := by
    intro t
    rw [sum_mulShift F R ψ (F.mul (F.mul F.two c) t)]
    by_cases ht : t = F.zero
    · subst ht
      rw [if_pos rfl, if_pos (F.mul_zero _)]
    · have hne : F.mul (F.mul F.two c) t ≠ F.zero := F.mul_ne_zero (F.mul_ne_zero h2 hc) ht
      rw [if_neg ht, if_neg hne]
  rw [sumF_congr F R (fun t => by rw [hin t])]
  rw [sumF_single F R F.zero _ (fun t ht => by rw [if_neg ht, R.mul_zero])]
  rw [if_pos rfl]
  have hz : F.add (F.mul c (F.sq F.zero)) (F.mul d F.zero) = F.zero := by
    unfold FinField.sq
    rw [F.mul_zero, F.mul_zero, F.mul_zero, F.zero_add]
  rw [hz, ψ.map_zero, R.one_mul]

theorem pair_qvec_cross_mul_star (ψ : UnitaryAddChar F R)
    (h2 : F.two ≠ F.zero) {a a' : FT} (ha : a ≠ a') (b b' : FT) :
    R.mul (pair F R (qvec F R ψ a b) (qvec F R ψ a' b'))
          (R.star (pair F R (qvec F R ψ a b) (qvec F R ψ a' b'))) = R.ofNat F.card := by
  have h : pair F R (qvec F R ψ a b) (qvec F R ψ a' b') =
      sumF F R (fun x => ψ.toFun (F.add (F.mul (F.sub a' a) (F.sq x)) (F.mul (F.sub b' b) x))) := by
    unfold pair qvec
    refine sumF_congr F R (fun x => ?_)
    rw [ψ.map_neg_eq_star, ← ψ.map_add, F.quad_diff_identity a a' b b' x]
  rw [h]
  have hsub : F.sub a' a ≠ F.zero := fun hz => ha ((F.sub_eq_zero_iff a' a).mp hz).symm
  exact weil_sum_mul_star F R ψ h2 hsub (F.sub b' b)

theorem basis_orthogonal (ψ : UnitaryAddChar F R) (i : Option FT) (u v : FT) :
    letI := F.decEq
    pair F R (basisVec F R ψ i u) (basisVec F R ψ i v) =
      if u = v then basisNorm F R i else R.zero := by
  cases i with
  | none => exact pair_std F R u v
  | some a => exact pair_qvec_same F R ψ a u v

theorem basis_unbiased (ψ : UnitaryAddChar F R) (h2 : F.two ≠ F.zero)
    {i j : Option FT} (hij : i ≠ j) (u v : FT) :
    R.mul (R.mul (pair F R (basisVec F R ψ i u) (basisVec F R ψ j v))
                 (R.star (pair F R (basisVec F R ψ i u) (basisVec F R ψ j v))))
          (R.ofNat F.card) =
      R.mul (pair F R (basisVec F R ψ i u) (basisVec F R ψ i u))
            (pair F R (basisVec F R ψ j v) (basisVec F R ψ j v)) := by
  letI := F.decEq
  rw [basis_orthogonal F R ψ i u u, basis_orthogonal F R ψ j v v, if_pos rfl, if_pos rfl]
  cases i with
  | none =>
    cases j with
    | none => exact absurd rfl hij
    | some a =>
      simp only [basisVec, basisNorm]
      rw [pair_std_qvec_mul_star F R ψ u a v, R.one_mul]
  | some a =>
    cases j with
    | none =>
      simp only [basisVec, basisNorm]
      have hswap : pair F R (qvec F R ψ a u) (stdvec F R v) =
          R.star (pair F R (stdvec F R v) (qvec F R ψ a u)) := by
        unfold pair
        rw [star_sumF]
        refine sumF_congr F R (fun x => ?_)
        rw [R.star_mul, R.star_star, R.mul_comm]
      rw [hswap, R.star_star, R.mul_comm (R.star _), pair_std_qvec_mul_star F R ψ v a u,
          R.one_mul, R.mul_one]
    | some a' =>
      have haa : a ≠ a' := fun h => hij (by rw [h])
      simp only [basisVec, basisNorm]
      rw [pair_qvec_cross_mul_star F R ψ h2 haa u v]

/-- Packaged complete `q + 1` MUB family theorem in odd characteristic. -/
theorem mub_family (ψ : UnitaryAddChar F R) (h2 : F.two ≠ F.zero)
    (hq : R.ofNat F.card ≠ R.zero) :
    letI := F.decEq
    (∀ i : Option FT, ∀ u v : FT,
        pair F R (basisVec F R ψ i u) (basisVec F R ψ i v) =
          if u = v then basisNorm F R i else R.zero) ∧
    (∀ i : Option FT, basisNorm F R i ≠ R.zero) ∧
    (∀ i j : Option FT, i ≠ j → ∀ u v : FT,
        R.mul (R.mul (pair F R (basisVec F R ψ i u) (basisVec F R ψ j v))
                     (R.star (pair F R (basisVec F R ψ i u) (basisVec F R ψ j v))))
              (R.ofNat F.card) =
          R.mul (pair F R (basisVec F R ψ i u) (basisVec F R ψ i u))
                (pair F R (basisVec F R ψ j v) (basisVec F R ψ j v))) := by
  refine ⟨basis_orthogonal F R ψ, ?_, fun i j hij u v => basis_unbiased F R ψ h2 hij u v⟩
  intro i
  cases i with
  | none => exact R.one_ne_zero
  | some _ => exact hq

/-- Explicit enumeration of the `q + 1` basis indices `Option FT`. -/
def basisIndices : List (Option FT) := none :: F.elems.map some

theorem card_bases :
    (basisIndices F).length = F.card + 1 ∧
    (basisIndices F).Nodup ∧
    (∀ i : Option FT, i ∈ basisIndices F) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [basisIndices, FinField.card]
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨_, _, hnone⟩
      cases hnone
    · exact List.Pairwise.map some (fun _ _ hne hEq => hne (Option.some.inj hEq)) F.elems_nodup
  · intro i
    cases i with
    | none => simp [basisIndices]
    | some a =>
      exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨a, F.elems_complete a, rfl⟩)

end MUBConstruction

-- ============================================================================
-- Section 3: Non-Vacuous Concrete Witnesses (`d = 3` over `Z[ω]`, `d = 5` over `Z[ζ_5]`)
--            & Odd-Characteristic Negative Control (`Fin 2`)
-- ============================================================================

/-- Finite field `GF(3)` on `Fin 3`. -/
def finField3 : FinField (Fin 3) where
  decEq := inferInstance
  elems := [0, 1, 2]
  elems_nodup := by decide
  elems_complete := by decide
  zero := 0
  one := 1
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Eisenstein integer ring `Z[ω]` with `ω^2 + ω + 1 = 0`. -/
structure Z3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Z3

def zero : Z3 := ⟨0, 0⟩
def one : Z3 := ⟨1, 0⟩
def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z3) : Z3 := ⟨-x.a, -x.b⟩
def mul (x y : Z3) : Z3 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def star (x : Z3) : Z3 := ⟨x.a - x.b, -x.b⟩
def normSq (x : Z3) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem normSq_mul (x y : Z3) : normSq (mul x y) = normSq x * normSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [normSq, mul]
  grind

theorem four_mul_normSq (x : Z3) :
    4 * normSq x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b) := by
  rcases x with ⟨a, b⟩
  simp only [normSq]
  grind

private theorem int_sq_nonneg (n : Int) : 0 ≤ n * n := by
  rcases Int.le_total 0 n with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -n := by omega
    have hm := Int.mul_nonneg h' h'
    have heq : (-n) * (-n) = n * n := by grind
    omega

theorem eq_zero_of_normSq_zero (x : Z3) (h : normSq x = 0) : x = zero := by
  have h4 := four_mul_normSq x
  rw [h] at h4
  have hsq1 : 0 ≤ (2 * x.a - x.b) * (2 * x.a - x.b) := int_sq_nonneg _
  have hsq2 : 0 ≤ x.b * x.b := int_sq_nonneg _
  have hb2 : x.b * x.b = 0 := by omega
  have hb : x.b = 0 := by
    rcases Int.mul_eq_zero.mp hb2 with h0 | h0 <;> exact h0
  have ha2 : (2 * x.a - x.b) * (2 * x.a - x.b) = 0 := by omega
  have ha0 : 2 * x.a - x.b = 0 := by
    rcases Int.mul_eq_zero.mp ha2 with h0 | h0 <;> exact h0
  have ha : x.a = 0 := by omega
  rcases x with ⟨a, b⟩
  simp only [zero, Z3.mk.injEq]
  exact ⟨ha, hb⟩

theorem mul_eq_zero (x y : Z3) (h : mul x y = zero) : x = zero ∨ y = zero := by
  have hn : normSq x * normSq y = 0 := by
    rw [← normSq_mul, h]
    rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact Or.inl (eq_zero_of_normSq_zero x hx)
  · exact Or.inr (eq_zero_of_normSq_zero y hy)

end Z3

/-- Concrete integral `StarDomain` instance on `Z[ω]`. -/
def starDomainZ3 : StarDomain Z3 where
  zero := Z3.zero
  one := Z3.one
  add := Z3.add
  neg := Z3.neg
  mul := Z3.mul
  star := Z3.star
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [Z3.add, Z3.mk.injEq]; constructor <;> omega
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [Z3.add, Z3.mk.injEq]; constructor <;> omega
  zero_add := fun ⟨a1, b1⟩ => by simp [Z3.add, Z3.zero]
  neg_add_cancel := fun ⟨a1, b1⟩ => by
    simp only [Z3.add, Z3.neg, Z3.zero, Z3.mk.injEq]; constructor <;> omega
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [Z3.mul, Z3.mk.injEq]; constructor <;> grind
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [Z3.mul, Z3.mk.injEq]; constructor <;> grind
  one_mul := fun ⟨a1, b1⟩ => by simp [Z3.mul, Z3.one]
  mul_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    simp only [Z3.mul, Z3.add, Z3.mk.injEq]; constructor <;> grind
  zero_ne_one := by decide
  mul_eq_zero := Z3.mul_eq_zero
  star_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [Z3.star, Z3.add, Z3.mk.injEq]; constructor <;> omega
  star_mul := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    simp only [Z3.star, Z3.mul, Z3.mk.injEq]; constructor <;> grind
  star_star := fun ⟨a1, b1⟩ => by
    simp only [Z3.star, Z3.mk.injEq]; constructor <;> omega
  star_zero := rfl
  star_one := rfl

/-- Concrete unitary additive character `GF(3) → Z[ω]`. -/
def char3 : UnitaryAddChar finField3 starDomainZ3 where
  toFun
    | 0 => ⟨1, 0⟩
    | 1 => ⟨0, 1⟩
    | 2 => ⟨-1, -1⟩
  map_zero := rfl
  map_add := by decide
  map_neg_eq_star := by decide
  nontrivial := ⟨1, by decide⟩

/-- Non-vacuous concrete discharge of `mub_family` in `d = 3` (`4` complete MUBs over `Z[ω]`). -/
theorem mub_family_d3 :
    (∀ i : Option (Fin 3), ∀ u v : Fin 3,
        pair finField3 starDomainZ3 (basisVec finField3 starDomainZ3 char3 i u)
          (basisVec finField3 starDomainZ3 char3 i v) =
          if u = v then basisNorm finField3 starDomainZ3 i else Z3.zero) ∧
    (∀ i : Option (Fin 3), basisNorm finField3 starDomainZ3 i ≠ Z3.zero) ∧
    (∀ i j : Option (Fin 3), i ≠ j → ∀ u v : Fin 3,
        Z3.mul (Z3.mul (pair finField3 starDomainZ3 (basisVec finField3 starDomainZ3 char3 i u)
                         (basisVec finField3 starDomainZ3 char3 j v))
                       (Z3.star (pair finField3 starDomainZ3 (basisVec finField3 starDomainZ3 char3 i u)
                         (basisVec finField3 starDomainZ3 char3 j v))))
               (starDomainZ3.ofNat finField3.card) =
          Z3.mul (pair finField3 starDomainZ3 (basisVec finField3 starDomainZ3 char3 i u)
                   (basisVec finField3 starDomainZ3 char3 i u))
                 (pair finField3 starDomainZ3 (basisVec finField3 starDomainZ3 char3 j v)
                   (basisVec finField3 starDomainZ3 char3 j v))) ∧
    (basisIndices finField3).length = 4 := by
  have hfam := mub_family finField3 starDomainZ3 char3 (by decide) (by decide)
  exact ⟨hfam.1, hfam.2.1, hfam.2.2, (card_bases finField3).1⟩

/-! ### Concrete `d = 5` complete 6-MUB verification over `Z[zeta_5]` -/

/-- Element `c0 + c1*ζ + c2*ζ^2 + c3*ζ^3` of `Z[zeta_5]` (`1 + ζ + ζ^2 + ζ^3 + ζ^4 = 0`). -/
structure Z5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0, 0, 0⟩
def one : Z5 := ⟨1, 0, 0, 0⟩
def five : Z5 := ⟨5, 0, 0, 0⟩

def add (x y : Z5) : Z5 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def mul (x y : Z5) : Z5 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p4 + p5, p1 - p4 + p6, p2 - p4, p3 - p4⟩

def conj (x : Z5) : Z5 :=
  ⟨x.c0 - x.c1, -x.c1, x.c3 - x.c1, x.c2 - x.c1⟩

def zetaPow (k : Nat) : Z5 :=
  match k % 5 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

def vecD5 (i : Fin 6) (b x : Fin 5) : Z5 :=
  if i.val = 0 then
    if x = b then one else zero
  else
    let a := i.val - 1
    zetaPow ((a * x.val * x.val + b.val * x.val) % 5)

def ipD5 (i j : Fin 6) (u v : Fin 5) : Z5 :=
  (List.finRange 5).foldl
    (fun acc x => add acc (mul (conj (vecD5 i u x)) (vecD5 j v x)))
    zero

end Z5

set_option maxHeartbeats 800000 in
/-- Complete concrete `d = 5` 6-MUB family verification over `Z[zeta_5]`:
every basis is orthogonal with norm `1` (standard) or `5` (quadratic phase),
and all `6 * 5 = 30` ordered distinct basis pairs satisfy
`|⟨u, v⟩|^2 * 5 = ‖u‖^2 * ‖v‖^2`. -/
theorem mub_family_d5_concrete :
    (∀ i : Fin 6, ∀ u v : Fin 5,
      Z5.ipD5 i i u v =
        if u = v then (if i.val = 0 then Z5.one else Z5.five) else Z5.zero) ∧
    (∀ i j : Fin 6, i ≠ j → ∀ u v : Fin 5,
      Z5.mul (Z5.mul (Z5.ipD5 i j u v) (Z5.conj (Z5.ipD5 i j u v))) Z5.five =
        Z5.mul (Z5.ipD5 i i u u) (Z5.ipD5 j j v v)) := by
  decide

/-! ### Negative control: characteristic 2 fails `two ≠ zero` -/

def finField2 : FinField (Fin 2) where
  decEq := inferInstance
  elems := [0, 1]
  elems_nodup := by decide
  elems_complete := by decide
  zero := 0
  one := 1
  add := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg := fun a => a
  mul := fun a b => ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Hypothesis negative control: in `GF(2)`, `1 + 1 = 0`, so `finField2` fails
the odd-characteristic hypothesis `F.two ≠ F.zero` of `weil_sum_mul_star` and
`basis_unbiased`. See `weil_sum_fails_char_two` and `basis_unbiased_fails_char_two`
below for direct falsification of their conclusions. -/
theorem char_two_fails_two_ne_zero :
    finField2.two = finField2.zero ∧ ¬ (finField2.two ≠ finField2.zero) := by
  decide

/-- Concrete unitary additive character `GF(2) → Z[ω]` (`0 ↦ 1`, `1 ↦ -1`),
satisfying every `UnitaryAddChar` law while `finField2` has characteristic 2. -/
def char2 : UnitaryAddChar finField2 starDomainZ3 where
  toFun
    | 0 => ⟨1, 0⟩
    | 1 => ⟨-1, 0⟩
  map_zero := rfl
  map_add := by decide
  map_neg_eq_star := by decide
  nontrivial := ⟨1, by decide⟩

/-- Conclusion-falsification countermodel for `weil_sum_mul_star` in characteristic 2:
with `c = 1 ≠ 0` and `d = 1` in `GF(2)`, `c x^2 + d x = 0` for all `x ∈ GF(2)`, so
the Weil sum `s = ⟨2, 0⟩` satisfies `s * star s = ⟨4, 0⟩ ≠ ⟨2, 0⟩ = ofNat 2`. -/
theorem weil_sum_fails_char_two :
    let c : Fin 2 := 1
    let d : Fin 2 := 1
    let s := sumF finField2 starDomainZ3 (fun x =>
      char2.toFun (finField2.add (finField2.mul c (finField2.sq x)) (finField2.mul d x)))
    c ≠ finField2.zero ∧
    starDomainZ3.mul s (starDomainZ3.star s) = ⟨4, 0⟩ ∧
    starDomainZ3.ofNat finField2.card = ⟨2, 0⟩ ∧
    starDomainZ3.mul s (starDomainZ3.star s) ≠ starDomainZ3.ofNat finField2.card := by
  decide

/-- Conclusion-falsification countermodel for `basis_unbiased` and `mub_family` in
characteristic 2: for distinct slopes `a = 0 ≠ 1 = a'` and shifts `b = 1, b' = 0`,
`qvec finField2 starDomainZ3 char2 0 1 = qvec finField2 starDomainZ3 char2 1 0`
(collapsing distinct-slope vectors because `x^2 = x` in `GF(2)`), and the scaled
inner-product squared modulus is `⟨8, 0⟩ ≠ ⟨4, 0⟩ = norm * norm`, even though
`starDomainZ3.ofNat finField2.card ≠ 0`. -/
theorem basis_unbiased_fails_char_two :
    let i : Option (Fin 2) := some 0
    let j : Option (Fin 2) := some 1
    let u : Fin 2 := 1
    let v : Fin 2 := 0
    let p := pair finField2 starDomainZ3
      (basisVec finField2 starDomainZ3 char2 i u)
      (basisVec finField2 starDomainZ3 char2 j v)
    let n1 := pair finField2 starDomainZ3
      (basisVec finField2 starDomainZ3 char2 i u)
      (basisVec finField2 starDomainZ3 char2 i u)
    let n2 := pair finField2 starDomainZ3
      (basisVec finField2 starDomainZ3 char2 j v)
      (basisVec finField2 starDomainZ3 char2 j v)
    i ≠ j ∧
    starDomainZ3.ofNat finField2.card ≠ starDomainZ3.zero ∧
    qvec finField2 starDomainZ3 char2 0 1 = qvec finField2 starDomainZ3 char2 1 0 ∧
    starDomainZ3.mul (starDomainZ3.mul p (starDomainZ3.star p))
      (starDomainZ3.ofNat finField2.card) = ⟨8, 0⟩ ∧
    starDomainZ3.mul n1 n2 = ⟨4, 0⟩ ∧
    starDomainZ3.mul (starDomainZ3.mul p (starDomainZ3.star p))
      (starDomainZ3.ofNat finField2.card) ≠ starDomainZ3.mul n1 n2 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  funext x
  revert x
  decide

end MUB.PrimePowerOddChar
