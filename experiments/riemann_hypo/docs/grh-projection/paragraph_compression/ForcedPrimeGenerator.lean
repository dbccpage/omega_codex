import Init

set_option autoImplicit false

/-!
Under ordinary multiplication of positive naturals, the primes generate and
belong to every generating set. The comparison `Z (D x y)` detects equality.

`D` is the absolute difference. Truncated `Nat` subtraction is different:
`(49 : Nat) - 7 * 8 = 0`, while `D 49 (7 * 8) = 7`.
-/

namespace GRH.ForcedPrime

abbrev Difference (X R : Type) := X → X → R
abbrev ZeroRelation (R : Type) := R → Prop

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

def D (x y : Nat) : Nat := (x - y) + (y - x)

abbrev Z (t : Nat) : Prop := t = 0

theorem sameness_eq (x y : Nat) : Sameness D Z x y = Z (D x y) := rfl

theorem D_eq_zero_iff (x y : Nat) : Z (D x y) ↔ x = y := by
  constructor
  · intro h
    cases Nat.le_total x y with
    | inl hxy =>
      have hx : x - y = 0 := Nat.sub_eq_zero_of_le hxy
      rw [D, hx, Nat.zero_add] at h
      exact Nat.le_antisymm hxy (Nat.le_of_sub_eq_zero h)
    | inr hyx =>
      have hy : y - x = 0 := Nat.sub_eq_zero_of_le hyx
      rw [D, hy, Nat.add_zero] at h
      exact Nat.le_antisymm (Nat.le_of_sub_eq_zero h) hyx
  · rintro rfl
    simp [D]

theorem truncated_subtraction_is_not_D :
    ((49 : Nat) - 7 * 8 = 0) ∧ D 49 (7 * 8) = 7 := by
  decide

def IsPrime (N : Nat) : Prop :=
  2 ≤ N ∧ ¬ ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ Z (D N (a * b))

theorem isPrime_iff_no_product (N : Nat) :
    IsPrime N ↔ 2 ≤ N ∧ ¬ ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a * b = N := by
  constructor
  · intro ⟨hN, hno⟩
    exact ⟨hN, fun ⟨a, b, ha, hb, hab⟩ => hno ⟨a, b, ha, hb, (D_eq_zero_iff N (a * b)).2 hab.symm⟩⟩
  · intro ⟨hN, hno⟩
    exact ⟨hN, fun ⟨a, b, ha, hb, hz⟩ =>
      hno ⟨a, b, ha, hb, ((D_eq_zero_iff N (a * b)).1 hz).symm⟩⟩

theorem smaller_factor_square_le (a b N : Nat) (hab : a ≤ b) (hN : a * b = N) :
    a * a ≤ N := by
  have : a * a ≤ a * b := Nat.mul_le_mul_left a hab
  simpa [hN] using this

def classify (N : Nat) : Option (Nat × Nat) :=
  let rec go (fuel a : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if a * a ≤ N then
        if N % a = 0 then some (a, N / a) else go fuel (a + 1)
      else none
  go N 2

theorem forty_nine_composite : classify 49 = some (7, 7) := by rfl

theorem forty_seven_no_witness : classify 47 = none := by rfl

theorem forty_seven_isPrime : IsPrime 47 := by
  refine ⟨by decide, ?_⟩
  intro ⟨a, b, ha, hb, hz⟩
  have hab : a * b = 47 := ((D_eq_zero_iff 47 (a * b)).1 hz).symm
  have hmin : a ≤ b ∨ b ≤ a := Nat.le_total a b
  have hbound : ∀ x y, 2 ≤ x → 2 ≤ y → x ≤ y → x * y = 47 → x ≤ 6 := by
    intro x y hx _hy hxy hprod
    have hsq : x * x ≤ 47 := smaller_factor_square_le x y 47 hxy hprod
    if h7 : 7 ≤ x then
      have : 49 ≤ x * x := Nat.mul_le_mul h7 h7
      omega
    else
      omega
  have hdiv : ∀ x, 2 ≤ x → x ≤ 6 → ¬ x ∣ 47 := by
    intro x hx hle hdvd
    have hmod : 47 % 2 ≠ 0 ∧ 47 % 3 ≠ 0 ∧ 47 % 4 ≠ 0 ∧ 47 % 5 ≠ 0 ∧ 47 % 6 ≠ 0 := by
      decide
    have hdisj : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl
    · exact hmod.1 ((Nat.dvd_iff_mod_eq_zero).1 hdvd)
    · exact hmod.2.1 ((Nat.dvd_iff_mod_eq_zero).1 hdvd)
    · exact hmod.2.2.1 ((Nat.dvd_iff_mod_eq_zero).1 hdvd)
    · exact hmod.2.2.2.1 ((Nat.dvd_iff_mod_eq_zero).1 hdvd)
    · exact hmod.2.2.2.2 ((Nat.dvd_iff_mod_eq_zero).1 hdvd)
  cases hmin with
  | inl hle =>
    exact hdiv a ha (hbound a b ha hb hle hab) ⟨b, hab.symm⟩
  | inr hle =>
    exact hdiv b hb (hbound b a hb ha hle (by rw [Nat.mul_comm]; exact hab))
      ⟨a, by rw [Nat.mul_comm]; exact hab.symm⟩

theorem forty_nine_not_prime : ¬ IsPrime 49 := by
  intro h
  have hz : Z (D 49 (7 * 7)) := (D_eq_zero_iff 49 (7 * 7)).2 rfl
  exact h.2 ⟨7, 7, by decide, by decide, hz⟩

def prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * prod xs

def All (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ All P xs

def Generates (S : Nat → Prop) : Prop :=
  ∀ n, 0 < n → ∃ fs : List Nat, prod fs = n ∧ All S fs

theorem prod_append (xs ys : List Nat) : prod (xs ++ ys) = prod xs * prod ys := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    simp [prod, ih, Nat.mul_assoc]

theorem all_append {P : Nat → Prop} {xs ys : List Nat} :
    All P (xs ++ ys) ↔ All P xs ∧ All P ys := by
  induction xs with
  | nil => simp [All]
  | cons x xs ih =>
    simp only [List.cons_append, All, ih, and_assoc]

theorem all_of_mem {P : Nat → Prop} {p : Nat} {fs : List Nat}
    (hall : All P fs) (hmem : p ∈ fs) : P p := by
  induction fs with
  | nil =>
    cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl h =>
      subst h
      exact hall.1
    | inr h =>
      exact ih hall.2 h

theorem prime_occurs (p : Nat) (hp : IsPrime p) (fs : List Nat) (hprod : prod fs = p) :
    p ∈ fs := by
  induction fs with
  | nil =>
    have hp2 : 2 ≤ p := hp.1
    have : p = 1 := by simpa [prod] using hprod.symm
    omega
  | cons x xs ih =>
    have hxmul : x * prod xs = p := by simpa [prod] using hprod
    have hp2 : 2 ≤ p := hp.1
    have hx0 : 0 < x := by
      cases x with
      | zero =>
        have : p = 0 := by simpa using hxmul.symm
        omega
      | succ _ =>
        omega
    have hrest0 : 0 < prod xs := by
      cases hzero : prod xs with
      | zero =>
        have : p = 0 := by simpa [hzero] using hxmul.symm
        omega
      | succ _ =>
        omega
    by_cases hrest : prod xs = 1
    · have hx : x = p := by simpa [hrest, Nat.mul_one] using hxmul
      simp [hx]
    · by_cases hx1 : x = 1
      · have htail : prod xs = p := by simpa [hx1, Nat.one_mul] using hxmul
        simp [ih htail]
      · have hx2 : 2 ≤ x := by omega
        have hrest2 : 2 ≤ prod xs := by
          cases Nat.lt_or_ge (prod xs) 2 with
          | inl hlt =>
            have : prod xs = 1 := by omega
            exact absurd this hrest
          | inr hge =>
            exact hge
        have hbad : ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a * b = p := ⟨x, prod xs, hx2, hrest2, hxmul⟩
        exact absurd hbad ((isPrime_iff_no_product p).1 hp).2

theorem primes_are_forced (S : Nat → Prop) (hS : Generates S) {p : Nat} (hp : IsPrime p) :
    S p := by
  obtain ⟨fs, hprod, hall⟩ := hS p (by have := hp.1; omega)
  exact all_of_mem hall (prime_occurs p hp fs hprod)

private theorem go_some (N fuel start a q : Nat)
    (h : classify.go N fuel start = some (a, q)) :
    start ≤ a ∧ a * a ≤ N ∧ N % a = 0 ∧ q = N / a := by
  induction fuel generalizing start with
  | zero =>
    simp [classify.go] at h
  | succ fuel ih =>
    unfold classify.go at h
    split at h
    · rename_i hsq
      split at h
      · rename_i hdvd
        cases h
        exact ⟨Nat.le_refl _, hsq, hdvd, rfl⟩
      · have hrec := ih (start + 1) h
        exact ⟨Nat.le_trans (Nat.le_succ start) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
    · simp at h

theorem classify_some_spec (N a q : Nat) (h : classify N = some (a, q)) :
    2 ≤ a ∧ a * a ≤ N ∧ N % a = 0 ∧ q = N / a ∧ 2 ≤ q ∧ N = a * q := by
  have hmain := go_some N N 2 a q h
  have ha0 : 0 < a := by omega
  have hdvd : a ∣ N := (Nat.dvd_iff_mod_eq_zero).2 hmain.2.2.1
  have hq : q = N / a := hmain.2.2.2
  have hN : N = a * q := by
    rw [hq]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hq2 : 2 ≤ q := by
    have : a * a ≤ a * q := by simpa [hN] using hmain.2.1
    have haq : a ≤ q := Nat.le_of_mul_le_mul_left this ha0
    have ha2 : 2 ≤ a := by omega
    exact Nat.le_trans ha2 haq
  exact ⟨by omega, hmain.2.1, hmain.2.2.1, hq, hq2, hN⟩

private theorem go_none (N fuel a : Nat) (ha : 0 < a)
    (hfuel : ∀ x, a ≤ x → x * x ≤ N → x + 1 ≤ a + fuel)
    (h : classify.go N fuel a = none) :
    ∀ x, a ≤ x → x * x ≤ N → N % x ≠ 0 := by
  induction fuel generalizing a with
  | zero =>
    intro x hx hsq
    have : x + 1 ≤ a := hfuel x hx hsq
    omega
  | succ fuel ih =>
    unfold classify.go at h
    split at h
    · rename_i hsq
      split at h
      · rename_i hdvd
        cases h
      · intro x hx hxx
        have ha1 : 0 < a + 1 := by omega
        have hfuel' : ∀ x, a + 1 ≤ x → x * x ≤ N → x + 1 ≤ a + 1 + fuel := by
          intro x hx' hxx'
          have := hfuel x (Nat.le_trans (Nat.le_succ a) hx') hxx'
          omega
        by_cases hxa : x = a
        · simpa [hxa] using (by
            rename_i hnot
            exact hnot : N % a ≠ 0)
        · exact ih (a + 1) ha1 hfuel' h x (by omega) hxx
    · intro x hx hxx
      have : a * a ≤ x * x := Nat.mul_le_mul hx hx
      rename_i hnot
      exact absurd (Nat.le_trans this hxx) hnot

theorem classify_none_of (N : Nat) (h : classify N = none) :
    ∀ a, 2 ≤ a → a * a ≤ N → ¬ a ∣ N := by
  have hgo := go_none N N 2 (by decide)
    (by
      intro x hx hsq
      have hx1 : 1 ≤ x := by omega
      have : x ≤ N := by
        have : x * 1 ≤ x * x := Nat.mul_le_mul_left x hx1
        simpa using Nat.le_trans this hsq
      omega)
    h
  intro a ha hsq hdvd
  exact hgo a ha hsq ((Nat.dvd_iff_mod_eq_zero).1 hdvd)

theorem factor_lt (a q N : Nat) (ha : 2 ≤ a) (hq : 2 ≤ q) (hN : N = a * q) :
    a < N ∧ q < N := by
  have haN : a * 1 < a * q := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) (by omega : 0 < a)
  have hqN : 1 * q < a * q := Nat.mul_lt_mul_of_pos_right (by omega : 1 < a) (by omega : 0 < q)
  rw [Nat.mul_one] at haN
  rw [Nat.one_mul] at hqN
  exact ⟨by simpa [hN] using haN, by simpa [hN] using hqN⟩

theorem primes_suffice : Generates IsPrime := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      omega
    | succ n =>
      cases n with
      | zero =>
        exact ⟨[], by simp [prod], trivial⟩
      | succ m =>
        have hN : 2 ≤ m + 2 := by omega
        match hfind : classify (m + 2) with
        | none =>
          have hprime : IsPrime (m + 2) := by
            refine ⟨hN, ?_⟩
            intro ⟨a, b, ha, hb, hz⟩
            have hab : a * b = m + 2 := ((D_eq_zero_iff _ _).1 hz).symm
            have hord := Nat.le_total a b
            cases hord with
            | inl hle =>
              exact classify_none_of (m + 2) hfind a ha
                (smaller_factor_square_le a b (m + 2) hle hab) ⟨b, hab.symm⟩
            | inr hle =>
              exact classify_none_of (m + 2) hfind b hb
                (smaller_factor_square_le b a (m + 2) hle (by rw [Nat.mul_comm]; exact hab))
                ⟨a, by rw [Nat.mul_comm]; exact hab.symm⟩
          exact ⟨[m + 2], by simp [prod], ⟨hprime, trivial⟩⟩
        | some pair =>
          have hspec := classify_some_spec (m + 2) pair.1 pair.2 hfind
          have hlt := factor_lt pair.1 pair.2 (m + 2) hspec.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2
          obtain ⟨fs, hfs, hallfs⟩ := ih pair.1 hlt.1 (by omega)
          obtain ⟨gs, hgs, hallgs⟩ := ih pair.2 hlt.2 (by omega)
          exact ⟨fs ++ gs, by rw [prod_append, hfs, hgs, hspec.2.2.2.2.2],
            (all_append (xs := fs) (ys := gs)).2 ⟨hallfs, hallgs⟩⟩

/-- Every generating predicate contains the primes. Generation itself is `primes_suffice`. -/
theorem primes_are_the_minimum (S : Nat → Prop) (hS : Generates S) {q : Nat}
    (hq : IsPrime q) : S q :=
  primes_are_forced S hS hq

end GRH.ForcedPrime
