import Init

set_option autoImplicit false

/-!
Algebraic primitivity and a rational model of symmetry about `1 / 2`.

Part A is the forced-prime sieve read on real characters under induction.
A character is primitive exactly when no proper divisor of its modulus
induces it. That does not locate zeros and does not give a zero-free half-plane.

Part B is not the archive's mirror lemma: `docs/projection_formalization.md`
records rate, correction, and residual bounds, and the Lean sources state
the anti-multiplicative star (`product_involution : star (star a) = a`,
"Associativity, the anti-multiplicative involution, faithfulness and positive
squares are conclusions, not hypotheses") and retractions
(`retract (retract s) = retract s`; "a retraction can leave a residual while
the projected picture stays still"; "The retraction is `P x = tens (mA x) (mB x)`").
They do not state `J(t) = 1 - t` or a fixed locus `Re(s) = 1 / 2`.
Calling the explicit formula that retraction, or the functional equation that
star, is an analogy. This file does not give the analogy a theorem name.

The sentence "any J-invariant element of the kernel must have support on the
fixed locus" is false. `[1 / 4, 3 / 4]` is J-invariant and is not supported
on `{1 / 2}`. Symmetry about `1 / 2` is not location on `1 / 2`.

The compact `lemma star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget`
is a bound on a remainder. This file does not identify that bound with
`-∑ x^ρ / ρ`, and it does not prove the five frozen GRH endpoints.
The compact `primeError` subtracts two `lambdaSum`s of
`lambdaClass ν = residueClass M 1 ν * (1 - chiK d ν)`, so it is a weighted
non-split subsum, not the classical ψ-sum.
-/

namespace GRH.ProjectionObstructionLink

/-! ## Real characters and induction -/

structure RealChar where
  modulus : Nat
  values : List Int
  deriving DecidableEq

def valuesOk (q : Nat) (vs : List Int) : Bool :=
  decide (vs.length = q) &&
    (List.range q).all fun r =>
      let v := vs.getD r 0
      (v == -1 || v == 0 || v == 1) &&
        (decide (Nat.gcd r q = 1) == decide (v ≠ 0))

def mulOk (q : Nat) (vs : List Int) : Bool :=
  (List.range q).all fun a =>
    (List.range q).all fun b =>
      decide (vs.getD ((a * b) % q) 0 = vs.getD a 0 * vs.getD b 0)

def isRealChar (χ : RealChar) : Bool :=
  decide (0 < χ.modulus) && valuesOk χ.modulus χ.values && mulOk χ.modulus χ.values

def valueAt (ψ : RealChar) (n : Nat) : Int :=
  if ψ.modulus = 0 then 0 else ψ.values.getD (n % ψ.modulus) 0

/-- `χ(n) = ψ(n)` when `gcd(n, q) = 1`, and `0` otherwise. `d ∣ q` is the caller's hypothesis. -/
def induce (ψ : RealChar) (q : Nat) : RealChar where
  modulus := q
  values := (List.range q).map fun n =>
    if Nat.gcd n q = 1 then valueAt ψ n else 0

/-- Positive divisors of `q` that are strictly smaller than `q`. Not every smaller positive integer. -/
def properDivisors (q : Nat) : List Nat :=
  (List.range q).filter fun d => d != 0 && q % d == 0

/-- `0` when the modulus and every residue agree. The primitivity line is `Zchar (Dchar χ (induce …))`. -/
def Dchar (χ ψ : RealChar) : Nat :=
  if χ = ψ then 0 else 1

abbrev Zchar (t : Nat) : Prop := t = 0

def IsPrimitive (χ : RealChar) : Prop :=
  isRealChar χ = true ∧
    ¬ ∃ d ψ,
        0 < d ∧ d < χ.modulus ∧ χ.modulus % d = 0 ∧
          ψ.modulus = d ∧ isRealChar ψ = true ∧
            Zchar (Dchar χ (induce ψ χ.modulus))

/-- A positive modulus with a missing value table cannot be a primitive character. -/
example : ¬ IsPrimitive ⟨1, []⟩ := fun h => Bool.noConfusion h.1

def chi1 : RealChar := ⟨1, [1]⟩

def chi2 : RealChar := ⟨2, [0, 1]⟩

def chi4Principal : RealChar := ⟨4, [0, 1, 0, 1]⟩

def chi4NonPrincipal : RealChar := ⟨4, [0, 1, 0, -1]⟩

def chi3NonPrincipal : RealChar := ⟨3, [0, 1, -1]⟩

/-- Moduli `1` and `2` only. Proper divisors of `1`, `3`, and `4` lie in this range.
A proper divisor above `2` is outside this search. -/
def candidates (d : Nat) : List RealChar :=
  if d = 1 then [chi1] else if d = 2 then [chi2] else []

def classify (χ : RealChar) : Option (Nat × RealChar) :=
  (properDivisors χ.modulus).findSome? fun d =>
    (candidates d).findSome? fun ψ =>
      if induce ψ χ.modulus = χ then some (d, ψ) else none


theorem Dchar_eq_zero_iff (χ ψ : RealChar) : Zchar (Dchar χ ψ) ↔ χ = ψ := by
  unfold Zchar Dchar
  constructor
  · intro h
    split at h
    · assumption
    · omega
  · intro h
    subst h
    simp

theorem isPrimitive_iff_no_induction (χ : RealChar) :
    IsPrimitive χ ↔
      isRealChar χ = true ∧
        ¬ ∃ d ψ,
            0 < d ∧ d < χ.modulus ∧ χ.modulus % d = 0 ∧
              ψ.modulus = d ∧ isRealChar ψ = true ∧
                χ = induce ψ χ.modulus := by
  constructor
  · intro ⟨hq, hno⟩
    exact ⟨hq, fun ⟨d, ψ, hd, hlt, hdiv, hmod, hreal, heq⟩ =>
      hno ⟨d, ψ, hd, hlt, hdiv, hmod, hreal, (Dchar_eq_zero_iff _ _).2 heq⟩⟩
  · intro ⟨hq, hno⟩
    exact ⟨hq, fun ⟨d, ψ, hd, hlt, hdiv, hmod, hreal, hz⟩ =>
      hno ⟨d, ψ, hd, hlt, hdiv, hmod, hreal, (Dchar_eq_zero_iff _ _).1 hz⟩⟩

theorem isRealChar_bounds (χ : RealChar) (h : isRealChar χ = true) :
    χ.values.length = χ.modulus ∧
      (∀ r, r < χ.modulus → (Nat.gcd r χ.modulus = 1 ↔ χ.values.getD r 0 ≠ 0)) ∧
      (∀ a b, a < χ.modulus → b < χ.modulus →
        χ.values.getD ((a * b) % χ.modulus) 0 =
          χ.values.getD a 0 * χ.values.getD b 0) := by
  unfold isRealChar valuesOk mulOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    decide_eq_decide, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1.2.1, fun r hr => (h.1.2.2 r hr).2, ?_⟩
  intro a b ha hb
  exact h.2 a ha b hb

theorem realChar_mod_one (ψ : RealChar) (h : isRealChar ψ = true) (hmod : ψ.modulus = 1) :
    ψ = chi1 := by
  cases ψ with
  | mk q vs =>
    subst hmod
    obtain ⟨hlen, hcop, hmul⟩ := isRealChar_bounds ⟨1, vs⟩ h
    match vs with
    | [] =>
      simp [List.length_nil] at hlen
    | v :: rest =>
      match rest with
      | w :: _ =>
        simp [List.length_cons] at hlen
      | [] =>
        have hmodμ : (⟨1, [v]⟩ : RealChar).modulus = 1 := rfl
        have hlt : 0 < (⟨1, [v]⟩ : RealChar).modulus := hmodμ.symm ▸ Nat.zero_lt_succ 0
        have hmul0 := hmul 0 0 hlt hlt
        simp at hmul0
        have hv0 : v ≠ 0 := (hcop 0 hlt).1 (by decide : Nat.gcd 0 1 = 1)
        rw [Int.eq_one_of_mul_eq_self_right hv0 hmul0.symm]; rfl

theorem realChar_mod_two (ψ : RealChar) (h : isRealChar ψ = true) (hmod : ψ.modulus = 2) :
    ψ = chi2 := by
  cases ψ with
  | mk q vs =>
    subst hmod
    obtain ⟨hlen, hcop, hmul⟩ := isRealChar_bounds ⟨2, vs⟩ h
    match vs with
    | [] =>
      simp [List.length_nil] at hlen
    | a :: rest =>
      match rest with
      | [] =>
        simp [List.length_cons, List.length_nil] at hlen
      | b :: rest2 =>
        match rest2 with
        | _ :: _ =>
          simp [List.length_cons] at hlen
        | [] =>
          have hmodμ : (⟨2, [a, b]⟩ : RealChar).modulus = 2 := rfl
          have h0 : 0 < (⟨2, [a, b]⟩ : RealChar).modulus := hmodμ.symm ▸ Nat.zero_lt_succ 1
          have h1 : 1 < (⟨2, [a, b]⟩ : RealChar).modulus :=
            hmodμ.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 0)
          have ha_iff := hcop 0 h0
          have hb_iff := hcop 1 h1
          have ha : a = 0 := by
            cases Int.decEq a 0 with
            | isTrue h0 => exact h0
            | isFalse h0 =>
              exact absurd (ha_iff.2 h0) (by decide : Nat.gcd 0 2 ≠ 1)
          have hb0 : b ≠ 0 := hb_iff.1 (by decide : Nat.gcd 1 2 = 1)
          have hbb := hmul 1 1 h1 h1
          simp at hbb
          rw [ha, Int.eq_one_of_mul_eq_self_right hb0 hbb.symm]; rfl

theorem properDivisors_three : properDivisors 3 = [1] := by rfl

theorem properDivisors_four : properDivisors 4 = [1, 2] := by rfl

theorem chi1_value : valueAt chi1 0 = 1 := by decide

theorem chi1_real : isRealChar chi1 = true := by rfl

theorem chi4_principal_values :
    valueAt chi4Principal 0 = 0 ∧ valueAt chi4Principal 1 = 1 ∧
      valueAt chi4Principal 2 = 0 ∧ valueAt chi4Principal 3 = 1 := by
  decide

theorem chi4_principal_real : isRealChar chi4Principal = true := by rfl

theorem chi4_nonprincipal_values :
    valueAt chi4NonPrincipal 0 = 0 ∧ valueAt chi4NonPrincipal 1 = 1 ∧
      valueAt chi4NonPrincipal 2 = 0 ∧ valueAt chi4NonPrincipal 3 = -1 := by
  decide

theorem chi4_nonprincipal_real : isRealChar chi4NonPrincipal = true := by rfl

theorem chi3_nonprincipal_values :
    valueAt chi3NonPrincipal 0 = 0 ∧ valueAt chi3NonPrincipal 1 = 1 ∧
      valueAt chi3NonPrincipal 2 = -1 := by
  decide

theorem chi3_nonprincipal_real : isRealChar chi3NonPrincipal = true := by rfl

theorem not_real_neg_one_mod_one : isRealChar ⟨1, [-1]⟩ = false := by rfl

theorem induce_trivial_mod_four : induce chi1 4 = chi4Principal := by rfl

theorem induce_chi2_mod_four : induce chi2 4 = chi4Principal := by rfl

theorem chi1_classify : classify chi1 = none := by rfl

theorem chi1_primitive : IsPrimitive chi1 := by
  refine ⟨by decide, ?_⟩
  intro ⟨_d, _, hpos, hlt, _, _, _, _⟩
  simp [chi1] at hlt
  omega

theorem chi4_principal_classify : classify chi4Principal = some (1, chi1) := by rfl

theorem chi4_principal_imprimitive : ¬ IsPrimitive chi4Principal := by
  intro hprim
  exact hprim.2 ⟨1, chi1, by decide, by decide, by decide, rfl, chi1_real,
    (Dchar_eq_zero_iff _ _).2 induce_trivial_mod_four.symm⟩

theorem chi4_nonprincipal_classify : classify chi4NonPrincipal = none := by rfl

theorem chi4_nonprincipal_primitive : IsPrimitive chi4NonPrincipal := by
  refine ⟨by decide, ?_⟩
  intro ⟨d, ψ, hpos, hlt, hdiv, hmod, hreal, hz⟩
  have heq : chi4NonPrincipal = induce ψ 4 := (Dchar_eq_zero_iff _ _).1 hz
  have hd : d = 1 ∨ d = 2 := by
    match d with
    | 0 => exact absurd hpos (by decide)
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr rfl
    | 3 => exact absurd hdiv (by decide : 4 % 3 ≠ 0)
    | n + 4 =>
      simp [chi4NonPrincipal] at hlt
      omega
  rcases hd with rfl | rfl
  · rw [realChar_mod_one ψ hreal hmod] at heq
    exact absurd heq (by decide)
  · rw [realChar_mod_two ψ hreal hmod] at heq
    exact absurd heq (by decide)

theorem chi3_nonprincipal_classify : classify chi3NonPrincipal = none := by rfl

theorem chi3_nonprincipal_primitive : IsPrimitive chi3NonPrincipal := by
  refine ⟨by decide, ?_⟩
  intro ⟨d, ψ, hpos, hlt, hdiv, hmod, hreal, hz⟩
  have heq : chi3NonPrincipal = induce ψ 3 := (Dchar_eq_zero_iff _ _).1 hz
  have hd : d = 1 := by
    match d with
    | 0 => exact absurd hpos (by decide)
    | 1 => rfl
    | 2 => exact absurd hdiv (by decide : 3 % 2 ≠ 0)
    | n + 3 =>
      simp [chi3NonPrincipal] at hlt
      omega
  subst hd
  rw [realChar_mod_one ψ hreal hmod] at heq
  exact absurd heq (by decide)

/-! ## Involution, moments, and the off-line pair -/

def J (t : Rat) : Rat := 1 - t

def centered (t : Rat) : Rat := t - (1 : Rat) / 2

def oddMoment (ts : List Rat) : Rat := (ts.map centered).sum

def sq (a : Rat) : Rat := a * a

def quadMoment (ts : List Rat) : Rat := (ts.map fun t => sq (centered t)).sum

/-- Same multiset after `J`, not merely a pair-builder. -/
def Invariant (ts : List Rat) : Prop := List.Perm (ts.map J) ts

def fixed (t : Rat) : Prop := J t = t

/-- Hypothesis, not a theorem: the critical-line claim for a finite rational
sample is that `quadMoment` vanishes. This file does not prove that claim for
zeros, and it does not prove the five frozen endpoints. -/
def criticalLineMoment (zeros : List Rat) : Prop :=
  quadMoment zeros = 0

def offPair : List Rat := [(1 : Rat) / 4, (3 : Rat) / 4]

theorem sub_sub_comm (a b c : Rat) : a - b - c = a - c - b := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  have hL : (a + -b) + -c = a + (-b + -c) := Rat.add_assoc a (-b) (-c)
  have hR : (a + -c) + -b = a + (-c + -b) := Rat.add_assoc a (-c) (-b)
  rw [hL, hR, Rat.add_comm (-b) (-c)]

theorem centered_J (t : Rat) : centered (J t) = - centered t := by
  unfold centered J
  have hhalf : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 := by
    with_unfolding_all decide
  have hcomm : (1 : Rat) - t - (1 : Rat) / 2 = ((1 : Rat) - (1 : Rat) / 2) - t :=
    sub_sub_comm 1 t ((1 : Rat) / 2)
  rw [hcomm, hhalf]
  exact (Rat.neg_sub t ((1 : Rat) / 2)).symm

theorem J_involution (t : Rat) : J (J t) = t := by
  unfold J
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
    Rat.add_neg_cancel, Rat.zero_add]

theorem J_fixed_iff (t : Rat) : fixed t ↔ t = (1 : Rat) / 2 := by
  unfold fixed
  constructor
  · intro hJt
    have h := congrArg (· + t) hJt
    rw [show J t = 1 - t from rfl, Rat.sub_add_cancel] at h
    have htwo : t + t = (1 + 1) * t := by
      rw [Rat.add_mul, Rat.one_mul]
    rw [htwo] at h
    have hmul := congrArg (fun z => ((1 : Rat) / 2) * z) h
    rw [Rat.mul_one, ← Rat.mul_assoc] at hmul
    have hco : ((1 : Rat) / 2) * (1 + 1) = 1 := by with_unfolding_all decide
    rw [hco, Rat.one_mul] at hmul
    exact hmul.symm
  · intro ht
    rw [ht]
    unfold J
    with_unfolding_all decide

theorem neg_mul_neg_self (a : Rat) : -a * -a = a * a := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem sum_perm {l₁ l₂ : List Rat} (h : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  rw [List.sum_eq_foldr, List.sum_eq_foldr]
  refine List.Perm.foldr_eq' (f := fun (x acc : Rat) => x + acc) h ?_ 0
  intro x _ y _ z
  exact Rat.add_left_comm y x z

theorem sum_map_neg_fn (f : Rat → Rat) (ts : List Rat) :
    (ts.map (fun t => - f t)).sum = - (ts.map f).sum := by
  induction ts with
  | nil => simp [List.map_nil, List.sum_nil, Rat.neg_zero]
  | cons t ts ih => simp [List.map_cons, List.sum_cons, ih, Rat.neg_add]

theorem map_centered_J (ts : List Rat) :
    (ts.map J).map centered = ts.map (fun t => - centered t) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.map_cons, centered_J, ih]

theorem oddMoment_of_invariant (ts : List Rat) (h : Invariant ts) : oddMoment ts = 0 := by
  have hperm : oddMoment (ts.map J) = oddMoment ts := by
    unfold oddMoment
    exact sum_perm (List.Perm.map centered h)
  have hneg : oddMoment (ts.map J) = - oddMoment ts := by
    unfold oddMoment
    rw [map_centered_J, sum_map_neg_fn centered]
  have heq : oddMoment ts = - oddMoment ts := hperm.symm.trans hneg
  have hsum : oddMoment ts + oddMoment ts = 0 := by
    have h' := congrArg (fun z => z + oddMoment ts) heq
    rwa [Rat.neg_add_cancel] at h'
  have htwo : oddMoment ts + oddMoment ts = (1 + 1) * oddMoment ts := by
    rw [Rat.add_mul, Rat.one_mul]
  have hprod : (1 + 1) * oddMoment ts = 0 := by rw [← htwo, hsum]
  have hco : (1 + 1 : Rat) ≠ 0 := by with_unfolding_all decide
  rcases (Rat.mul_eq_zero).1 hprod with h0 | h0
  · exact absurd h0 hco
  · exact h0

theorem sq_reflect (t : Rat) : sq (centered (J t)) = sq (centered t) := by
  unfold sq
  rw [centered_J, neg_mul_neg_self]

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.nonneg_total a with h | h
  · exact Rat.mul_nonneg h h
  · rw [← neg_mul_neg_self a]
    exact Rat.mul_nonneg h h

theorem quadMoment_nonneg (ts : List Rat) : 0 ≤ quadMoment ts := by
  induction ts with
  | nil =>
    simp [quadMoment, List.sum_nil]
  | cons t ts ih =>
    have ih' : 0 ≤ (ts.map fun u => sq (centered u)).sum := by
      simpa [quadMoment] using ih
    simp only [quadMoment, List.map_cons, List.sum_cons]
    exact Rat.add_nonneg (sq_nonneg (centered t)) ih'

theorem add_nonneg_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb' : b = -a := by
    apply Rat.add_left_cancel a
    rw [h]
    exact (Rat.add_neg_cancel a).symm
  have ha' : 0 ≤ -a := by rw [← hb']; exact hb
  have hz : a = 0 := Rat.nonneg_antisymm ha ha'
  refine ⟨hz, ?_⟩
  rw [hz, Rat.zero_add] at h
  exact h

theorem centered_eq_zero_iff (t : Rat) : centered t = 0 ↔ t = (1 : Rat) / 2 := by
  constructor
  · intro h
    have h' := congrArg (fun z => z + (1 : Rat) / 2) h
    unfold centered at h'
    rw [Rat.sub_add_cancel, Rat.zero_add] at h'
    exact h'
  · rintro rfl
    unfold centered
    exact Rat.sub_self

theorem sq_centered_eq_zero_iff (t : Rat) : sq (centered t) = 0 ↔ t = (1 : Rat) / 2 := by
  unfold sq
  rw [Rat.mul_eq_zero, or_self, centered_eq_zero_iff]

/-- The degree-1 moment is blind on an invariant multiset. The quadratic moment
is zero exactly on multisets supported at `1 / 2`, so it separates symmetry
about `1 / 2` from support on `1 / 2`. -/
theorem quadMoment_eq_zero_iff (ts : List Rat) :
    quadMoment ts = 0 ↔ ∀ t ∈ ts, t = (1 : Rat) / 2 := by
  induction ts with
  | nil => simp [quadMoment, List.sum_nil]
  | cons t ts ih =>
    constructor
    · intro h
      have hsum : sq (centered t) + quadMoment ts = 0 := by
        simpa [quadMoment, List.map_cons, List.sum_cons] using h
      obtain ⟨ht0, hrest⟩ :=
        add_nonneg_eq_zero (sq_nonneg (centered t)) (quadMoment_nonneg ts) hsum
      intro u hu
      rw [List.mem_cons] at hu
      cases hu with
      | inl hu =>
        rw [hu]
        exact (sq_centered_eq_zero_iff t).1 ht0
      | inr hu =>
        exact (ih.1 hrest) u hu
    · intro h
      have ht : sq (centered t) = 0 :=
        (sq_centered_eq_zero_iff t).2 (h t List.mem_cons_self)
      have hrest : quadMoment ts = 0 :=
        ih.2 (fun u hu => h u (List.mem_cons_of_mem t hu))
      unfold quadMoment
      rw [List.map_cons, List.sum_cons, ht, Rat.zero_add]
      exact hrest

theorem singleton_half_quadMoment : quadMoment [(1 : Rat) / 2] = 0 :=
  (quadMoment_eq_zero_iff _).2 (fun _ h => List.mem_singleton.mp h)

theorem double_half_quadMoment : quadMoment [(1 : Rat) / 2, (1 : Rat) / 2] = 0 := by
  unfold quadMoment sq centered
  with_unfolding_all decide

theorem double_quarter_quadMoment :
    quadMoment [(1 : Rat) / 4, (1 : Rat) / 4] = (1 : Rat) / 8 := by
  unfold quadMoment sq centered
  with_unfolding_all decide

theorem reflect_seed_quad (t : Rat) : quadMoment [J t] = quadMoment [t] := by
  simp [quadMoment, List.map_cons, List.sum_cons, List.sum_nil, sq_reflect, Rat.add_zero]

theorem reflect_seed_does_not_reduce (t : Rat) :
    quadMoment [t] ≤ quadMoment [t, J t] := by
  have hsingle : quadMoment [t] = sq (centered t) := by
    simp [quadMoment, List.map_cons, List.sum_cons, List.sum_nil, Rat.add_zero]
  have hpair : quadMoment [t, J t] = sq (centered t) + sq (centered t) := by
    simp [quadMoment, List.map_cons, List.sum_cons, List.sum_nil, sq_reflect, Rat.add_zero]
  rw [hsingle, hpair, Rat.le_iff_sub_nonneg, Rat.add_sub_cancel]
  exact sq_nonneg (centered t)

theorem offPair_invariant : Invariant offPair := by
  have h1 : J ((1 : Rat) / 4) = (3 : Rat) / 4 := by
    unfold J; with_unfolding_all decide
  have h3 : J ((3 : Rat) / 4) = (1 : Rat) / 4 := by
    unfold J; with_unfolding_all decide
  unfold Invariant offPair
  simp [List.map_cons, List.map_nil, h1, h3]
  exact List.Perm.swap' ((1 : Rat) / 4) ((3 : Rat) / 4) List.Perm.nil

theorem offPair_not_supported : ¬ ∀ t ∈ offPair, t = (1 : Rat) / 2 := by
  intro h
  have h1 : (1 : Rat) / 4 = (1 : Rat) / 2 := h _ List.mem_cons_self
  exact absurd h1 (by with_unfolding_all decide)

theorem offPair_oddMoment : oddMoment offPair = 0 := by
  unfold oddMoment offPair centered
  with_unfolding_all decide

theorem offPair_quadMoment : quadMoment offPair = (1 : Rat) / 8 := by
  unfold quadMoment offPair sq centered
  with_unfolding_all decide

theorem offPair_quad_pos : 0 < quadMoment offPair := by
  rw [offPair_quadMoment]
  with_unfolding_all decide

theorem offline_pair_counterexample :
    Invariant offPair ∧ oddMoment offPair = 0 ∧ 0 < quadMoment offPair ∧
      ¬ (∀ t ∈ offPair, t = (1 : Rat) / 2) ∧ ¬ criticalLineMoment offPair := by
  refine ⟨offPair_invariant, offPair_oddMoment, offPair_quad_pos, offPair_not_supported, ?_⟩
  unfold criticalLineMoment
  rw [offPair_quadMoment]
  with_unfolding_all decide

theorem invariance_does_not_force_fixed_support :
    ¬ ∀ ts, Invariant ts → ∀ t ∈ ts, t = (1 : Rat) / 2 :=
  fun h => offPair_not_supported (h offPair offPair_invariant)

end GRH.ProjectionObstructionLink

#print axioms GRH.ProjectionObstructionLink.isPrimitive_iff_no_induction
#print axioms GRH.ProjectionObstructionLink.quadMoment_eq_zero_iff
#print axioms GRH.ProjectionObstructionLink.offline_pair_counterexample
