import Init

set_option autoImplicit false

/-!
# Reusable proof preconditions (target 028)

AuthorityEffect: None.
Terms: Lean core only (`Init`). A precondition language is a finite list of
Boolean tests on cases. The only facts used about the target `V` are the
soundness verdicts of the listed tests (one bit per test).

Corpus claims worked here: `C06-100` (with its correction `C06-115`),
`C06-125`, `C07-050`, `C07-051` (finite carrier only), `C07-056` (one part),
`C15-117`.

1. Weakest expressible sound precondition: the join of the sound tests is the
   least upper bound of every sound test, it is decidable, and a weakest one
   exists in the language exactly when some test equals that join.
   `findWeakest` computes it or reports that none exists.
2. Minimum language extensions: when no weakest exists, adding one test `Q`
   repairs the language exactly when `Q` is sound and lies above the join.
   The repairs form the interval from the join up to `V`. The join is the only
   conservative repair, and it is fixed by the soundness bits alone.
3. One success constrains nothing untested (`C06-100`).
4. `twice`: `ZeroLeft` is enough for `op 0 (op 0 n) = n`, and an involution
   that breaks `ZeroLeft` also gives it (`C15-117`). On a finite family the
   language `{ZeroLeft, Swap}` has two incomparable sound tests and no weakest
   one; their join is the minimum repair, and the involution test is the top.
-/

namespace ReusablePreconditions

section General

variable {Θ : Type}

/-- `P` is sound for target `V`: every case passing `P` meets `V`. -/
def Sound (V P : Θ → Bool) : Prop := ∀ θ, P θ = true → V θ = true

/-- `P` implies `Q` pointwise. -/
def Le (P Q : Θ → Bool) : Prop := ∀ θ, P θ = true → Q θ = true

/-- Extensional equality of two tests. -/
def ExtEq (P Q : Θ → Bool) : Prop := ∀ θ, P θ = Q θ

/-- `P` is a weakest sound precondition expressible in `L`. -/
def Weakest (L : List (Θ → Bool)) (V P : Θ → Bool) : Prop :=
  P ∈ L ∧ Sound V P ∧ ∀ Q, Q ∈ L → Sound V Q → Le Q P

/-- `sb` gives the correct soundness verdict for every test in `L`. -/
def SoundBits (V : Θ → Bool) (L : List (Θ → Bool)) (sb : (Θ → Bool) → Bool) : Prop :=
  ∀ P, P ∈ L → (sb P = true ↔ Sound V P)

/-- The join of the tests in `L` marked sound by `sb`. -/
def join (sb : (Θ → Bool) → Bool) (L : List (Θ → Bool)) (θ : Θ) : Bool :=
  L.any (fun P => sb P && P θ)

theorem le_refl' (P : Θ → Bool) : Le P P := fun _ h => h

theorem le_trans' {P Q R : Θ → Bool} (h1 : Le P Q) (h2 : Le Q R) : Le P R :=
  fun θ h => h2 θ (h1 θ h)

theorem ext_of_le_le {P Q : Θ → Bool} (h1 : Le P Q) (h2 : Le Q P) : ExtEq P Q := by
  intro θ
  cases hp : P θ with
  | true => exact (h1 θ hp).symm
  | false =>
    cases hq : Q θ with
    | true =>
      have := h2 θ hq
      rw [hp] at this
      exact Bool.noConfusion this
    | false => rfl

theorem join_true_iff (sb : (Θ → Bool) → Bool) (L : List (Θ → Bool)) (θ : Θ) :
    join sb L θ = true ↔ ∃ P, P ∈ L ∧ sb P = true ∧ P θ = true := by
  unfold join
  rw [List.any_eq_true]
  constructor
  · rintro ⟨P, hP, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨P, hP, h.1, h.2⟩
  · rintro ⟨P, hP, h1, h2⟩
    exact ⟨P, hP, by rw [Bool.and_eq_true]; exact ⟨h1, h2⟩⟩

/-! ## 1. The weakest expressible sound precondition -/

theorem join_sound {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) : Sound V (join sb L) := by
  intro θ hθ
  obtain ⟨P, hP, hs, hPθ⟩ := (join_true_iff sb L θ).mp hθ
  exact (h P hP).mp hs θ hPθ

theorem le_join {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) {P : Θ → Bool} (hP : P ∈ L) (hs : Sound V P) :
    Le P (join sb L) :=
  fun θ hθ => (join_true_iff sb L θ).mpr ⟨P, hP, (h P hP).mpr hs, hθ⟩

/-- The join is the least test above every sound test of `L`. -/
theorem join_least {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) {Q : Θ → Bool}
    (hQ : ∀ P, P ∈ L → Sound V P → Le P Q) : Le (join sb L) Q := by
  intro θ hθ
  obtain ⟨P, hP, hs, hPθ⟩ := (join_true_iff sb L θ).mp hθ
  exact hQ P hP ((h P hP).mp hs) θ hPθ

/-- A weakest expressible sound precondition exists exactly when some test of
    the language equals the join of the sound tests. -/
theorem weakest_iff {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) :
    (∃ P, Weakest L V P) ↔ ∃ P, P ∈ L ∧ ExtEq P (join sb L) := by
  constructor
  · rintro ⟨P, hP, hs, hmax⟩
    exact ⟨P, hP, ext_of_le_le (le_join h hP hs) (join_least h hmax)⟩
  · rintro ⟨P, hP, he⟩
    refine ⟨P, hP, ?_, ?_⟩
    · intro θ hθ
      rw [he θ] at hθ
      exact join_sound h θ hθ
    · intro Q hQ hs θ hθ
      rw [he θ]
      exact le_join h hQ hs θ hθ

theorem weakest_unique {L : List (Θ → Bool)} {V P P' : Θ → Bool}
    (hP : Weakest L V P) (hP' : Weakest L V P') : ExtEq P P' :=
  ext_of_le_le (hP'.2.2 P hP.1 hP.2.1) (hP.2.2 P' hP'.1 hP'.2.1)

/-- The weakest expressible precondition is the validity set itself exactly when
    the validity set is expressible. -/
theorem weakest_is_validity_iff {L : List (Θ → Bool)} {V P : Θ → Bool}
    (hW : Weakest L V P) : ExtEq P V ↔ ∃ Q, Q ∈ L ∧ ExtEq Q V := by
  constructor
  · intro he
    exact ⟨P, hW.1, he⟩
  · rintro ⟨Q, hQ, he⟩
    have hQs : Sound V Q := fun θ hθ => by rw [← he θ]; exact hθ
    have hQP : Le Q P := hW.2.2 Q hQ hQs
    refine ext_of_le_le hW.2.1 ?_
    intro θ hθ
    exact hQP θ (by rw [he θ]; exact hθ)

/-- Finite carrier: soundness is decided by enumerating the cases. -/
def soundB (elems : List Θ) (V P : Θ → Bool) : Bool :=
  elems.all (fun θ => !P θ || V θ)

theorem soundBits_of_complete {elems : List Θ} (hc : ∀ θ, θ ∈ elems)
    (V : Θ → Bool) (L : List (Θ → Bool)) : SoundBits V L (soundB elems V) := by
  intro P _
  unfold soundB
  rw [List.all_eq_true]
  constructor
  · intro hall θ hp
    have := hall θ (hc θ)
    rw [hp] at this
    simpa using this
  · intro hs θ _
    cases hp : P θ with
    | false => rfl
    | true => simp [hs θ hp]

/-- Extensional equality decided on a finite carrier. -/
def extEqB (elems : List Θ) (P Q : Θ → Bool) : Bool :=
  elems.all (fun θ => P θ == Q θ)

theorem extEqB_iff {elems : List Θ} (hc : ∀ θ, θ ∈ elems) (P Q : Θ → Bool) :
    extEqB elems P Q = true ↔ ExtEq P Q := by
  unfold extEqB
  rw [List.all_eq_true]
  constructor
  · intro h θ
    have := h θ (hc θ)
    simpa using this
  · intro h θ _
    simp [h θ]

/-- Construct the weakest expressible sound precondition, or report none. -/
def findWeakest (elems : List Θ) (sb : (Θ → Bool) → Bool) (L : List (Θ → Bool)) :
    Option (Θ → Bool) :=
  L.find? (fun P => extEqB elems P (join sb L))

theorem findWeakest_some {elems : List Θ} (hc : ∀ θ, θ ∈ elems)
    {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) {P : Θ → Bool} (hf : findWeakest elems sb L = some P) :
    Weakest L V P := by
  have hf' : L.find? (fun P => extEqB elems P (join sb L)) = some P := hf
  have hP : P ∈ L := List.mem_of_find?_eq_some hf'
  have he : extEqB elems P (join sb L) = true := by
    have := List.find?_some hf'
    exact this
  refine ⟨hP, ?_, ?_⟩
  · intro θ hθ
    rw [(extEqB_iff hc P _).mp he θ] at hθ
    exact join_sound h θ hθ
  · intro Q hQ hs θ hθ
    rw [(extEqB_iff hc P _).mp he θ]
    exact le_join h hQ hs θ hθ

theorem findWeakest_none {elems : List Θ} (hc : ∀ θ, θ ∈ elems)
    {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) (hf : findWeakest elems sb L = none) :
    ¬ ∃ P, Weakest L V P := by
  intro hW
  obtain ⟨P, hP, he⟩ := (weakest_iff h).mp hW
  have hall := List.find?_eq_none.mp hf P hP
  exact hall ((extEqB_iff hc P _).mpr he)

/-! ## 2. Minimum language extensions -/

/-- Adding a sound test above the join makes it the weakest. -/
theorem cons_weakest {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) {Q : Θ → Bool} (hs : Sound V Q) (hle : Le (join sb L) Q) :
    Weakest (Q :: L) V Q := by
  refine ⟨List.mem_cons.mpr (Or.inl rfl), hs, ?_⟩
  intro R hR hRs
  rcases List.mem_cons.mp hR with hRQ | hRL
  · rw [hRQ]; exact le_refl' Q
  · exact le_trans' (le_join h hRL hRs) hle

/-- When `L` has no weakest sound test, adding `Q` gives one exactly when `Q`
    is sound and lies above the join. -/
theorem repair_iff {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) (hno : ¬ ∃ P, Weakest L V P) (Q : Θ → Bool) :
    (∃ P, Weakest (Q :: L) V P) ↔ Sound V Q ∧ Le (join sb L) Q := by
  constructor
  · rintro ⟨P, hP, hs, hmax⟩
    have hmaxL : ∀ R, R ∈ L → Sound V R → Le R P :=
      fun R hR hRs => hmax R (List.mem_cons.mpr (Or.inr hR)) hRs
    rcases List.mem_cons.mp hP with hPQ | hPL
    · subst hPQ
      exact ⟨hs, join_least h hmaxL⟩
    · exact absurd ⟨P, hPL, hs, hmaxL⟩ hno
  · rintro ⟨hs, hle⟩
    exact ⟨Q, cons_weakest h hs hle⟩

/-- The minimum number of added tests is one: none fails, the join succeeds. -/
theorem min_extension {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) (hno : ¬ ∃ P, Weakest L V P) :
    (∀ E : List (Θ → Bool), (∃ P, Weakest (E ++ L) V P) → E ≠ []) ∧
      Weakest (join sb L :: L) V (join sb L) := by
  refine ⟨?_, cons_weakest h (join_sound h) (le_refl' _)⟩
  intro E hE hEnil
  subst hEnil
  exact hno hE

/-- The validity set is always a repair, and the top one: every sound test is below it. -/
theorem validity_repairs {V : Θ → Bool} {L : List (Θ → Bool)} {sb : (Θ → Bool) → Bool}
    (h : SoundBits V L sb) : Weakest (V :: L) V V ∧ ∀ Q, Sound V Q → Le Q V :=
  ⟨cons_weakest h (fun _ hθ => hθ) (join_sound h), fun _ hs => hs⟩

/-- A conservative repair certifies no case that the sound tests of `L` did not
    already certify. The join is the only one. -/
theorem conservative_repair_iff {V : Θ → Bool} {L : List (Θ → Bool)}
    {sb : (Θ → Bool) → Bool} (h : SoundBits V L sb) (hno : ¬ ∃ P, Weakest L V P)
    (Q : Θ → Bool) :
    ((∃ P, Weakest (Q :: L) V P) ∧ Le Q (join sb L)) ↔ ExtEq Q (join sb L) := by
  constructor
  · rintro ⟨hr, hcons⟩
    exact ext_of_le_le hcons ((repair_iff h hno Q).mp hr).2
  · intro he
    have hs : Sound V Q := fun θ hθ => by
      rw [he θ] at hθ; exact join_sound h θ hθ
    have hle : Le (join sb L) Q := fun θ hθ => by rw [he θ]; exact hθ
    exact ⟨(repair_iff h hno Q).mpr ⟨hs, hle⟩, fun θ hθ => by rw [← he θ]; exact hθ⟩

/-- The minimum conservative repair depends on the target only through the
    soundness verdicts of the tests in `L`: no case of `V` is queried. -/
theorem join_depends_only_on_bits {V V' : Θ → Bool} {L : List (Θ → Bool)}
    {sb sb' : (Θ → Bool) → Bool} (h : SoundBits V L sb) (h' : SoundBits V' L sb')
    (same : ∀ P, P ∈ L → (Sound V P ↔ Sound V' P)) :
    ExtEq (join sb L) (join sb' L) := by
  apply ext_of_le_le
  · intro θ hθ
    obtain ⟨P, hP, hs, hPθ⟩ := (join_true_iff sb L θ).mp hθ
    exact (join_true_iff sb' L θ).mpr
      ⟨P, hP, (h' P hP).mpr ((same P hP).mp ((h P hP).mp hs)), hPθ⟩
  · intro θ hθ
    obtain ⟨P, hP, hs, hPθ⟩ := (join_true_iff sb' L θ).mp hθ
    exact (join_true_iff sb L θ).mpr
      ⟨P, hP, (h P hP).mpr ((same P hP).mpr ((h' P hP).mp hs)), hPθ⟩

end General

/-! ## 3. One success constrains nothing untested (`C06-100`) -/

def incMod3 (n : Nat) : Nat := (n + 1) % 3
def const2 (_ : Nat) : Nat := 2
/-- A specification agreeing with both schemas on the tested input `1`. -/
def spec (n : Nat) : Nat := if n = 2 then 0 else 2

theorem one_success_both : incMod3 1 = spec 1 ∧ const2 1 = spec 1 := by decide

/-- On `{1, 2, 3}` the validity sets are `{1, 2}` and `{1, 3}`: incomparable. -/
theorem incomparable_validity :
    (incMod3 2 = spec 2 ∧ const2 2 ≠ spec 2) ∧ (const2 3 = spec 3 ∧ incMod3 3 ≠ spec 3) := by
  decide

/-- Any finite list of tests leaves every untested input free. -/
theorem untested_free (tests : List Nat) (f : Nat → Nat) (x y : Nat) (hx : x ∉ tests) :
    ∃ g : Nat → Nat, (∀ t, t ∈ tests → g t = f t) ∧ g x = y := by
  refine ⟨fun n => if n = x then y else f n, ?_, by simp⟩
  intro t ht
  have : t ≠ x := fun e => hx (e ▸ ht)
  simp [this]

/-! ## 4. `twice`: `ZeroLeft` is enough, not needed (`C15-117`) -/

def ZeroLeft (op : Nat → Nat → Nat) : Prop := ∀ n, op 0 n = n
def Involutive (f : Nat → Nat) : Prop := ∀ n, f (f n) = n

/-- The conclusion of `twice` is exactly involution of `op 0`: its validity set. -/
theorem twice_goal_iff (op : Nat → Nat → Nat) :
    (∀ n, op 0 (op 0 n) = n) ↔ Involutive (op 0) := Iff.rfl

theorem zeroLeft_sound (op : Nat → Nat → Nat) (h : ZeroLeft op) : Involutive (op 0) :=
  fun n => (h (op 0 n)).trans (h n)

def swap01 (n : Nat) : Nat := if n = 0 then 1 else if n = 1 then 0 else n
def opSwap01 (_ b : Nat) : Nat := swap01 b

theorem swap01_involutive : Involutive swap01 := by
  intro n
  by_cases h0 : n = 0
  · subst h0; decide
  · by_cases h1 : n = 1
    · subst h1; decide
    · simp [swap01, h0, h1]

theorem opSwap01_not_zeroLeft : ¬ ZeroLeft opSwap01 := fun h => absurd (h 0) (by decide)

/-- `C15-117`: involution alone establishes the conclusion of `twice` while
    `ZeroLeft` fails, so `ZeroLeft` is sufficient and not necessary. -/
theorem zeroLeft_strict :
    (∀ op, ZeroLeft op → Involutive (op 0)) ∧
      ∃ op, Involutive (op 0) ∧ ¬ ZeroLeft op :=
  ⟨zeroLeft_sound, opSwap01, swap01_involutive, opSwap01_not_zeroLeft⟩

/-! ## 5. A finite language for `twice` -/

inductive Pres where
  | add | max | mul | swap | neg
  deriving DecidableEq

/-- Five presentations of an operation on `Fin 3`. -/
def Pres.ev : Pres → Fin 3 → Fin 3 → Fin 3
  | .add, a, b => a + b
  | .max, a, b => if a ≤ b then b else a
  | .mul, a, b => a * b
  | .swap, _, b => if b = 0 then 1 else if b = 1 then 0 else b
  | .neg, _, b => if b = 1 then 2 else if b = 2 then 1 else b

def presAll : List Pres := [.add, .max, .mul, .swap, .neg]

theorem presAll_complete : ∀ p, p ∈ presAll := by
  intro p; cases p <;> simp [presAll]

def pts : List (Fin 3) := [0, 1, 2]

/-- `ZeroLeft` on the finite carrier. -/
def zeroLeftB (p : Pres) : Bool := pts.all fun n => decide (p.ev 0 n = n)
/-- `op 0` is the swap of `0` and `1`. -/
def isSwapB (p : Pres) : Bool :=
  decide (p.ev 0 0 = 1) && decide (p.ev 0 1 = 0) && decide (p.ev 0 2 = 2)
/-- The conclusion of `twice`: the validity set. -/
def twiceB (p : Pres) : Bool := pts.all fun n => decide (p.ev 0 (p.ev 0 n) = n)

def L1 : List (Pres → Bool) := [zeroLeftB]
def L2 : List (Pres → Bool) := [zeroLeftB, isSwapB]
def sbT : (Pres → Bool) → Bool := soundB presAll twiceB

theorem sbT_bits (L : List (Pres → Bool)) : SoundBits twiceB L sbT :=
  soundBits_of_complete presAll_complete twiceB L

/-- With only `ZeroLeft` expressible, it is the weakest expressible sound precondition. -/
theorem L1_findWeakest : findWeakest presAll sbT L1 = some zeroLeftB := by
  unfold findWeakest L1 extEqB
  rw [List.find?_cons_of_pos]
  decide

theorem L1_weakest : Weakest L1 twiceB zeroLeftB :=
  findWeakest_some presAll_complete (sbT_bits L1) L1_findWeakest

/-- ...but it is not the validity set: the swap meets the conclusion without it. -/
theorem L1_gap : ¬ ExtEq zeroLeftB twiceB :=
  fun h => absurd (h .swap) (by decide)

/-- Adding the involution test makes it the weakest: the top repair. -/
theorem L1_validity_repair : Weakest (twiceB :: L1) twiceB twiceB :=
  (validity_repairs (sbT_bits L1)).1

/-- `ZeroLeft` and `Swap` are both sound and incomparable. -/
theorem L2_incomparable :
    Sound twiceB zeroLeftB ∧ Sound twiceB isSwapB ∧
      ¬ Le zeroLeftB isSwapB ∧ ¬ Le isSwapB zeroLeftB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p; cases p <;> decide
  · intro p; cases p <;> decide
  · intro h; exact absurd (h .add (by decide)) (by decide)
  · intro h; exact absurd (h .swap (by decide)) (by decide)

/-- The construction reports no weakest test in `{ZeroLeft, Swap}`. -/
theorem L2_findWeakest_none : findWeakest presAll sbT L2 = none := by
  unfold findWeakest L2 extEqB
  decide

theorem L2_no_weakest : ¬ ∃ P, Weakest L2 twiceB P :=
  findWeakest_none presAll_complete (sbT_bits L2) L2_findWeakest_none

/-- One added test is the minimum, and the join `ZeroLeft ∨ Swap` is the only
    conservative one. -/
theorem L2_min_repair :
    (∀ E : List (Pres → Bool), (∃ P, Weakest (E ++ L2) twiceB P) → E ≠ []) ∧
      Weakest (join sbT L2 :: L2) twiceB (join sbT L2) :=
  min_extension (sbT_bits L2) L2_no_weakest

/-- The minimum conservative repair is strictly below the validity set: the
    presentation `neg` meets the conclusion of `twice` with neither test. -/
theorem L2_join_strict : Le (join sbT L2) twiceB ∧ ¬ Le twiceB (join sbT L2) :=
  ⟨join_sound (sbT_bits L2), fun h => absurd (h .neg (by decide)) (by decide)⟩

end ReusablePreconditions

#print axioms ReusablePreconditions.weakest_iff
#print axioms ReusablePreconditions.findWeakest_some
#print axioms ReusablePreconditions.findWeakest_none
#print axioms ReusablePreconditions.repair_iff
#print axioms ReusablePreconditions.min_extension
#print axioms ReusablePreconditions.validity_repairs
#print axioms ReusablePreconditions.conservative_repair_iff
#print axioms ReusablePreconditions.join_depends_only_on_bits
#print axioms ReusablePreconditions.weakest_is_validity_iff
#print axioms ReusablePreconditions.untested_free
#print axioms ReusablePreconditions.incomparable_validity
#print axioms ReusablePreconditions.zeroLeft_strict
#print axioms ReusablePreconditions.L1_weakest
#print axioms ReusablePreconditions.L2_no_weakest
#print axioms ReusablePreconditions.L2_min_repair
#print axioms ReusablePreconditions.L2_join_strict
#print axioms ReusablePreconditions.presAll_complete
#print axioms ReusablePreconditions.soundBits_of_complete
#print axioms ReusablePreconditions.L2_findWeakest_none
#print axioms ReusablePreconditions.L2_incomparable
