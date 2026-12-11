import Aleph.«1.2.0.0.53.ProfilePreorderBridge»

/-!
# Binary coding and the exact fixed width

Source: TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d `lean4/GenesisComputation.lean` (COMP-C8:
`codeWidth`, `bits`, `bits_injective`, `enc`, `encodeWord`, `decode_encode`, `encodeWord_injective`,
`encodeMarks`, `encodeMarks_injective`) and the COMP-C8 minimality fence; atlas
`090_computation_complexity_pvnp/computation_proofs.md` section 1.9 at omega_codex main 416cd75994001b7f4e0c30de1b728c6dbdd88215.

Layer: operational specification (encoder, decoder) and structural obstruction (width floor).

Task, comparison class and measure of the floor: task = injective coding of `N` letters;
comparison class = fixed-width letter codes into `Bool` strings; cost measure = the width `w`.

Admissions, by name:
* `letter_enumeration`: the alphabet is supplied with an index `idx : α → Nat` bounded by `2^w`
  and a partial inverse `dec` with `dec (idx a) = some a` (in place of Mathlib's `Fintype.equivFin`).
* `two_separated_marks`: the digits are the two marks of DER-01 (`Bool`); any injective relabelling
  of the two digits keeps the word code injective (`encWord_marks_injective`).

Differences from the legacy: the legacy width is `Nat.clog 2 |α| + 1` and its bits are `Nat.testBit`;
here the width is any `w ≥ 1` with every index below `2^w`, bits are computed by division, and the
exact width of a letter code is stated (`code_exists_iff`, `exact_width_pow`). For letter codes the
legacy `+ 1` is one more than needed when `|α| = 2^k`, `k ≥ 1`. For word codes width `0` is refused
(`width_zero_collapses`), so at `|α| = 1` the legacy width 1 is the least that decodes words.

Core Lean 4 only.
-/

namespace OmegaCodex.Computation.BinaryCoding

/-! ## 1. Numbers as fixed-width bit strings -/

/-- Little-endian bits of `n`, exactly `k` of them. -/
def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: toBits k (n / 2)

/-- Value of a little-endian bit string. -/
def ofBits : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * ofBits l

theorem toBits_length (k n : Nat) : (toBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

theorem mod_two_mul (n m : Nat) (hm : 0 < m) : n % (2 * m) = n % 2 + 2 * (n / 2 % m) := by
  have h1 := Nat.div_add_mod n 2
  have h2 := Nat.div_add_mod (n / 2) m
  have hr : n % 2 < 2 := Nat.mod_lt _ (by decide)
  have hq : n / 2 % m < m := Nat.mod_lt _ hm
  generalize n / 2 = q at h1 h2 hq
  generalize n % 2 = r at h1 hr ⊢
  generalize q / m = t at h2
  generalize q % m = u at h2 hq ⊢
  have hn : n = (r + 2 * u) + (2 * m) * t := by
    rw [Nat.mul_assoc, ← h1, ← h2]; rw [Nat.mul_add]; omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem bitval (n : Nat) : (if (n % 2 == 1) = true then 1 else 0) = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem ofBits_toBits (k n : Nat) : ofBits (toBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [toBits, ofBits, Nat.mod_one]
  | succ k ih =>
    simp only [toBits, ofBits, ih]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, mod_two_mul n (2 ^ k) (Nat.two_pow_pos k), bitval]

theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih =>
    simp only [ofBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem toBits_ofBits (l : List Bool) : toBits l.length (ofBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h1 : ofBits (b :: l) / 2 = ofBits l := by
      cases b
      · show (0 + 2 * ofBits l) / 2 = ofBits l; omega
      · show (1 + 2 * ofBits l) / 2 = ofBits l; omega
    have h2 : (ofBits (b :: l) % 2 == 1) = b := by
      cases b
      · show ((0 + 2 * ofBits l) % 2 == 1) = false
        have : (0 + 2 * ofBits l) % 2 = 0 := by omega
        rw [this]; rfl
      · show ((1 + 2 * ofBits l) % 2 == 1) = true
        have : (1 + 2 * ofBits l) % 2 = 1 := by omega
        rw [this]; rfl
    simp only [List.length_cons, toBits]
    rw [h1, h2, ih]

theorem toBits_injective {k n m : Nat} (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : toBits k n = toBits k m) : n = m := by
  have := congrArg ofBits h
  rw [ofBits_toBits, ofBits_toBits, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this
  exact this

/-! ## 2. The exact width of a fixed-width binary code -/

/-- Existence: `N ≤ 2^w` gives an injective code of the indices below `N` by bit strings
of length `w`. -/
theorem code_exists_of_le {N w : Nat} (h : N ≤ 2 ^ w) :
    ∃ c : Nat → List Bool, (∀ i < N, (c i).length = w) ∧
      (∀ i < N, ∀ j < N, c i = c j → i = j) :=
  ⟨toBits w, fun i _ => toBits_length w i,
    fun i hi j hj hij => toBits_injective (by omega) (by omega) hij⟩

/-- Floor: an injective code of `N` indices by bit strings of length `w` needs `N ≤ 2^w`. -/
theorem le_of_code {N w : Nat} (c : Nat → List Bool) (hlen : ∀ i < N, (c i).length = w)
    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) : N ≤ 2 ^ w := by
  apply OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le N (2 ^ w)
    (fun i => ofBits (c i))
  · intro i hi
    have := ofBits_lt (c i)
    rw [hlen i hi] at this
    exact this
  · intro i hi j hj hij
    apply hinj i hi j hj
    have h1 := toBits_ofBits (c i)
    have h2 := toBits_ofBits (c j)
    rw [hlen i hi] at h1
    rw [hlen j hj] at h2
    rw [← h1, ← h2, hij]

/-- Both directions: a width-`w` injective code of `N` letters exists exactly when `N ≤ 2^w`. -/
theorem code_exists_iff (N w : Nat) :
    (∃ c : Nat → List Bool, (∀ i < N, (c i).length = w) ∧
      (∀ i < N, ∀ j < N, c i = c j → i = j)) ↔ N ≤ 2 ^ w :=
  ⟨fun ⟨c, hl, hi⟩ => le_of_code c hl hi, code_exists_of_le⟩

/-- At `N = 2^k` letters the exact fixed width is `k`: width `k` codes them injectively and,
for `k ≥ 1`, width `k - 1` does not. The legacy encoder (TFQM `codeWidth = clog 2 N + 1`) uses
width `k + 1` there, one more than needed. -/
theorem exact_width_pow (k : Nat) :
    (∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k) ∧
      (∀ i < 2 ^ k, ∀ j < 2 ^ k, c i = c j → i = j)) ∧
    (1 ≤ k → ¬ ∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k - 1) ∧
      (∀ i < 2 ^ k, ∀ j < 2 ^ k, c i = c j → i = j)) := by
  refine ⟨(code_exists_iff _ _).2 (Nat.le_refl _), fun hk h => ?_⟩
  have hle := (code_exists_iff _ _).1 h
  have : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  omega

/-! ## 3. Words over an enumerated alphabet -/

variable {α : Type} (w : Nat) (idx : α → Nat) (dec : Nat → Option α)

/-- Code of one letter. -/
def encLetter (a : α) : List Bool := toBits w (idx a)

/-- Code of a word: concatenate the letter codes. -/
def encWord (word : List α) : List Bool := word.flatMap (encLetter w idx)

theorem encWord_append (u v : List α) :
    encWord w idx (u ++ v) = encWord w idx u ++ encWord w idx v := by
  simp [encWord, List.flatMap_append]

theorem encWord_length (word : List α) : (encWord w idx word).length = w * word.length := by
  induction word with
  | nil => simp [encWord]
  | cons a word ih =>
    simp only [encWord, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, encLetter, toBits_length, List.length_cons, Nat.mul_succ]
    omega

/-- Decoder with fuel: cut `w` bits, read them, recurse. -/
def decFuel : Nat → List Bool → Option (List α)
  | 0, [] => some []
  | 0, _ :: _ => none
  | f + 1, l =>
    if l = [] then some [] else
    match dec (ofBits (l.take w)) with
    | none => none
    | some a => (decFuel f (l.drop w)).map (a :: ·)

/-- Decode a whole bit string (fuel = its length is enough when `w ≥ 1`). -/
def decWord (l : List Bool) : Option (List α) := decFuel w dec l.length l

theorem decFuel_encWord (hw : 1 ≤ w) (hdec : ∀ a, dec (idx a) = some a)
    (hbound : ∀ a, idx a < 2 ^ w) :
    ∀ (word : List α) (f : Nat), word.length ≤ f →
      decFuel w dec f (encWord w idx word) = some word := by
  intro word
  induction word with
  | nil => intro f _; cases f <;> simp [decFuel, encWord]
  | cons a word ih =>
    intro f hf
    cases f with
    | zero => simp at hf
    | succ f =>
      have hlen : (encLetter w idx a).length = w := toBits_length _ _
      have hne : encWord w idx (a :: word) ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [encWord_length] at this
        have hpos : 0 < w * (a :: word).length := Nat.mul_pos hw (by simp)
        simp only [List.length_nil] at this
        omega
      simp only [decFuel, hne, if_false]
      have hc : encWord w idx (a :: word) = encLetter w idx a ++ encWord w idx word := by
        simp [encWord, List.flatMap_cons]
      have htake : (encWord w idx (a :: word)).take w = encLetter w idx a := by
        rw [hc]; exact List.take_left' hlen
      have hdrop : (encWord w idx (a :: word)).drop w = encWord w idx word := by
        rw [hc]; exact List.drop_left' hlen
      rw [htake, hdrop, encLetter, ofBits_toBits, Nat.mod_eq_of_lt (hbound a), hdec a]
      simp only [Option.map]
      rw [ih f (by simp only [List.length_cons] at hf; omega)]

theorem decWord_encWord (hw : 1 ≤ w) (hdec : ∀ a, dec (idx a) = some a)
    (hbound : ∀ a, idx a < 2 ^ w) (word : List α) :
    decWord w dec (encWord w idx word) = some word := by
  apply decFuel_encWord w idx dec hw hdec hbound
  rw [encWord_length]
  calc word.length = 1 * word.length := by omega
    _ ≤ w * word.length := Nat.mul_le_mul_right _ hw

theorem encWord_injective (hw : 1 ≤ w) (hdec : ∀ a, dec (idx a) = some a)
    (hbound : ∀ a, idx a < 2 ^ w) {u v : List α}
    (h : encWord w idx u = encWord w idx v) : u = v := by
  have hu := decWord_encWord w idx dec hw hdec hbound u
  have hv := decWord_encWord w idx dec hw hdec hbound v
  rw [h] at hu
  rw [hu] at hv
  exact Option.some.inj hv

/-- Width zero is refused for words: one letter and two copies of it get the same code. -/
theorem width_zero_collapses (a : α) :
    ¬ (∀ u v : List α, encWord 0 idx u = encWord 0 idx v → u = v) := by
  intro h
  have := h [a] [a, a] (by simp [encWord, encLetter, toBits])
  simp at this

theorem encWord_nil : encWord w idx ([] : List α) = [] := rfl

/-- Two separated marks as digits: relabelling the digits injectively keeps the code injective. -/
theorem encWord_marks_injective {β : Type} (e : Bool → β) (he : ∀ x y, e x = e y → x = y)
    (hw : 1 ≤ w) (hdec : ∀ a, dec (idx a) = some a) (hbound : ∀ a, idx a < 2 ^ w)
    {u v : List α} (h : (encWord w idx u).map e = (encWord w idx v).map e) : u = v := by
  apply encWord_injective w idx dec hw hdec hbound
  have hinj : ∀ l l' : List Bool, l.map e = l'.map e → l = l' := by
    intro l
    induction l with
    | nil => intro l' h'; cases l' with
      | nil => rfl
      | cons _ _ => simp at h'
    | cons x l ih => intro l' h'; cases l' with
      | nil => simp at h'
      | cons y l' =>
        simp only [List.map_cons, List.cons.injEq] at h'
        rw [he x y h'.1, ih l' h'.2]
  exact hinj _ _ h

end OmegaCodex.Computation.BinaryCoding
