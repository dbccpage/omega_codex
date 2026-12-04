import Computation.Rewriting

/-!
# A checker of the Codex's own: rewrite certificates over admitted marks

New statements for rung 7 of the Codex spine ("Own language"; exit test: the Omega engine
builds from the Codex alone). Nothing is copied from a legacy repository. The rewriting model
is that of `Computation.Rewriting` (DER-182): words are lists of marks, a rule system is a
finite list of pairs of words, `Step` replaces one occurrence of a left side by its right
side, `Reach` is its reflexive-transitive closure.

Layer: operational specification. A certificate is data; checking it is a computation; the
theorems below say what an accepted certificate shows. Nothing here is a performed
witnessing.

Section 1 (DER-702). The judgement "`s` reaches `t` under the rules `RL`" gets a certificate
syntax: a list of moves, each a rule index and an offset. `stripPrefix` matches a left side
(`stripPrefix_eq_some_iff`); `applyMove` makes one move (`applyMove_sound`,
`applyMove_complete`); `run` makes a list of moves (`run_append`); `check RL s t c` is a
`Bool`. The checker is sound (`check_sound`: an accepted certificate gives `Reach`) and
complete (`check_complete`: every `Reach` has an accepted certificate). Negative fixtures:
a move naming a rule index past the end of the list is refused (`move_past_rules_refused`),
a move at an offset where the left side does not occur is refused
(`move_wrong_offset_refused`), and a certificate that ends at another word is refused
(`wrong_target_refused`).

Section 2 (DER-703). The checker's inputs are themselves words over marks. Marks are `Nat`;
the encoding shifts every mark up by one and uses `0` as the one separator. A word list is
encoded as its words, each followed by `0` (`encodeWords`); decoding returns the list
(`decode_encodeWords`). A rule system is encoded as the word list `l1, r1, l2, r2, ...`
(`encodeRules`, `decode_encodeRules`); a certificate as the word list of moves, each move
the word `[i, k]` with both entries shifted (`encodeCert`, `decode_encodeCert`). The whole
input `(RL, s, t, c)` is one word (`encodeInput`), and the checker that reads that one word
(`checkWord`) agrees with `check` on every encoded input (`checkWord_encodeInput`), so it
too is sound and complete for encoded inputs (`checkWord_sound`, `checkWord_complete`).

Admissions: Lean 4.33 core as host (S0); marks are `Nat` (a declared mark type with decided
equality); the rule list is declared. What is not here: the Omega engine's own build, a
checker for any judgement other than reach, and a checker that checks itself. The same
checker is run outside Lean in `code/rust/src/spine/own_language.rs`.
-/

namespace OmegaCodex.Computation.ReachCertificate

open OmegaCodex.Computation.Rewriting

abbrev Word := List Nat
abbrev Rules := List (Word × Word)

/-- A move: which rule, at which offset. -/
abbrev Move := Nat × Nat

/-! ## 1. Certificates and the checker (DER-702) -/

/-- Remove `l` from the front of `w`, if `w` starts with `l`. -/
def stripPrefix : Word → Word → Option Word
  | [], w => some w
  | _ :: _, [] => none
  | a :: l, b :: w => if a = b then stripPrefix l w else none

theorem stripPrefix_eq_some_iff : ∀ (l w v : Word), stripPrefix l w = some v ↔ w = l ++ v
  | [], w, v => by simp [stripPrefix]
  | a :: l, [], v => by simp [stripPrefix]
  | a :: l, b :: w, v => by
    by_cases h : a = b
    · subst h
      simp [stripPrefix, stripPrefix_eq_some_iff l w v]
    · simp only [stripPrefix, h, if_false, List.cons_append, List.cons.injEq]
      constructor
      · intro hh; cases hh
      · intro ⟨h1, _⟩; exact absurd h1.symm h

/-- Make one move: rule `i` at offset `k`. -/
def applyMove (RL : Rules) (w : Word) (m : Move) : Option Word :=
  match RL[m.1]? with
  | none => none
  | some (l, r) =>
    match stripPrefix l (w.drop m.2) with
    | none => none
    | some v => some (w.take m.2 ++ r ++ v)

theorem applyMove_sound {RL : Rules} {w w' : Word} {m : Move}
    (h : applyMove RL w m = some w') : Step (inRules RL) w w' := by
  unfold applyMove at h
  cases hr : RL[m.1]? with
  | none => rw [hr] at h; cases h
  | some lr =>
    obtain ⟨l, r⟩ := lr
    rw [hr] at h
    dsimp only at h
    cases hs : stripPrefix l (w.drop m.2) with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      cases h
      have hd := (stripPrefix_eq_some_iff l _ v).mp hs
      refine ⟨w.take m.2, v, l, r, ?_, ?_, rfl⟩
      · exact List.mem_iff_getElem?.mpr ⟨m.1, hr⟩
      · calc w = w.take m.2 ++ w.drop m.2 := (List.take_append_drop m.2 w).symm
          _ = w.take m.2 ++ l ++ v := by rw [hd, List.append_assoc]

theorem applyMove_complete {RL : Rules} {w w' : Word} (h : Step (inRules RL) w w') :
    ∃ m : Move, applyMove RL w m = some w' := by
  obtain ⟨u, v, l, r, hin, hw, hw'⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
  refine ⟨(i, u.length), ?_⟩
  have hdrop : w.drop u.length = l ++ v := by
    rw [hw, List.append_assoc]; simp
  have htake : w.take u.length = u := by
    rw [hw, List.append_assoc]; simp
  unfold applyMove
  simp only [hi, hdrop, htake]
  rw [(stripPrefix_eq_some_iff l (l ++ v) v).mpr rfl, hw']

/-- Make a list of moves in order. -/
def run (RL : Rules) : Word → List Move → Option Word
  | w, [] => some w
  | w, m :: ms =>
    match applyMove RL w m with
    | none => none
    | some w' => run RL w' ms

theorem run_append (RL : Rules) : ∀ (w : Word) (ms ns : List Move),
    run RL w (ms ++ ns) = (run RL w ms).bind (fun x => run RL x ns)
  | w, [], ns => rfl
  | w, m :: ms, ns => by
    simp only [List.cons_append, run]
    cases applyMove RL w m with
    | none => rfl
    | some w' => exact run_append RL w' ms ns

theorem run_sound (RL : Rules) : ∀ (w t : Word) (ms : List Move),
    run RL w ms = some t → Reach (inRules RL) w t
  | w, t, [], h => by cases h; exact Reach.refl w
  | w, t, m :: ms, h => by
    simp only [run] at h
    cases hm : applyMove RL w m with
    | none => rw [hm] at h; cases h
    | some w' =>
      rw [hm] at h
      exact Reach.head (applyMove_sound hm) (run_sound RL w' t ms h)

/-- The checker: run the moves from `s` and compare with `t`. -/
def check (RL : Rules) (s t : Word) (c : List Move) : Bool :=
  match run RL s c with
  | none => false
  | some x => x == t

theorem check_true_iff (RL : Rules) (s t : Word) (c : List Move) :
    check RL s t c = true ↔ run RL s c = some t := by
  unfold check
  cases run RL s c with
  | none => simp
  | some x => simp

theorem check_sound {RL : Rules} {s t : Word} {c : List Move} (h : check RL s t c = true) :
    Reach (inRules RL) s t :=
  run_sound RL s t c ((check_true_iff RL s t c).mp h)

theorem check_complete {RL : Rules} {s t : Word} (h : Reach (inRules RL) s t) :
    ∃ c : List Move, check RL s t c = true := by
  induction h with
  | refl => exact ⟨[], (check_true_iff RL s s []).mpr rfl⟩
  | tail _ hs ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨m, hm⟩ := applyMove_complete hs
    refine ⟨c ++ [m], (check_true_iff _ _ _ _).mpr ?_⟩
    rw [run_append, (check_true_iff _ _ _ _).mp hc]
    simp [run, hm]

/-! ### Fixtures -/

/-- Swap two marks: `1 2 -> 2 1`. -/
def swapRules : Rules := [([1, 2], [2, 1])]

theorem swap_certificate_accepted : check swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)] = true := by
  decide

theorem swap_reach : Reach (inRules swapRules) [1, 2, 2] [2, 2, 1] :=
  check_sound swap_certificate_accepted

theorem move_past_rules_refused : applyMove swapRules [1, 2] (1, 0) = none := by decide

theorem move_wrong_offset_refused : applyMove swapRules [1, 2] (0, 1) = none := by decide

theorem wrong_target_refused : check swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)] = false := by
  decide

/-! ## 2. The inputs are words (DER-703) -/

/-- Shift every mark up by one, so that `0` is free as a separator. -/
def shift (w : Word) : Word := w.map (· + 1)

/-- Encode a list of words: each shifted word followed by `0`. -/
def encodeWords : List Word → Word
  | [] => []
  | w :: ws => shift w ++ 0 :: encodeWords ws

/-- Read marks up to the next `0`, unshifting them. Returns the word and the rest. -/
def readWord : Word → Option (Word × Word)
  | [] => none
  | 0 :: rest => some ([], rest)
  | (a + 1) :: rest =>
    match readWord rest with
    | none => none
    | some (w, rest') => some (a :: w, rest')

/-- Decode a list of words; fuel is the input length, which always suffices. -/
def decodeWordsFuel : Nat → Word → Option (List Word)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, x :: xs =>
    match readWord (x :: xs) with
    | none => none
    | some (w, rest) =>
      match decodeWordsFuel n rest with
      | none => none
      | some ws => some (w :: ws)

def decodeWords (w : Word) : Option (List Word) := decodeWordsFuel w.length w

theorem readWord_shift (w rest : Word) : readWord (shift w ++ 0 :: rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [shift, readWord] at ih ⊢; simp [ih]

theorem length_encodeWords_cons (w : Word) (ws : List Word) :
    (encodeWords (w :: ws)).length = w.length + 1 + (encodeWords ws).length := by
  simp [encodeWords, shift]; omega

theorem decodeWordsFuel_encode : ∀ (ws : List Word) (n : Nat),
    (encodeWords ws).length ≤ n → decodeWordsFuel n (encodeWords ws) = some ws
  | [], n, _ => by cases n <;> rfl
  | w :: ws, n, h => by
    rw [length_encodeWords_cons] at h
    match n, h with
    | 0, h => exact absurd h (by omega)
    | n + 1, h =>
      have hne : ∃ x xs, encodeWords (w :: ws) = x :: xs := by
        cases w with
        | nil => exact ⟨0, encodeWords ws, rfl⟩
        | cons a w => exact ⟨a + 1, _, rfl⟩
      obtain ⟨x, xs, hx⟩ := hne
      rw [hx]
      simp only [decodeWordsFuel]
      rw [← hx]
      simp only [encodeWords, readWord_shift]
      rw [decodeWordsFuel_encode ws n (by omega)]

theorem decode_encodeWords (ws : List Word) : decodeWords (encodeWords ws) = some ws :=
  decodeWordsFuel_encode ws _ (Nat.le_refl _)

/-- Rules as the word list `l1, r1, l2, r2, ...`. -/
def rulesToWords : Rules → List Word
  | [] => []
  | (l, r) :: rs => l :: r :: rulesToWords rs

def wordsToRules : List Word → Option Rules
  | [] => some []
  | [_] => none
  | l :: r :: ws =>
    match wordsToRules ws with
    | none => none
    | some rs => some ((l, r) :: rs)

theorem wordsToRules_rulesToWords : ∀ RL : Rules, wordsToRules (rulesToWords RL) = some RL
  | [] => rfl
  | (l, r) :: rs => by simp [rulesToWords, wordsToRules, wordsToRules_rulesToWords rs]

def encodeRules (RL : Rules) : Word := encodeWords (rulesToWords RL)

def decodeRules (w : Word) : Option Rules := (decodeWords w).bind wordsToRules

theorem decode_encodeRules (RL : Rules) : decodeRules (encodeRules RL) = some RL := by
  simp [decodeRules, encodeRules, decode_encodeWords, wordsToRules_rulesToWords]

/-- A certificate as the word list of its moves, each move the word `[i, k]`. -/
def certToWords (c : List Move) : List Word := c.map (fun m => [m.1, m.2])

def wordsToCert : List Word → Option (List Move)
  | [] => some []
  | [i, k] :: ws =>
    match wordsToCert ws with
    | none => none
    | some ms => some ((i, k) :: ms)
  | _ :: _ => none

theorem wordsToCert_certToWords : ∀ c : List Move, wordsToCert (certToWords c) = some c
  | [] => rfl
  | (i, k) :: ms => by
    show wordsToCert ([i, k] :: certToWords ms) = _
    simp [wordsToCert, wordsToCert_certToWords ms]

def encodeCert (c : List Move) : Word := encodeWords (certToWords c)

def decodeCert (w : Word) : Option (List Move) := (decodeWords w).bind wordsToCert

theorem decode_encodeCert (c : List Move) : decodeCert (encodeCert c) = some c := by
  simp [decodeCert, encodeCert, decode_encodeWords, wordsToCert_certToWords]

/-- The whole input as one word: four encoded fields, each shifted once more and closed by
`0`, so the input is itself an encoded list of four words. -/
def encodeInput (RL : Rules) (s t : Word) (c : List Move) : Word :=
  encodeWords [encodeRules RL, s, t, encodeCert c]

/-- The checker that reads one word. -/
def checkWord (input : Word) : Bool :=
  match decodeWords input with
  | some [er, s, t, ec] =>
    match decodeRules er, decodeCert ec with
    | some RL, some c => check RL s t c
    | _, _ => false
  | _ => false

theorem checkWord_encodeInput (RL : Rules) (s t : Word) (c : List Move) :
    checkWord (encodeInput RL s t c) = check RL s t c := by
  simp [checkWord, encodeInput, decode_encodeWords, decode_encodeRules, decode_encodeCert]

theorem checkWord_sound {RL : Rules} {s t : Word} {c : List Move}
    (h : checkWord (encodeInput RL s t c) = true) : Reach (inRules RL) s t :=
  check_sound ((checkWord_encodeInput RL s t c) ▸ h)

theorem checkWord_complete {RL : Rules} {s t : Word} (h : Reach (inRules RL) s t) :
    ∃ c : List Move, checkWord (encodeInput RL s t c) = true := by
  obtain ⟨c, hc⟩ := check_complete h
  exact ⟨c, (checkWord_encodeInput RL s t c).symm ▸ hc⟩

/-- The encoded input for the swap fixture, as one word. -/
theorem swap_input_word :
    encodeInput swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)] =
      [3, 4, 1, 4, 3, 1, 0, 2, 3, 3, 0, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 0] := by
  decide

theorem swap_input_word_accepted :
    checkWord [3, 4, 1, 4, 3, 1, 0, 2, 3, 3, 0, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 0] = true := by
  decide

/-- A word that is not an encoded input is refused. -/
theorem malformed_input_refused : checkWord [5, 0] = false := by decide

end OmegaCodex.Computation.ReachCertificate
