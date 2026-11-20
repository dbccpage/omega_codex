## 1. Existing result reused

**Yes. Two cue sequences can have the same present tally and give different answers to the same later request.** In the protocol below, the tally says “one `dum`.” Asking for `ta, ta` succeeds on one sequence and returns `unavailable` on the other. Preserving the answer to **every** request of length at most two costs exactly **three supplementary symbols, or two fixed bits**. The encoder attains that cost without seeing the later request, the tally, or the target profile.

**Source receipt — CHECKED · STRUCTURAL RESULT.** These are readings of the supplied excerpts, not fresh builds. Main is `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`; local N3 is `c3704b8b25726fa76f0a38dc76125383991a94d9`.

| Pin and path | Result reused |
|---|---|
| Main, `lean4/SideRecordMinimum.lean` | `side_bits_iff` gives the exact fixed-width criterion for an unrestricted side encoder. `cube`, `ones`, `cube_maxMult`, and `cube_minSideBits` supply the three-bit carrier, its tally, and the existing count for recovering the whole row. |
| Main, `lean4/WitnessedDifference/SequentialRetention.lean` | `adequate_iff_proper` tests a summary of an **earlier observation**, not a function of whatever the decoder eventually sees. `lookup_decodes` supplies the shared decoder on listed inputs. |
| Main, `lean4/Reasoning/ReportDescent.lean` and `lean4/Reasoning/ReportClosure.lean` | `descends_iff_fibre_constant` gives the collision criterion for the stated integer readout interface; `closure_iff` makes the obstruction relative to the chosen reports. |
| Local N3, `lean4/WitnessedDifference/ResidueRefinement.lean`, lines 3145–3372 | `continuation_descends_iff_fibre_constant`, `recoversContinuation_iff_joint_fibre_constant`, and `continuation_channel_lower_bound` concern supplied Boolean permission profiles. `threeState_continuation_recovery_exact_min` attains three symbols on its fixture. The accompanying record is `dag/derivations/08_spine/der_15022_continuation_recovery.md`. |

## 2. Precise missing connection

N3 takes a table of permissions as input. Here the input is instead an **operation**: requesting a syllable either advances the cue sequence or ends the trial as unavailable. From that operation we derive the table, its equivalence classes, and an update rule for the retained answers.

The rule has a practical meaning. Someone holding the depth-\((k+1)\) profile need not reconstruct the source sequence to answer what remains after requesting `ta`. To answer a remaining word \(w\), read the old entry for `ta` followed by \(w\). What needs separate work is showing that an encoder with the specified earlier access can deliver such a profile at the counting bound.

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Status and contribution |
|---|---|
| Three-position cue sequence \(s=(a,b,d)\); `ta` \(=0\), `dum` \(=1\) | **CHOSEN.** The eight rows are a finite test domain. A request is one operation in this model; counting requests is not measuring presence. |
| Request \(u\), transition \(T_u\), stopped state \(\bot\) | **CHOSEN.** If \(u=a\), rotate to \((b,d,a)\); otherwise go to \(\bot\). Every request at \(\bot\) stays there. Stopping ends this trial, not every trial on the device. |
| Outcome and question family \(\mathcal C_{\le k}\) | **CHOSEN.** A word returns `ok` if all requests succeed, `unavailable` otherwise. The empty word returns `ok` on a live state and `unavailable` at \(\bot\). All binary words of length at most \(k\) are fixed before encoding; each is evaluated from the same starting state. The worked horizon is \(k=2\). |
| \(\Pi_k\), equivalence \(\sim_k\), and residual profile | **FORCED_FROM**(transition, terminal outcome, question family). \(\Pi_k(z)[w]=\operatorname{result}(w,z)\); \(z\sim_k z'\) means pointwise equality. The residual after \(u\) reads the entries indexed by \(uw\). |
| Original report \(q=a+b+d\); earlier observation \(O_1=(a,d)\) | **CHOSEN.** A tally is retained separately. The side encoder reads only the first and last load symbols. It does not read the middle symbol, tally, profile, or later question. |
| Retention task, comparison class, cost | **CHOSEN.** Answer every listed word exactly from \(q\) and one deterministic fixed-width message \(\tau(O_1)\). The decoder and codebook are shared and unpriced. The request is supplied at decoding. No extra information arrives through timing, retries, message length, or other channels. No receiving-clock rate is asserted. |
| Faithful loading and phenomenal identification | **OWED** for an application to an actual exercise. A correct codebook does not establish that the load readings came from the claimed act or identify its particular manner of being present. |

**Composition — PROVED · STRUCTURAL RESULT, on paper.** For live and stopped states alike,
\[
z\sim_{k+1}z'
\quad\Longleftrightarrow\quad
\operatorname{result}(\epsilon,z)=\operatorname{result}(\epsilon,z')
\ \land\ 
\forall u\in\{0,1\},\ T_u(z)\sim_k T_u(z').
\]
In particular, an operation cannot succeed on just one of two depth-\((k+1)\)-equivalent states: the one-letter word would separate them. When it succeeds on both, their successors agree at depth \(k\).

## 4. Proof or counterexample

**Proof of composition.** For every word \(w\),
\[
\operatorname{result}(uw,z)=\operatorname{result}(w,T_u(z)).
\]
This holds on a mismatch too: both sides return `unavailable`. If \(|w|\le k\), then \(uw\) is an entry in the old profile, giving the forward direction. Conversely, every word of length at most \(k+1\) is either empty or has a first request \(u\) and a suffix of length at most \(k\). The two terms on the right of the equivalence cover exactly those cases.

**Worked protocol — CHECKED · STRUCTURAL RESULT, by hand.** The table lists **all** successful nonempty words through depth two. Every other listed request returns `unavailable`. The side code is computed from \(O_1\) alone: equal endpoints give `00`, endpoints \(01\) give `01`, and endpoints \(10\) give `10`.

| Loaded row | Tally \(q\) | Encoder sees \(O_1\) | Successful one-letter word | Successful two-letter word | Side code |
|---|---:|---|---|---|---|
| 000 | 0 | 00 | 0 | 00 | `00` |
| 001 | 1 | 01 | 0 | 00 | `01` |
| 010 | 1 | 00 | 0 | 01 | `00` |
| 011 | 2 | 01 | 0 | 01 | `01` |
| 100 | 1 | 10 | 1 | 10 | `10` |
| 101 | 2 | 11 | 1 | 10 | `00` |
| 110 | 2 | 10 | 1 | 11 | `10` |
| 111 | 3 | 11 | 1 | 11 | `00` |

The live depth-zero class contains all eight rows. At depth one the classes are the two first-symbol classes. At depth two they are
\[
\{000,001\},\quad\{010,011\},\quad\{100,101\},\quad\{110,111\}.
\]
The stopped state is a separate class already at depth zero and is not an initial load row.

**Separating continuation.** Rows \(001\) and \(010\) both report \(1\). Both accept the first `ta`. Their successors are \(010\) and \(100\), respectively: the next `ta` succeeds only on the first. Thus the tally fails even on two cases that agree on **every one-request test**. Exact depth-two recovery from the tally alone is **REFUTED · STRUCTURAL RESULT**.

**Exact retention — PROVED · STRUCTURAL RESULT, on paper.** In tally order \(0,1,2,3\), the distinct depth-two profile counts are \(1,3,3,1\). In fact, *within a tally fibre*, recovering the first two symbols also determines the third by subtraction. This is why the existing cube count applies; there is no new counting theorem here. Instantiating `side_bits_iff` with the seven-entry profile gives
\[
 b_{\min}=\min\{b:3\le 2^b\}=2,\qquad 2^1<3\le 2^2.
\]
That lower bound applies also to the restricted encoder. Attainment under the restriction does **not** follow from `sideIndex`: that construction can inspect the source and target. Instead, use the endpoint code in the table. In each of the two three-profile fibres the codes `00`, `01`, `10` occur once each. The decoder looks up the row with the delivered tally and code, then tests the requested word against the successful words in that row. An unused key is a lookup failure, not the outcome `unavailable`.

In `SequentialRetention` terms, the side summary is \(\tau(a,d)\); the decoder reads it with \(q\) to obtain the whole profile. Equivalently, on the product of rows and listed questions, the later input is \((q,w)\) and the query is \(\operatorname{result}(w,s)\). Every word is offered on every row, so answering all such queries and recovering the finite profile are equivalent. For comparison, depths zero and one cost zero and one fixed side bits respectively: at depth one keep the first load symbol, and tally \(1\) has rows with both first symbols.

**Strongest access objection.** What if the encoder read only the first symbol and the purported last-symbol reading was reconstructed afterward? Then \(001\) and \(010\) give the *same encoder input*, the same tally, and different answers to `ta, ta`. No width of message computed from that first symbol can repair the collision. The endpoint reading is a substantive acquisition term, not bookkeeping.

**Proposed Lean 4.33 proof text — NOT RUN.** The two imports are the core-only modules at the main pin. No N3 branch import is needed.

```lean
import SideRecordMinimum
import WitnessedDifference.SequentialRetention

namespace T02Cue

structure Tape where
  a : Bool
  b : Bool
  d : Bool
  deriving DecidableEq

inductive Out where
  | ok
  | unavailable
  deriving DecidableEq

def step (u : Bool) : Option Tape → Option Tape
  | none => none
  | some s =>
    if u = s.a then some ⟨s.b, s.d, s.a⟩ else none

def result : List Bool → Option Tape → Out
  | [], z => if z.isSome then .ok else .unavailable
  | u :: w, z => result w (step u z)

def Same (k : Nat) (x y : Option Tape) : Prop :=
  ∀ w : List Bool, w.length ≤ k → result w x = result w y

theorem residual {k : Nat} {x y : Option Tape}
    (h : Same (k + 1) x y) (u : Bool) :
    Same k (step u x) (step u y) := by
  intro w hw
  have hl : (u :: w).length ≤ k + 1 := Nat.succ_le_succ hw
  exact h (u :: w) hl

theorem same_succ {k : Nat} {x y : Option Tape} :
    Same (k + 1) x y ↔
      result [] x = result [] y ∧ ∀ u, Same k (step u x) (step u y) := by
  constructor
  · intro h
    exact ⟨h [] (Nat.zero_le _), residual h⟩
  · intro h w hw
    cases w with
    | nil => exact h.1
    | cons u w => exact h.2 u w (Nat.le_of_succ_le_succ hw)

def asTape : List Bool → Option Tape
  | [a, b, d] => some ⟨a, b, d⟩
  | _ => none

def rows := SideRecordMinimum.cube.filterMap asTape
def report (s : Tape) := SideRecordMinimum.ones [s.a, s.b, s.d]
def early (s : Tape) : Bool × Bool := (s.a, s.d)

def tag : Bool × Bool → Nat
  | (false, true) => 1
  | (true, false) => 2
  | _ => 0

def tests : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true],
   [true, false], [true, true]]

def profile (s : Tape) : List Out :=
  tests.map fun w => result w (some s)

-- Independent expected outputs, not just distinct profile keys.
def expected2 (s : Tape) (w : List Bool) : Out :=
  if w = [] ∨ w = [s.a] ∨ w = [s.a, s.b] then .ok else .unavailable

theorem entries :
    ∀ s ∈ rows, ∀ w ∈ tests, result w (some s) = expected2 s w := by
  decide

theorem classes :
    ∀ s ∈ rows, ∀ t ∈ rows,
      profile s = profile t ↔ (s.a, s.b) = (t.a, t.b) := by
  decide

theorem count_profiles :
    SideRecordMinimum.maxMult rows report profile = 3 := by decide

theorem side_width (b : Nat) :
    (∃ side, SideRecordMinimum.SideBitsRecover rows report profile b side) ↔
      3 ≤ 2 ^ b := by
  rw [SideRecordMinimum.side_bits_iff, count_profiles]

theorem tag_range (a d : Bool) : tag (a, d) < 3 := by
  cases a <;> cases d <;> decide

open WitnessedDifference.SequentialRetention

theorem early_ok : Adequate rows early report profile tag := by decide

theorem shared_table :
    ∀ s ∈ rows, lookup rows early report profile tag
      (tag (early s)) (report s) = some (profile s) :=
  lookup_decodes rows early report profile tag early_ok

#print axioms same_succ
#print axioms entries
#print axioms side_width
#print axioms shared_table

end T02Cue
```

## 5. Actual verification evidence

- **Paper receipt:** Eight initial rows, seven questions per row. The empty request succeeds on each row; the table gives the successful word at each positive length and thereby specifies all 56 entries. The separating pair, four classes, fibre counts, endpoint code, and integer width inequality were checked by hand. The prefix decomposition is a paper proof for each finite horizon, not an extrapolation from those entries.
- **Source receipt:** The supplied `AGENTS.md`, main-module text, N3 excerpt, and N3 derivation record were read. The N3 record reports dependency bounds within `{propext, Quot.sound}` and prior checks for its own statements. Those are not results for this proof text. The supplied G07 audit is secondary to the pinned declarations used above. `CONTRIBUTING.md`, unexcerpted files, and checkout state: **NOT_INSPECTED**.
- **Execution:** Lean elaboration, kernel build, dependency printout, Rust tests, mutation tests, and shell commands: **NOT RUN**. Actual dependencies of the proposed text: unavailable. Repository integration: **NOT_IMPLEMENTED** by this call. No edits, pilot, delegated calls, or repair calls. Spend, elapsed time, and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

Jeremy’s starting proposal concerns **naming or distinguishing as it occurs**, including its particular manner of being present. On route P, hearing `ta, ta` *as a correction* rather than rehearsing those syllables can be the experiential starting term of a case, **ASSUMED · PHENOMENAL STARTING TERM** if supplied by the person exercising it. The successful two-letter word does not supply that term. Reading its record afterward is another possible act, not participation in the earlier correcting.

Route U offers a serious alternative: give the operation and its replacement tests priority **in the order of specification**, before a physical or phenomenal reading. Replacing the second `ta` with `dum` exchanges which of the two tally-one rows accepts the request. That constrains a structural role. Whether it constrains an independently identifiable manner of hearing a correction is a **CONJECTURE · BRIDGE CLAIM**, **NOT_PROVED** here. Route D would need a reason to identify such a manner from terms not already given experiential meaning; the prefix rule does not provide one.

A presented silence, the absence of a specified acknowledgement on a trial, a missing log, and a proposed absence of experience are different claims. Neither a cue word nor a new name establishes that its purported exercise occurred. Nothing in the bit count measures felt unity or personal continuity. Jeremy’s objection to AGI/ASI as undefined absolutes concerns those notions themselves, not just their certification; it is his stated position, not a consequence of this result.

**Stopping verdict:** Keep the operational theorem and the restricted encoder. Recovery through the tally alone is **NOT_DERIVABLE_UNDER_STATED_TERMS**; recovery through the enriched record is exhibited. Stop at this continuation family.

**One bounded next action:** If separately authorized, replay this single proof text against the main pin, retaining the exact checker hash, the 56-entry functional check, actual kernel output, and dependency printout before using it as a dependency.

**Executive handoff.** Jeremy, a tally can preserve how many times a syllable was loaded while losing whether a second `ta` can follow the first. We can say both what must be retained and how to retain it: three side symbols suffice, computed from the first and last load readings before the question arrives. The update rule is to read the old answer for the requested prefix followed by the remaining word. The counting theorem already exists; the contribution here is deriving its target from the cue operation and meeting its bound with the encoder’s actual inputs. That settles a question about what the record lets someone answer next, not how saying or hearing the syllable was present to them.