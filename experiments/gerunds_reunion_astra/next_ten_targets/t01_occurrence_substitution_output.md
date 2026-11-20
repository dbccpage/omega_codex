## 1. Existing result reused

**A report can stand in at a later use of an exercise without standing in for the exercise itself.** A copied reference can still refer to the source. A reader can use the copy to choose the same next action that a source-based comparison would choose. Neither fact makes the reading a second execution of the source, or lets the reader use the reading as the middle exercise of a composition that requires the source.

The relevant repository pin is `dbccpage/omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`. The following are **CHECKED against the supplied source text | STRUCTURAL RESULT**, not fresh kernel checks.

| Pinned path | Declaration and use |
|---|---|
| `lean4/OccurrenceLadder.lean` | `EvModel` supplies `Occurred`; it does not infer occurrence from a description. `reread_makes_observable_retroactively` changes current decodability while leaving the log fixed. `WitnessedAt` and `witnessedAt_persists` concern the readout in the event-time receipt. Updating a readout in this module is not the introduction of an exercised reading in the model below. |
| `lean4/WitnessedDifference/SequentialRetention.lean` | `Adequate`, `adequate_iff_decoder`, and `lookup_decodes` give the exact criterion and a lookup decoder when a retained summary is used with a later input. This is the substitution criterion once the source, delivered input, and continuation have been identified. |
| `lean4/Reasoning/ReportDescent.lean` | `descends_iff_fibre_constant` gives the finite-index, integer-readout version; `answers_iff_joint_descent` includes side memory. |
| `lean4/Reasoning/ReportClosure.lean` | `residue_iff` makes a collision relative to the declared report family; `faithful_report` concerns carrying the specified readout, not the truth of testimony. |

## 2. Precise missing connection

**What is proposed here:** a local binding rule that survives retention, delivery, and the introduction of a reader, together with an adapter from a *delivered quotation* to `adequate_iff_decoder`. The binding rule answers **which exercise** is being used. The decoder theorem answers **what the available data suffice to do**. Neither answer supplies the other.

The main route is **P — ASSUMED | PHENOMENAL STARTING TERM**. The starting term is *this distinguishing, thus*: the exercise includes its particular manner of being present. The handle is introduced **at** that exercise. There is no object or owner argument to naming. For the worked example only, G02 supplies a narrower starting meaning: one aspect stands out with another still given as foil in that exercise. A public choice of slot does not supply this premise.

**Provenance.** Jeremy proposed the starting meaning; sitting and being Jeremy is his **FIRST-PERSON ANCHOR** (**CHECKED as attribution**, not tested here). The bound-handle proposal came from assistants. The selective example and the identical-middle correction come from the supplied `experiments/gerunds_reunion_astra/G02_output.md` and `G03_addendum_output.md`; `G04_output.md` supplies the earlier restricted-input control. The historical Track P proposal is unattributed. Commentary attributed to Claude Fable 5.2 is not repository evidence. Jeremy’s objection to AGI and ASI as undefined absolutes concerns the notions themselves, not just their certification; it is his position, not a theorem of this packet.

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Choice or derivation; contribution | Evidence and role |
|---|---|---|
| Local block \(\Gamma\), `Entry`, `push`, scoped `Ref` | **CHOSEN** host. Start empty; extend at a supplied exercise of naming or reading. Old positions embed by `some`; the new position is `none`. One unit is one undecomposed exercise in this model, not a magnitude. | ASSUMED · STRUCTURAL RESULT |
| Live handle environment \(\eta\), new binding, capture-avoiding reindexing \(f,g\) | **CHOSEN** binding terms; \(g(f(h))=h\) on live handles. The denotation after renaming and the distinction between old and new sites are **FORCED_FROM**(binding, reindexing, `push`). | PROVED on paper · STRUCTURAL RESULT |
| Optional articulation, quotation, `Kept`, `Delivered`, literal | **CHOSEN** stages. Quotation retrieves an offered articulation or has no result. Retention and delivery preserve its model link and body without extending the block. A literal needs no source link. | ASSUMED formation terms; PROVED copy law · STRUCTURAL RESULT |
| \(X,s,A,\rho,v,\ell,K\) | **CHOSEN** finite list of uses, source reference, offered words, actual delivered copy, public view, later input, and direct continuation. The report-side operation gets **only** \(v(\rho.\mathrm{body})\) and \(\ell\), with a fixed codebook. Include any accessible timing, provenance, or other side data in these inputs if they can vary and be used. | ASSUMED · STRUCTURAL RESULT |
| Linked delivery and articulation accuracy | **CHOSEN** on the linked domain: the source was exercised, offered these words, and its retained articulation was handed over. Accuracy about a source figure is a **separate** term. Independent grounds for either in an actual case are **OWED**. | ASSUMED · STRUCTURAL RESULT for the delivery equations; ASSUMED · BRIDGE CLAIM for source-manner use |
| Selective warrant, independent slot alignment, current comparison | **CHOSEN** for the example. Which next branch to take is **FORCED_FROM**(two licensed directions, alignment, branch rule). Participation in the earlier exercise, fuller particular character, felt unity, and personal continuity are **OWED** beyond those terms. | ASSUMED · PHENOMENAL STARTING TERM; ASSUMED · BRIDGE CLAIM for the interpretation of agreement |

**Source/reference statement.** Write \(s=\eta(h)\). In the renamed environment \(\eta\circ g\), the handle \(f(h)\) denotes \(s\). If the offered articulation at \(s\) is \(p\), quoting, retaining, and delivering via that handle yields a model copy with link \(s\) and body \(p\). If no articulation was offered, there is no such quotation. In a block extended by a reading, the old reference still retrieves the old entry under its embedding; the handle introduced at the reading denotes a different site. All comparisons of positions are scoped. To place independent instances side by side, use disjointly tagged blocks, not equality of their local indices.

**Substitution statement.** Fix one block and a finite list \(X\) of uses. For each listed \(x\), the source \(s_x\) offers \(A_x\) and its shipment equals the delivered \(\rho_x\). Let \(K_x=K(s_x,\ell_x)\) be the independently specified direct outcome. Then
\[
\begin{aligned}
&\exists d,\quad \forall x\in X,\quad
 d\bigl(v(\rho_x.\mathrm{body}),\ell_x\bigr)=\mathrm{some}(K_x)\\
&\quad\Longleftrightarrow\quad
 \forall x,y\in X,\quad
 v(A_x)=v(A_y)\ \land\ \ell_x=\ell_y\ \Longrightarrow\ K_x=K_y .
\end{aligned}
\]
The public-view and later-input types have decidable equality for the lookup construction. The outcome can include a next action, a changed state component, or “splice blocked.” A *decoded* blocked outcome is distinct from `none` for an unrecognised decoder input. The equivalence concerns existence of a decoder. A **specified** decoder must also return the direct outcome on each attained input. Effects omitted from the outcome are not claimed preserved.

Construction order is for scope, not a clock. Delivery is stipulated here. If the supplied stationary **PHYSICAL BENCHMARK** is used for delivery, the two planet-hours are dwell on \([t_1,t_2]\); the steady path selects ship emissions on \([t_1-\mathcal T,t_2-\mathcal T]\). The rate scale gives 40 Julian years in V (\(R=175{,}320\)) or 40 hours in H (\(R=20\)); path delay and clock origins set the offset. Reunion totals retain the respective travel contributions \(2\,\mathrm h+T_P\) and \(R(2\,\mathrm h)+T_M\). None of that calibration enters substitution. No bandwidth or elapsed-time bound, phase, weighting law, or action boundary term is used.

## 4. Proof or counterexample

**Reference proof — PROVED | STRUCTURAL RESULT.** Lookup after renaming gives \(\eta(g(f(h)))=\eta(h)\). Quotation consults the entry at that position, not the spelling of \(h\). The retaining and delivering operations return data indexed by the *same* block; neither has an exercise-extension step. On extension, the entry at `some s` is the old entry at `s`. In particular, after two separately exercised readings of the same words, the first position in the twice-extended block is `some none`, and the second is `none`. They differ even if both readings offered identical articulations. This argument uses **two exercised introductions**, not two fresh spellings.

**Substitution proof — PROVED | STRUCTURAL RESULT.** Successful linked shipment gives \(\rho_x.\mathrm{body}=A_x\) on each listed use. Replace the body by \(A_x\) in the left side. The right side is now exactly `Adequate X A ℓ (fun x => Kₓ) v`. For necessity, apply the same decoder to the two equal inputs. For sufficiency, `lookup_decodes` uses the first listed use with the given pair of inputs. Such a use exists on each attained pair, and adequacy makes its outcome equal to the required one. This lookup needs the agreed table if used operationally. The new step is the source and delivery accounting, not the fibre argument.

### Worked example: choosing a next display versus authorising a splice

Fix the slot alignment before any accent is assigned. Let \(u\) be a naming at which left stands out. Let \(v,r,v'\) be three exercised readings of the **same card text**. Stipulate the selective premises in the table, including a still-given foil. A later comparison has an independently supplied anchored figure \(b\). Its next action is to keep the display order for agreement and request a slot swap for crossing. Requesting a slot swap is not an assertion about how the next display will look.

| Source site | Figure | Delivered public words | Next if \(b=L\) | Next if \(b=R\) | May start a leg requiring exactly \(v\)? |
|---|---|---|---|---|---|
| \(u\), naming | L | `ell` | keep | swap | no |
| \(v\), reading | R | `arr` | swap | keep | yes |
| \(r\), another reading | R | `arr` | swap | keep | no |
| \(v'\), rereading with changed accent | L | `ell` | keep | swap | no |

**Preserving.** Code \(L=0,R=1\), and keep \(=0\), swap \(=1\). The decoder returns \(b\) for `ell` and \(1-b\) for `arr`. This gives the displayed direct action in all eight entries. The keys are **not** unique per source: \(v\) and \(r\) share a key for each \(b\). The current act of reading the delivered words is a further site; it is not an input purporting to be \(v\).

**Failing — REFUTED | STRUCTURAL RESULT** for substitution in the splice guard through these same public inputs. At \(b=R\), \(v\) and \(r\) both give (`arr`, \(R\)); the guard must return yes for \(v\) and no for \(r\). No function on that input does both. A transported, usable source reference can repair this *reference* query. It need not repair any other query.

The distinction matters numerically for G03 as well. Take an endpoint \(w\) with figure R. With slot-to-same-slot maps, \(u\to v\) and \(v'\to w\) both cross, but \(u\to w\) crosses too: \(1\mathbin{\mathrm{XOR}}1=0\) is the wrong calculation. The two legs do not have the same middle site. Inserting the alignment \(v\to v'\), also crossed, gives \(1\mathbin{\mathrm{XOR}}1\mathbin{\mathrm{XOR}}1=1\). A later reader **can** compute about the original middle exercise using two linked references to \(v\). That is different from taking the reader’s new exercise as the middle one.

### Lean 4.33 proof text — `NOT RUN`

The sole project import is the supplied core-only `SequentialRetention` module. The four row names in the fixture tabulate positions of the stipulated local block, not a catalogue required before naming.

```lean
import WitnessedDifference.SequentialRetention

set_option autoImplicit false

namespace T01
open WitnessedDifference.SequentialRetention

inductive Act (P : Type) where
  | naming
  | reading (words : P)

structure Entry (P : Type) where
  act : Act P
  art : Option P

structure Terms (P : Type) where
  S : Type
  entry : S → Entry P

structure Ref {P : Type} (g : Terms P) where
  pos : g.S

variable {P : Type} {G : Terms P}

def empty (P : Type) : Terms P := ⟨Empty, Empty.elim⟩

def push (g : Terms P) (a : Entry P) : Terms P where
  S := Option g.S
  entry := fun
    | none => a
    | some s => g.entry s

def here (g : Terms P) (a : Entry P) : Ref (push g a) := ⟨none⟩
def up (a : Entry P) (r : Ref G) : Ref (push G a) := ⟨some r.pos⟩

def bindAt {H : Type} (env : H → Ref G) (a : Entry P) :
    Option H → Ref (push G a)
  | none => here G a
  | some h => up a (env h)

theorem up_entry (a : Entry P) (r : Ref G) :
    (push G a).entry (up a r).pos = G.entry r.pos := rfl

theorem old_ne_here (a : Entry P) (r : Ref G) : up a r ≠ here G a := by
  intro e
  have h : (some r.pos : Option G.S) = none :=
    congrArg (fun t : Ref (push G a) => t.pos) e
  cases h

def readEntry (p : P) (a : Option P) : Entry P := ⟨.reading p, a⟩

theorem two_readings (g : Terms P) (p : P) (a b : Option P) :
    up (readEntry p b) (here g (readEntry p a)) ≠
      here (push g (readEntry p a)) (readEntry p b) :=
  old_ne_here (readEntry p b) (here g (readEntry p a))

structure Sheet {P : Type} (g : Terms P) where
  link : Option (Ref g)
  body : P

structure Kept {P : Type} (g : Terms P) where
  sheet : Sheet g

structure Delivered {P : Type} (g : Terms P) where
  sheet : Sheet g

def literal (g : Terms P) (p : P) : Sheet g := ⟨none, p⟩
def retain (s : Sheet G) : Kept G := ⟨s⟩
def deliver (k : Kept G) : Delivered G := ⟨k.sheet⟩

def quoteAt (r : Ref G) : Option (Sheet G) :=
  (G.entry r.pos).art.map (fun p => ⟨some r, p⟩)

def ship (r : Ref G) : Option (Delivered G) :=
  (quoteAt r).map (fun s => deliver (retain s))

theorem ship_at (r : Ref G) (p : P) (hp : (G.entry r.pos).art = some p) :
    ship r = some (deliver (retain (⟨some r, p⟩ : Sheet G))) := by
  simp [ship, quoteAt, hp]

theorem source_reference {H J : Type} (env : H → Ref G)
    (f : H → J) (back : J → H) (cancel : ∀ i, back (f i) = i) (i : H) :
    env (back (f i)) = env i ∧
    ∀ p, (G.entry (env i).pos).art = some p →
      ship (env (back (f i))) =
        some (deliver (retain (⟨some (env i), p⟩ : Sheet G))) := by
  refine ⟨congrArg env (cancel i), ?_⟩
  intro p hp
  rw [cancel i]
  exact ship_at (env i) p hp

theorem substitution {I Z L O : Type} [DecidableEq Z] [DecidableEq L]
    (xs : List I) (src : I → Ref G) (a : I → P) (box : I → Delivered G)
    (ha : ∀ x, x ∈ xs → (G.entry (src x).pos).art = some (a x))
    (hs : ∀ x, x ∈ xs → ship (src x) = some (box x))
    (view : P → Z) (later : I → L) (k : Ref G → L → O) :
    (∃ d : Z → L → Option O, ∀ x, x ∈ xs →
      d (view (box x).sheet.body) (later x) = some (k (src x) (later x))) ↔
    Adequate xs a later (fun x => k (src x) (later x)) view := by
  have hb (x : I) (hx : x ∈ xs) : (box x).sheet.body = a x := by
    have he := Option.some.inj
      ((hs x hx).symm.trans (ship_at (src x) (a x) (ha x hx)))
    exact congrArg (fun t : Delivered G => t.sheet.body) he
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h
    apply adequate_of_decoder xs a later (fun x => k (src x) (later x)) view d
    intro x hx
    rw [← hb x hx]
    exact hd x hx
  · intro h
    obtain ⟨d, hd⟩ :=
      (adequate_iff_decoder xs a later (fun x => k (src x) (later x)) view).mp h
    refine ⟨d, ?_⟩
    intro x hx
    rw [hb x hx]
    exact hd x hx

inductive Row where | u | v | twin | turn
inductive Txt where | card | ell | arr
  deriving DecidableEq

def note : Row → Txt
  | .v => .arr
  | .twin => .arr
  | _ => .ell

def mode : Row → Act Txt
  | .u => .naming
  | _ => .reading .card

def cardScope : Terms Txt := ⟨Row, fun i => ⟨mode i, some (note i)⟩⟩
def atRow (i : Row) : Ref cardScope := ⟨i⟩
def inbox (i : Row) : Delivered cardScope :=
  deliver (retain (⟨some (atRow i), note i⟩ : Sheet cardScope))

theorem card_link (i : Row) : ship (atRow i) = some (inbox i) := rfl

def decode : Txt → Bool → Option Bool
  | .card, _ => none
  | .ell, b => some b
  | .arr, b => some (!b)

def nextFlag : Row → Bool → Bool
  | .v, b => !b
  | .twin, b => !b
  | _, b => b

theorem card_preserves (i : Row) (b : Bool) :
    decode (inbox i).sheet.body b = some (nextFlag i b) := by
  cases i <;> cases b <;> rfl

def atV : Row → Bool
  | .v => true
  | _ => false

theorem card_fails :
    ¬ ∃ d : Txt → Bool → Option Bool, ∀ i b,
      d (inbox i).sheet.body b = some (atV i) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have e : (some true : Option Bool) = some false :=
    (hd .v true).symm.trans (hd .twin true)
  have bad : true = false := Option.some.inj e
  cases bad

end T01
```

## 5. Actual verification evidence

- **Source receipt — CHECKED.** Read the supplied `AGENTS.md` at the main pin, its quoted contribution directions, the listed module excerpts, and the supplied G02/G03/G04 documents. The checkout, `CONTRIBUTING.md` itself, further directory instructions, and local N3 at `c3704b8b25726fa76f0a38dc76125383991a94d9` were **NOT_INSPECTED**.
- **Paper receipt — CHECKED | STRUCTURAL RESULT.** Compared the two decoder branches with the direct actions for the four listed sites and two later figures. For the guard, the same input requires both truth values. For the changed-middle example, the omitted alignment contributes exactly one crossing. These are checks on the declared fixture, not observations of a reader.
- **Proof dependencies.** The reference argument uses function application, equality, and the distinct `Option` constructors. The substitution argument uses the linked-shipment equations, `Option.some.inj`, `adequate_of_decoder`, and `adequate_iff_decoder`; its constructive lookup requires the two stated equality decisions. Transitive kernel dependency output, Lean build, Rust tests, and all command execution: **NOT RUN**. No checker hash or build receipt was obtained.
- Repository integration: **NOT_IMPLEMENTED**. No tracked edits, pilot, delegated model calls, or repair calls. Spend, elapsed time, and runtime configuration: **unavailable**.

## 6. Remaining interpretive obligation

**Strongest objection.** Someone could follow an instruction to select right and deliver `arr` without left having remained present as foil. Another person could read an identical literal. The decoder would compute the same branch about the *assertions*. Neither a matching source-link field nor a correct branch is independent evidence of a licensed selective exercise. Also, if reading the report changes the later figure \(b\), one cannot invoke a comparison that held \(b\) fixed to claim that this effect was preserved.

A presented blank can itself be experienced. A stipulation that no specified source reading occurred is different from missing its receipt; neither is a finding of absent experience. Likewise, distinct execution sites distinguish uses, not degrees of presence. The splice guard through the restricted public input is **NOT_DERIVABLE_UNDER_STATED_TERMS** by the displayed collision. A claim of participation in the source, or a claim ruling out other forms of access to it, is **NOT_PROVED**.

**Serious alternative U — CONJECTURE | BRIDGE CLAIM.** Give the local distinction priority **in the order of specification**, not in physical time: introduce the exercise, its references, and the contrasting actions it permits before assigning a physical or phenomenal interpretation. U retains the reference and substitution laws. Its opportunity here is to identify an asymmetry of action independently of a reported accent and show that it constrains a separately identifiable way the distinction is present. That connection is owed. P instead supplies one restricted experiential starting meaning. D would owe a derivation of a phenomenal identification from terms not already given that meaning; the card collision neither supplies nor excludes such a derivation. Different formal readings of the same table are not evidence of actual philosophical zombies.

**Stopping verdict: KEEP the scoped reference adapter; stop at the existing theorem for report sufficiency.** **One bounded next action:** when separately authorised for a tools-enabled check, check this one proof text against the pinned core-only import and collect the kernel outcome, dependency listing, and the preserving and failing fixture declarations in one receipt. Do not make the draft a dependency before that check.

### Executive handoff

A copied reference can take a later comparison back to the same source; reading the copy introduces a different site. The useful substitution is at a **specified use**. On the linked card fixture, the public words and a later figure suffice to choose the next display order. Those same inputs do not suffice to start a comparison leg that requires one particular earlier exercise. Two readings with the same words and accent give opposite answers to that guard.

Keep the local binding and delivery rule. Reuse `SequentialRetention` for sufficiency rather than adding another descent result. The remaining experiential question is what licenses the source premise that the other aspect was still given as foil. Neither the copied words nor this paper receipt supplies that premise. The Lean text has not been run.