## Result

A receiving system can **read** the old answer whenever that answer factors through the retained report. It can also **update** the answer only when the report contains enough information to define a transition that commutes with the source transition.

For Liv’s filing:

- `nextId` plus the two stance bits can read “both stand,” but cannot process `.withdraw 0`.
- `nextId` plus the current keep ID for every question is sufficient: `retain_advance` proves the required commuting square.
- At the added state `z`, the current answer is `NON_DESCENT`, but the effect of a withdrawal is not determined by old-image recovery.

No commands or proof checker were run. The reductions below are calculations from the supplied definitions.

## 1. Packet and evidence audit

| Material | Revision | Exact supplied source |
|---|---|---|
| DER-11 canonical card | `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` | `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37–48` |
| DER-11 DAG statement | same | `dag/derivation_dag.json:11374` |
| MSS reading guide | `5f82485f643f6ed0be130d170f2d2ecac7887490` | `education/003_mssn/reading_guide.md:1–43` |
| TFQ-0519 dossier | `4b4a7047869b1e378c9a4c0eeb54175c83df56a5` | `dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md:1–50` |
| Filing implementation | same excerpt revision | `fm/lean/U0/DecisionMemory.lean:1–123` |

DER-11 defines no new registered terms. It holds on `S0_lean_core_host`, the Lean constructive host supplied by OWE-01 rather than derived from an empty mark. The relevant one- or two-edge path is

\[
\text{OWE-01}\xrightarrow{\text{supplies }S0}\text{DER-05}
\xrightarrow{\text{derives}}\text{DER-11},
\]

with a direct `OWE-01 → DER-11` supplied-term edge as well.

The structured `negative_witnesses` and `counterexamples_and_excluded_scope` arrays are empty. Nevertheless, the canonical text at lines 37–48 contains an explicit excluded-scope witness:

- list \(H=[0]\);
- report and question both identity on `Nat`;
- \(d_1(n)=n\);
- \(d_2(5)=6\), with \(d_2(n)=n\) otherwise.

Both decoders are correct on \(H\), but disagree at the unattained report `5`. Thus correctness on the old image does not determine off-image behavior or future operations.

DER-11’s evidence warning is material: its Lean receipt is verified, but the registered Rust check has **no current execution receipt**. It is also marked `human_reviewed: false`.

TFQ-0519’s header records:

- stage `MSSN_SN`;
- status `OPEN_OBLIGATION`;
- UUID `26db6fbc-6946-5835-975b-48f71515ff5a`;
- parent TFQ-0518.

Its proof links point to revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`, notably:

- `retraction_transport_law` at line 101;
- `transport_off_image_underdetermined` at line 138;
- `commuting_square_preserves_transported_answer` at line 222;
- `canonical_transition_lift_commutes` at line 240;
- the Boolean preservation equivalence at line 250;
- transition counterexamples at lines 400 and 456.

Only these anchors and the dossier summary were supplied, not the complete proof-body spans. I therefore do not claim an independent replay of those proof bodies.

## 2. Participants, observations, operations, and question

Define the two questions

\[
L=\langle .liv,7,.privateReview\rangle,\qquad
T=\langle .tom,7,.privateReview\rangle.
\]

There is no encounter transcript, so no dialogue should be invented. The participant-attributed filing contents are preserved exactly:

- Liv: `.keep`;
- Tom: `.keep`;
- Liv: `.withdraw 0`.

The source question is

\[
J(h)=\texttt{joint 7 .privateReview h},
\]

meaning: do Liv and Tom both currently stand?

The retained-memory version is

\[
F_M(m)=\texttt{bothStand 7 .privateReview m}.
\]

`reads_stance` and `bothStand` at `DecisionMemory.lean:66–74` establish

\[
F_M(\texttt{retain}(h))=J(h).
\]

The permitted mathematical observations and operations are:

- `retain h`: observe `nextId = h.length` and the current keep ID for every question;
- `advance h e`: file the event, leaving the history unchanged when rejected;
- `accepts m e`: keeps are accepted; a withdrawal is accepted exactly when its citation is the current keep ID for that question;
- `update m e`: reproduce that accepted or rejected filing on retained memory.

The reading guide says `AuthorityEffect: None`. These definitions permit a mathematical replay, but do not authorize an external effect or permission to add/use `z`.

## 3. Typed old-image construction

`NON_DESCENT` is not a `Memory`, so a literal function `r : B → Memory` with `r(z)=NON_DESCENT` would be ill-typed. Use a lifted carrier

\[
A=\{\mathsf{state}(m)\mid m:\texttt{Memory}\}\cup
  \{\mathsf{NON\_DESCENT}\}.
\]

Let

\[
B=\{u(a)\mid a\in A\}\cup\{z\},
\]

where \(u\) is the left injection, and define

\[
r(u(a))=a,\qquad r(z)=\mathsf{NON\_DESCENT}.
\]

Therefore, literally,

\[
r(u(x))=x
\]

for every \(x\in A\).

Use an answer type containing `true`, `false`, and `NON_DESCENT`, and define the old report-level question

\[
F(\mathsf{state}(m))=F_M(m),\qquad
F(\mathsf{NON\_DESCENT})=\mathsf{NON\_DESCENT}.
\]

The proposed target question is

\[
F'(b)=F(r(b)).
\]

For a source history, use the translation

\[
\tau(h)=u(\mathsf{state}(\texttt{retain}(h))).
\]

Then old-image agreement is immediate:

\[
\begin{aligned}
F'(\tau(h))
 &=F(r(u(\mathsf{state}(\texttt{retain}(h)))))\\
 &=F_M(\texttt{retain}(h))\\
 &=J(h).
\end{aligned}
\]

Also, \(F'(z)=\texttt{NON\_DESCENT}\).

For an event \(e\), define the old retained-state transition

\[
T_e(\mathsf{state}(m))
 =\mathsf{state}(\texttt{update}(m,e)),\qquad
T_e(\mathsf{NON\_DESCENT})
 =\mathsf{NON\_DESCENT}.
\]

One possible target transition is

\[
\widehat T_e(u(a))=u(T_e(a)),\qquad
\widehat T_e(z)=z.
\]

It satisfies

\[
\widehat T_e\circ u=u\circ T_e.
\]

## 4. Passing replay with all current keep IDs

Histories are stored newest-first. Let

```text
agreed =
  [⟨1, 1, T, .keep⟩,
   ⟨0, 1, L, .keep⟩]
```

so chronologically Liv files `.keep` as ID 0, then Tom files `.keep` as ID 1.

Before Liv’s withdrawal:

```text
retain(agreed):
  nextId    = 2
  current L = some 0
  current T = some 1
  current q = none for other questions q

bothStand = true
```

Now use Liv’s exact filing:

```text
e = ⟨day := 2, question := L, statement := .withdraw 0⟩
```

The `2` here is the event day; the filing operation generates entry ID 2 from `nextId`.

Because `current L = some 0`, both `allowed` and `accepts` are true. Both sides produce

```text
nextId    = 3
current L = none
current T = some 1
bothStand = false
```

The inspectable proof is `retain_advance` at `DecisionMemory.lean:51–64`:

\[
\texttt{retain}(\texttt{advance}(h,e))
=
\texttt{update}(\texttt{retain}(h),e)
\]

for every history and event. In this instance,

\[
\texttt{retain}(\texttt{advance}(\texttt{agreed},e))
=
\texttt{update}(\texttt{retain}(\texttt{agreed}),e).
\]

Combining this with the target lift gives the full commuting calculation:

\[
\begin{aligned}
\widehat T_e(\tau(h))
 &=u(\mathsf{state}(\texttt{update}(\texttt{retain}(h),e)))\\
 &=u(\mathsf{state}(\texttt{retain}(\texttt{advance}(h,e))))\\
 &=\tau(\texttt{advance}(h,e)).
\end{aligned}
\]

Thus this receiver both reads and updates the answer correctly. The stronger finite-future result appears as `equal_memory_preserves_future` at lines 76–82.

## 5. Closest failure after erasing keep IDs

Erase the memory to

\[
E(h)=
\bigl(h.length,\texttt{stands}(L,h),\texttt{stands}(T,h)\bigr).
\]

Compare `agreed` with the opposite filing order:

```text
reversed =
  [⟨1, 1, L, .keep⟩,
   ⟨0, 1, T, .keep⟩]
```

Chronologically, `reversed` files Tom’s `.keep` as ID 0 and Liv’s `.keep` as ID 1.

Initially,

\[
E(\texttt{agreed})
=
E(\texttt{reversed})
=
(2,\texttt{true},\texttt{true}).
\]

But their hidden current IDs differ:

| History | Liv current ID | Tom current ID |
|---|---:|---:|
| `agreed` | `some 0` | `some 1` |
| `reversed` | `some 1` | `some 0` |

Apply the same Liv event `.withdraw 0`:

- On `agreed`, citation 0 is current, so it is accepted:
  \[
  E(\texttt{advance}(\texttt{agreed},e))
  =(3,\texttt{false},\texttt{true}).
  \]
- On `reversed`, Liv’s current keep is ID 1, so citation 0 is stale. The filing is rejected and the sheet remains unchanged:
  \[
  E(\texttt{advance}(\texttt{reversed},e))
  =(2,\texttt{true},\texttt{true}).
  \]

If a deterministic erased updater \(U_e\) existed, equal inputs would require

\[
U_e(E(\texttt{agreed}))
=
U_e(E(\texttt{reversed})).
\]

Commutation would instead require those values to be the two unequal triples above. Therefore no such updater exists.

This is exactly DER-11’s fiber criterion on the finite list
\([\texttt{agreed},\texttt{reversed}]\):

- the present answer factors through \(E\), via
  \[
  D(n,l,t)=l\land t;
  \]
- the event-specific output
  \[
  G_e(h)=E(\texttt{advance}(h,e))
  \]
  is not constant on an \(E\)-fiber.

The corresponding inspectable Lean witness is `stance_bits_lose_citation` at `DecisionMemory.lean:102–111`.

## 6. What happens at `z`?

The supplied reader and target question determine only

```text
r(z)  = NON_DESCENT
F′(z) = NON_DESCENT
```

For the explicit completion above, \(\widehat T_e(z)=z\), so the answer remains `NON_DESCENT`. But that transition is a choice, not a consequence of \(r\circ u=\mathrm{id}\).

For example, two transitions can agree everywhere on the old image:

\[
S^0_e(u(a))=S^1_e(u(a))=u(T_e(a)),
\]

while differing at \(z\):

\[
S^0_e(z)=z,\qquad
S^1_e(z)=u(x).
\]

Both satisfy the old-image commuting equation, yet their post-withdrawal answers at \(z\) can be `NON_DESCENT` and `true`, respectively. The unresolved operational term is therefore

\[
\boxed{S_e(z)=\;?}
\]

together with any policy permission required to use it.

## Conclusion

- **Read the old answer:** yes, even the stance-bit erasure can do this.
- **Update from next ID plus stance bits:** no; the two filing orders give an explicit fiber collision.
- **Update from next ID plus every current keep ID:** yes; `retain_advance` supplies the commuting transition.
- **At `z`:** the current result is `NON_DESCENT`, but the withdrawal transition is underdetermined.

Evidence still needed for a stronger repository-wide claim includes a current DER-11 Rust execution receipt, the complete pinned `ProtectedAnswerTransport.lean` proof bodies and an independent Lean replay, and a separately admitted and permission-checked transition rule for `z` and other future target operations.