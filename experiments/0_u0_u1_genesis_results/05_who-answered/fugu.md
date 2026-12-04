## 1. OWE-05 and the evidence base

At atlas snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`, OWE-05 is **OWED / OPEN**. Its canonical span is:

- `dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md:3-13`
- SHA-256: `31983d067decc3f5b372c610cb18b483aeb87e8ad2845e6501cd4cc6ddab1b82`

The relevant negative witnesses are:

> “Two equal acceptance laws remain equal after any common law-only encoding.”  
> — line 11

> “A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.”  
> — line 12

Thus, if Tom and a motor both produce Liv’s binary record `(selected pressure, quiet bypass)`, no fixed repackaging of that record can recover which source acted. Reversal and selective disconnection can help only because they are new interventions, not post-processing of the old record.

The registered term trace is:

```text
OWE-05
  --holds_on--> pg_r_gap_diamond_to_root_terms

pg_r_gap_diamond_to_root_terms
  supplier_id = OWE-05
  status       = OPEN_PROOF_OBLIGATION
```

That is where the trace stops. The packet has `included_dependencies: []`; its depth-two cluster has `shared_terms: []` and `edges: []`. Therefore there is no shared-term dependency edge—one or two steps—to follow without inventing one. The exact missing-evidence warning is that no formal proof or discharging node exists for `pg_r_gap_diamond_to_root_terms`. The packet also says that DER-9143 is conditional on an occurrence being supplied; it does not supply the semantic occurrence licence.

### Provenance and exact spans

| Material | Revision/provenance | Relevant span |
|---|---|---|
| Guide | `5f82485f643f6ed0be130d170f2d2ecac7887490` | No guide line span was supplied |
| Repository excerpts | `4b4a7047869b1e378c9a4c0eeb54175c83df56a5` | Paths below |
| OWE-05 canonical card | snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` | `warrant_to_quantum.md:3-13` |
| Grip exercise | repository excerpt revision | `education/000_u0_eschaton/levels/06_whose_stroke_reached_me.md:5-30` |
| U1 imports, conditions, counts, and warnings | repository excerpt revision | `fm/lean/U1/README.md:5`, `:21-23`, `:42-52`, `:69` |
| Bypass receipt | working base `d5d9e6a943ed19e8bdd53d939e4dd620ae81cf1a` | `bypass_contact_verification.json:1-20`, `:25-31`, `:32-71`, `:72-90` |
| Coverage proof/control | document records review at `de55e1ec22b44cc92498283f2790128a7770a4b4`; source SHA-256 `e2c2281e75a0f576478a5fcb9a467f44e3524c7cb0b8d163f5c74060a29441ab` | `partner_orbit_coverage.md:1-19` |

No TFQ-0514 header or cited proof was supplied, so no TFQ-0514 verdict is used. The dossier-like bypass receipt gives its scope and claim at lines 1–20 and dependency metadata at lines 72–90, but the actual Lean proof bodies and the literal `BypassContact.lean` import header are not included.

The bypass receipt also consulted an older atlas snapshot, `e8330182365631e8a07b30cfba5463dbd46d8bcb`, and older canonical blob `b678c9eda7ad43cafd243cfe14257ded623608935901d87c097fb8b407742053`. It must not be treated as a discharge of the current `a97fc...` / `31983...` packet.

## 2. U1 gate before using its verdict

`fm/lean/U1/README.md:5` says that `RelationFoundations` imports:

- `PrimDiff`
- `PrimitiveCore`
- `DerivationBasic`
- `DiffInterface`

Clients separately use `ContextProgram` for the compiled two-party program.

At `README.md:44`, the registered aggregate counts are:

- 8 queries;
- 2,017,200 total rows;
- 13,128 rows satisfying the wiring terms;
- 16 reader acceptances.

These are quoted receipt figures; I did not rerun them. They apply only after establishing that the apparatus satisfies the enumerated wiring regime. The bypass receipt registers source dependencies on `FixedCueResponse`, `LocalContactWarrant`, `CorrectionOrigins`, and `EncounterPerformance`; those metadata entries are not a complete literal import list.

## 3. Question, participants, and permitted evidence

### Question

Does Liv’s local record—pressure on the selected strand with a quiet bypass—show that Tom contributed a stroke released by Liv’s **current** choice, rather than:

1. a motor loading the same strand, or
2. Tom answering the previous choice?

Separately, can observations confined to the Liv–Tom partner orbit identify everyone in the carrier?

### Participants and apparatus

- **Liv:** chooser and receiver at the first grip.
- **Tom:** named possible respondent at the second grip.
- **Motor:** another possible force source on the selected strand.
- **Nia and Omar:** stipulated names for an added disjoint partner pair.
- **Selective switch:** intended to interrupt only Tom’s path.
- **Bypass contact:** a local reference observation, not a source detector.

Before pooling, each person may retain only that person’s original, trial-tagged local record. Liv’s basic record contains the encounter/trial label, chosen strand, selected pressure, and bypass state. It does not itself contain source identity, intention, receipt by Tom, or which choice released the force.

Permitted additional operations are:

1. make the previous and current choices different;
2. disconnect only Tom’s path while leaving the motor path available;
3. with Tom still disconnected, command the motor alone;
4. keep Liv’s and Tom’s records separate and verbatim before comparison.

## 4. Separate accounts and the three histories

No historical Liv/Tom transcript was supplied. The following are therefore **stipulated first-person accounts for the worked case**, not attributed testimony. A real encounter must substitute the literal recordings without paraphrasing.

> **Liv:** “Encounter \(e\), trial \(n\): the previous choice was left and I selected right. I felt pressure on the right selected strand. My bypass stayed quiet. My grip did not tell me whether Tom or the motor supplied the force.”

> **Tom:** “Encounter \(e\), trial \(n\): my grip received the choice right, tagged \(n\). After receiving it, I pulled the right strand for trial \(n\). I did not inspect Liv’s grip.”

The unpooled records are:

```text
Liv: (e, n, current = right, selected pressure = 1, bypass = 0)

Tom: (received (e, n, right),
      Tom-specific load after receipt,
      load tagged to (e, n))
```

Tom’s tagged receipt and source-specific load are additional evidence in the positive case; they are not encoded in Liv’s `(pressure, quiet)` pair.

For an initially repeated choice, all three histories can look identical to Liv:

| History | What reaches Liv | Tom-side/source record |
|---|---|---|
| \(H_T\): Tom answers the current choice | current selected pressure, quiet bypass | Tom receives `(e,n,right)` and loads for trial \(n\) |
| \(H_M\): motor answers the current choice | the same record | Tom may receive the cue but supplies no load; motor loads right |
| \(H_P\): Tom answers the previous choice | the same record if the preceding choice was also right | Tom’s delayed load is bound to `(e,n-1,right)` |

Liv’s original grip therefore distinguishes none of them.

## 5. Reversal, selective disconnection, and control

Set trial \(n-1\) to **left** and trial \(n\) to **right**.

### Reversal

- \(H_T\): Tom’s load follows current/right.
- \(H_M\): a responsive motor can also follow current/right.
- \(H_P\): Tom’s delayed load remains associated with old/left, so current/right pressure is absent, assuming strands and timing are resolved.

Reversal therefore distinguishes a current response from a previous-choice response. It does not distinguish Tom from a responsive motor, and repeating the same choice does not perform the test.

### Selective disconnection

Let \(D(H)\) be Liv’s current selected-strand pressure after opening only Tom’s path:

\[
D(H_T)=0,\qquad D(H_M)=1.
\]

This is the requested observation distinguishing the two exclusive rival histories:

> **After a validated Tom-only disconnection, disappearance of selected pressure distinguishes Tom-only from motor-only; persistence distinguishes motor-only from Tom-only.**

With Tom still disconnected, command the motor alone. Pressure must return. If it does not, silence after disconnection could mean that the switch accidentally interrupted both paths.

## 6. Worked positive case

A conditional positive attribution is obtained as follows:

1. Encounter, grips, ports, samples, trial, and choices are uniquely labelled.
2. Trial \(n-1\) is left; trial \(n\) is right.
3. Tom’s separate record shows that `(e,n,right)` reached his grip before his Tom-specific load.
4. Human-to-port evidence binds that load to Tom rather than merely to a device on a Tom-labelled path.
5. Evidence connects the load causally to Liv’s current selection, rather than merely to a common cue.
6. Liv records right-selected pressure and a quiet bypass.
7. The motor is independently inactive during that live trial.
8. Opening only Tom’s path removes the pressure.
9. With Tom still disconnected, a motor-only command restores pressure, validating the motor route.
10. A further reversal shows Tom’s receipt and load following the new current choice rather than the previous one.

Given those supplied premises, the supported conclusion is:

> **Tom contributed a stroke on trial \(n\), released in response to Liv’s current choice.**

It does not establish Tom’s intention, exclusive authorship, or the identity of every carrier occupant.

### Closest breaking case

The direct counterexample to the original local inference is the motor alone: it gives exactly the same `(pressure, quiet)` record as Tom alone.

The closest residual failure of the enhanced test is a **saturating motor plus Tom**. Let the binary readout be

\[
R(T,M)=\min(1,T+M).
\]

Then:

```text
motor alone:  T=0, M=1  -> pressure
Tom + motor:  T=1, M=1  -> pressure
```

After Tom is disconnected, both histories still read pressure from the motor, and the motor-only control passes. Thus persistence does not prove that Tom made no contribution. This is precisely a distinction erased by the binary report.

A motor or other actuator hidden on Tom’s nominal path can conversely mimic disappearance after “Tom” is disconnected; that is why human-to-port binding and apparatus stability are required. Likewise, Tom moving on a common cue does not prove that Liv’s selection released his act.

## 7. Inspectable whole-carrier counterexample

Define a four-occupant carrier:

```text
C = Bool × Bool

Liv  = (false, false)
Tom  = (false, true)
Nia  = (true,  false)
Omar = (true,  true)

p(i,b)      = (i, not b)
report(i,b) = b
anchor      = Liv
```

Here `p` pairs Liv with Tom and Nia with Omar. It is involutive:

\[
p(p(x))=x.
\]

By induction on \(n\),

\[
p^n(\mathrm{Liv})=(\mathrm{false},\,n\bmod 2).
\]

The base case is immediate; each partner step preserves the first coordinate and toggles the second. Therefore Liv sees exactly the alternating report sequence she would see on the two-person carrier `{Liv, Tom}`. But the first coordinate remains `false`, so neither Nia nor Omar is reachable from Liv.

Thus adding the disjoint pair changes no observation on Liv’s partner orbit. First-grip observations cannot distinguish the two-person carrier from this four-person carrier.

To infer the whole carrier, one must additionally supply:

- the carrier and roster;
- anchor \(a\);
- partner operation \(p\);
- report and its interpretation;
- matching frame and scope;
- binding of actual people and records to those objects;
- anchor return and differing anchor/partner readings;
- most importantly, coverage:
  \[
  \forall x\in C,\ \exists n,\ p^n(a)=x.
  \]

Without that single-orbit/reachability premise, the disjoint-pair countermodel survives.

## 8. Remaining terms and inspection route

### To identify the responding party

Evidence is still required for:

- human-to-port and path binding;
- encounter, sample, trial, and choice identity;
- each original local record, retained separately;
- what Tom actually received;
- a source-specific Tom contribution;
- release by the current selection rather than a previous choice or common cue;
- motor state, saturation behaviour, and completeness of candidate sources;
- calibrated bypass and force-accounting assumptions;
- validated selectivity and stability of the disconnection.

### To identify the whole carrier

The carrier, anchor, partner operation, report interpretation, participant binding, and coverage condition must all be supplied. The conditional coverage theorem supplies no encounter performance or participant alignment and does not discharge the original semantic occurrence licence.

No commands were executed for this answer. A second reader can run the documented routes:

```bash
python fm/lean/U1/replay.py
lake -d fm/lean build +ContextProgram
lake -d fm/lean build CosmosCheckpoint
```

For the coverage audit, import `Checkpoint`, open `OmegaCodex.Cosmos.PartnerOrbitCoverage`, and apply `#print axioms` to the declarations in `partner_orbit_coverage.md:15-19`. The receipt records:

- `two_cycles_have_no_occurrence`: no axioms;
- `binds_positions`: `propext`;
- the parity, coverage, licence, uniqueness, warrant, and two-cycle-control declarations: `propext`, `Quot.sound`.

The inspectable outcome is therefore both:

1. the explicit four-person countermodel above; and
2. the unresolved atlas term `pg_r_gap_diamond_to_root_terms`.

In the institutional analogue, two roles repeating one report likewise do not establish two inspections. Each role’s received material and examination record must be retained separately before reports are pooled.