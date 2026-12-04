# Can a Receiving System Both Read and Update the Old Answer?

## Revision, Source Span, Participants, and Question

**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (DER-11) / `be848a5c3858ec1babe9201464bfc3cb66a2413a` (TFQ-0519 Lean source)

**Exact Source Spans**:
- DER-11: `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md` lines 37–48
- TFQ-0519: `dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md` lines 1–50
- DecisionMemory.lean: `fm/lean/U0/DecisionMemory.lean` lines 1–123

**Participants**:
- **Old language**: State `x`, questions `liv = ⟨.liv, 7, .privateReview⟩`, `tom = ⟨.tom, 7, .privateReview⟩`
- **Embedding**: `u : Old → New` with `u(x)` in new language
- **Reader/retraction**: `r : New → Old` with `r(u(x)) = x` (OldImageLaw)
- **New off-image state**: `z` with `r(z) = NON_DESCENT`
- **Liv's filing card**: A `.keep` or `.withdraw 0` event on question `liv`
- **Target system**: The receiving system implementing `r` and attempting updates

**Permitted Operations** (from DecisionMemory.lean):
- `advance h e` — file event `e` on history `h`
- `retain h` — extract memory `(nextId, current : Question → Option Nat)`
- `update m e` — update memory if `accepts m e` (withdrawal must cite current keepId)
- `allowed q s h` — whether statement `s` on question `q` is permitted on history `h`

**Question**: *Given a retraction `r` with `r(u(x)) = x` and off-image `z` where `r(z) = NON_DESCENT`, can a receiving system that sees only `u(x)` and `z` both (a) read the old answer via `r` and (b) correctly update the old answer when Liv files a withdrawal citing keepId 0?*

---

## Worked Positive Case: Old-Image Agreement and Commuting Update

### Setup (matching the reading guide's worked retraction)
```
Old language:  x (state), liv.keep (filing card)
Embedding:     u(x) = u(x) in new language
Reader:        r(u(x)) = x,  r(z) = NON_DESCENT
OldImageLaw:   r ∘ u = id on old states
```

### Old-Language Trace (History `agreed` from DecisionMemory.lean)
```
Day 1: liv.keep  → keepId 0 assigned, liv stands
Day 1: tom.keep  → keepId 1 assigned, tom stands
Day 2: liv.withdraw 0  → ACCEPTED (cites current keepId 0)
```
- `retain(agreed).current liv = some 0`
- `allowed liv (.withdraw 0) agreed = true`
- `advance agreed (liv.withdraw 0)` succeeds, `retain` updates to `nextId=2`, `current liv = none`

### New-Language Transport (via `retractionTransport` from TFQ-0519)
The canonical transport gives `F′ = retractionTransport r F d` satisfying `F′ ∘ u = F`.
For the memory decoder `retain : History → Memory`, the transported version on `u(agreed)` agrees:
```
retain'(u(agreed)) = retain(agreed)   (since r(u(agreed)) = agreed)
```
When the receiving system sees `u(liv.withdraw 0)` and applies the transported update:
```
update'(retain'(u(agreed)), u(liv.withdraw 0)) 
  = u(update(retain(agreed), liv.withdraw 0))   (by commuting square)
```
**Result**: The commuting square holds on the old image. The receiving system reads `r(u(agreed)) = agreed`, computes the correct update, and the transported operation matches.

> **This is the passing old-image example**: On `u(agreed)`, read and update both work.

---

## Breaking Case: Two Traces Where Update Fails at `z`

### The Core Problem (from `stance_bits_lose_citation` in DecisionMemory.lean)
Two histories with **identical stance bits and nextId** but **different withdrawal acceptance**:

| History | Filing Order | `retain.current liv` | `allowed liv (.withdraw 0)` |
|---------|-------------|---------------------|----------------------------|
| `agreed` = `[tom.keep, liv.keep]` | tom first, then liv | `some 1` | **false** (current keepId is 1, not 0) |
| `reversed` = `[liv.keep, tom.keep]` | liv first, then tom | `some 0` | **true** (current keepId is 0) |

Both have:
- `stands liv = true`, `stands tom = true`
- `length = 2`, `nextId = 2`
- **Same stance bits and nextId** → `bothStand 7 .privateReview` returns `true` for both

### Mapping to New Language with Off-Image State `z`

Suppose the receiving system sees only the **transported memory** `retain'(u(h))` and an off-image state `z` that *also* yields the same transported memory (since `r(z)` discards the distinction).

**Transport counterpart cardinality** (TFQ-0519, `transport_counterpart_card`):
- Off-image, `F′` has `|Q|^(|B|−|A|)` counterparts — **underdetermined**.

**Concrete failure at `z`**:
1. Receiving system sees memory `M = {nextId=2, current liv=some 0, current tom=some 1}` (matching `reversed`)
2. It receives `liv.withdraw 0` → `accepts M (liv.withdraw 0) = true` → **allows withdrawal**
3. But the *actual* old history might be `agreed` (where `current liv=some 1`), where `liv.withdraw 0` should be **rejected**
4. Since `r(z) = NON_DESCENT`, the reader **cannot distinguish** whether `z` came from `u(reversed)` or `u(agreed)` — both map to same transported memory but require opposite withdrawal decisions

### Two Traces Demonstrating Failure

**Trace A (should accept)**:
```
Old: reversed = [liv.keep@0, tom.keep@1]
     → retain.current liv = 0
     → liv.withdraw 0 ACCEPTED
New: u(reversed) → r(u(reversed)) = reversed
     → transport allows withdrawal ✓
```

**Trace B (should reject)**:
```
Old: agreed = [tom.keep@0, liv.keep@1]
     → retain.current liv = 1
     → liv.withdraw 0 REJECTED (wrong keepId)
New: u(agreed) → r(u(agreed)) = agreed
     → transport rejects withdrawal ✓
```

**At `z` (off-image, same transported memory as both)**:
```
z → r(z) = NON_DESCENT
   → transported memory M = {nextId=2, liv:0, tom:1}
   → Receiving system sees M, allows liv.withdraw 0
   → BUT if z actually represented agreed, this is WRONG
   → No commuting square: update' at z does not match any old update
```

> **This is the breaking case**: At `z`, the receiving system **cannot** both read (via `r`) and correctly update, because `r(z) = NON_DESCENT` discards the filing-order distinction that determines whether `liv.withdraw 0` is valid.

---

## Proof / Replay / Counterexample Summary

| Component | Status | Evidence |
|-----------|--------|----------|
| **Old-image read** | ✅ Works | `r(u(x)) = x` by OldImageLaw (TFQ-0519 `retraction_transport_law`) |
| **Old-image update** | ✅ Commuting square | `canonical_transition_lift_commutes` (TFQ-0519) on `SnCarrier` and `S6Descent` |
| **Off-image read** | ❌ Fails | `r(z) = NON_DESCENT` — no old-state recovery |
| **Off-image update** | ❌ Fails | `transport_off_image_underdetermined` + `snCarrier_transition_counterexample` (TFQ-0519); concrete `stance_bits_lose_citation` (DecisionMemory.lean) |
| **Commuting update at `z`** | ❌ Impossible | No commuting square exists for arbitrary target transitions off-image (TFQ-0519 `old_image_not_right_inverse`, `not_conservative_extension_off_image`) |

### The Closest Case That Breaks the Inference
The inference *"retraction gives read access → transported operations give update access"* **holds on the image** but **breaks at `z`** because:
1. `r(z) = NON_DESCENT` → no old state to read
2. Multiple old histories (`agreed` vs `reversed`) map to **same transported memory** but require **opposite withdrawal decisions**
3. The receiving system sees only the transported memory → **cannot implement the correct update**

This is exactly the `WDP finite obstruction`: equal transported memories (matrix dimensions) do not identify intermediate carriers (filing order). The `stance_bits_lose_citation` theorem in DecisionMemory.lean is the minimal concrete counterexample.

---

## Unresolved Terms / Evidence Still Needed

| Term | Status | Needed For |
|------|--------|------------|
| `ProtectedAnswerTransport.lean` full proofs | Lean-verified, no Rust receipt | Execution receipt for `snCarrier_transition_counterexample` |
| `s6Descent` Python class | Outside checkout (002_oesn/code/sn_core.py) | External validation of integer slice model |
| `NON_DESCENT` formal definition | Referenced in reading guide, not in supplied Lean | Precise off-image semantics |
| `joint_loses_next_decision` generalization | Proven for specific `take=7, use=.privateReview` | Whether the obstruction scales to all questions |

---

## Final Answer

**No.** A receiving system with reader `r` satisfying `r(u(x)) = x` and `r(z) = NON_DESCENT` can **read and update the old answer on the old image** (commuting square holds via canonical retraction transport), but **cannot do so at `z`**. At the off-image state `z`, the reader returns `NON_DESCENT` (no old state to read), and the transported memory underdetermines the correct update — as witnessed by the two histories `agreed` and `reversed` which have identical stance bits and nextId but opposite withdrawal acceptance for `liv.withdraw 0`. The receiving system seeing only the transported memory must either reject a valid withdrawal or accept an invalid one; no commuting update exists at `z`.