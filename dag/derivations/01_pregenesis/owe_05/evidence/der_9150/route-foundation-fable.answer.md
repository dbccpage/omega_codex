# What can license a received mark `<>`: a balanced two-row readout can, the mark cannot

## 1. Strongest justified claim

**Claim.** The received mark licenses nothing about the carrier. The occurrence is licensed by a complete report of exactly two rows whose Boolean readouts differ, for the carrier X bound to the claimed scope. From that report, TwoPt(X) := ∃ a b, a ≠ b ∧ ∀ x, x = a ∨ x = b follows constructively, and DER-9143 then gives exactly one unordered pair. The receipt is logically inert in this derivation. The claim rests on three admissions that no finite checker can discharge (§5).

**Premises.**

- **P0, host and input (taken as supplied).** The host provides the DER-9148 recognizer, a scope binding β from identifiers to carriers, and a report channel. The input is the frame `[0x3C, 0x3E]`, a scope identifier, and a report. Everything below is conditional on these.
- **P1, receipt.** DER-9148 accepted the frame.
- **P2, scope.** The claim and report identifiers are equal, and β is a function (same identifier, same carrier).
- **P3, readout.** r : X → Bool is total and single-valued.
- **P4, balance.** Each fiber of r has exactly one occupant.
- **P5, cover.** The report's rows enumerate all of X.

**Verdict on DER-9149.** The rule is sound and only sufficient in general. Its checkable form is necessary and sufficient in exactly one named observation class, Ω_r (§3).

## 2. Comparison class and constructive steps

**Comparison class.** Carriers are finite types with decidable equality (Fin n up to bijection). Admissible comparisons are carrier bijections commuting with the readout up to the swap of Bool. Four observation classes are used:

- **Ω_frame:** the frame bytes and the supply event.
- **Ω_scope:** Ω_frame plus scope identifiers.
- **Ω_r:** Ω_scope plus the sequence r(e(i)), i < n, for an enumeration e admitted onto X, with no access to equality on X.
- **Ω_=:** Ω_r plus the admission that e is injective.

**T1 (sufficiency).** Let a and b be the unique occupants of the false and true fibers.

1. If a = b then false = r(a) = r(b) = true, so a ≠ b.
2. For any x, case on r(x); uniqueness in the matching fiber gives x = a or x = b.

No step uses P1.

**T2 (one occurrence, relabel-invariant).** If c ≠ d and both lie in {a, b}, the cases c = d = a and c = d = b are excluded, so {c, d} = {a, b}. Replacing r by not∘r exchanges a and b and fixes the unordered pair.

**T3 (existential converse; added premise: decidable equality).** Given TwoPt(X), define r(x) := decide(x = b). This r is balanced. There are exactly two balanced readouts, r and not∘r, so a balanced readout is the intrinsic fact plus one labeling bit that the occurrence forgets.

**Intrinsic counterpart.** TwoPt(X) itself mentions no Bool, scope or label. Equivalently, there is a fixed-point-free τ and a point x with every y equal to x or τ(x). Its report form is two rows plus an equality test showing the rows are distinct (class Ω_=).

## 3. No-go results and the necessity verdict

- **Ω_frame and Ω_scope: nothing suffices.** The models (frame, k ↦ Unit) and (frame, k ↦ Bool) give identical observations, and TwoPt differs between them. Since Receipt is a singleton, ∀X, Receipt → TwoPt(X) is refuted at X = Unit.
  - The two bytes of the frame being distinct is a fact about the host's byte type, not about X.
  - Because replay state is unchanged, repeated receipts cannot count to two.
- **Ω_r: necessary and sufficient.** An observation w forces TwoPt in every consistent model iff w ∈ {FT, TF}.
  - Sufficiency: with two rows, a cover and differing readouts, the two elements are distinct and exhaust X.
  - Necessity: the empty w is consistent with the empty carrier. A constant w is consistent with Unit. A w with both values and n ≥ 3 is consistent with Fin n under e = id.
- **Ω_=: only sufficient.** Here n = 2 alone licenses TwoPt. For example X = Bool with r constant false has TwoPt true and balance false.
- **For a fixed supplied r**, balance is not necessary (same example). It is necessary only in the existential form of T3.

The two evidence packages are incomparable. Cover plus single-valued readout derives distinctness; cover plus injective indexing needs no readout. Cover is common to both.

## 4. Minimal countermodels for each necessary premise

| Premise dropped | Minimal countermodel | Result |
|---|---|---|
| Totality of r | X = 3 points, r defined on two as F, T | Fibers look balanced, TwoPt false |
| At least one per fiber | X = Unit, r = F (or X empty) | TwoPt false |
| At most one per fiber | X = 3 points, r = (F, T, T) | TwoPt false |
| Scope match | k ↦ Unit claimed, k′ ↦ Bool reported with r = id | Rule would conclude TwoPt(Unit) |
| Binding functional | One identifier denoting Unit at the claim and Bool at the report | Same |
| Cover | X = 3 points, rows for two of them: F, T | Checker sees FT |
| Single-valued readout | X = Unit listed twice with rows F, T | Checker sees FT |
| Injective indexing (Ω_= only) | X = Unit listed twice, n = 2 | TwoPt false |

**The receipt has no countermodel.** DER-9149 without P1 remains sound. P1 is a protocol gate, not a logical premise.

## 5. What a checker can verify and what stays admitted

**Checkable by an independent finite checker:**

- the frame bytes equal `[0x3C, 0x3E]`;
- the scope identifiers are byte-equal;
- n = 2 and the two readouts differ;
- if a section is supplied, r(s(b)) = b for both b and s(r(i)) = i for both rows;
- link non-collapse, by union-find.

**Still admitted even when scopes and readout agree:**

- **A1, cover:** the rows exhaust the actual carrier.
- **A2, extensionality:** the table is the graph of a single-valued r on X.
- **A3, binding:** identifier equality means carrier identity, on the host's authority.

Each has an indistinguishable-model countermodel in §4. The checker therefore certifies only the conditional "A1 ∧ A2 ∧ A3 → TwoPt(X)".

## 6. Section, partner and the witnessing phrase

- **The section is no independent choice under balance.** If s and s′ are both sections, r(s(b)) = r(s′(b)), so s = s′ by fiber uniqueness. Existence of s is derivable as a proposition; supplying it adds data but zero bits of choice.
- **Without balance it is a choice.** The number of sections is |r⁻¹(F)|·|r⁻¹(T)|, which equals 1 iff r is balanced. For r = (F, T, T) there are two sections.
- **The partner is canonical.** Let τ(x) = s(not(r(x))).
  - r(τ(x)) = not(r(x)), so τ has no fixed point.
  - τ(τ(x)) = s(r(x)) = x, using s∘r = id from injectivity.
  - Relabeling (r, s) to (not∘r, s∘not) gives the same τ.
  - τ is the unique fixed-point-free self-map of a two-point carrier.
- **"I witness you, and you witness me."** As motivation for exchange, this is the symmetry of the relation y = τ(x), which costs nothing beyond P2–P5. As a claim that witnessing was performed, it is priced separately: it needs a host-attested exchange event, which is not supplied. The only event available is the supply event, and unchanged replay state cannot sequence or count acts. It is not derivable from τ.

## 7. The link quotient is an independent choice

**Setup.** The poles are P = Σ_k X_k, with 2|K| elements. Q is P modulo the equivalence generated by the supplied links. Q is locally faithful iff a_k ≁ b_k for every k.

**Independence.** Swapping the two poles of scope 2 alone preserves every local occurrence, by the relabeling clause. It exchanges the parallel link set {a₁~a₂, b₁~b₂} with the crossed one {a₁~b₂, b₁~a₂}. So no function of the local occurrences selects either.

- A label-matching link is definable because Bool is shared across scopes. Using it promotes the forgotten label bit to cross-scope content, which is an added premise.
- For full pairings over a scope graph with c components, the faithful orientations number 2^(|K|−c): one free bit per spanning-tree edge and one parity constraint per independent cycle.

**Collapse countermodels.**

- K = 1 with link a~b.
- K = 2 with a₁~a₂ and a₁~b₂.
- A triangle of scopes with an odd number of crossed pairings.

**Refuted promotion.** Local faithfulness does not give a global two-point quotient. With K = 2 and the single link a₁~a₂, Q is faithful with three classes.

## 8. Lean-shaped propositions

This is Lean 4 using core only. It has not been compiled here.

```lean
def TwoPt (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x, x = a ∨ x = b

def Balanced {X : Type} (r : X → Bool) : Prop :=
  (∃ a, r a = false ∧ ∀ x, r x = false → x = a) ∧
  (∃ b, r b = true  ∧ ∀ x, r x = true  → x = b)

inductive Receipt : Type
  | mark                         -- accepted frame [0x3C, 0x3E]

-- DER-9149 core; the receipt argument is unused.
theorem twoPt_of_balanced {X : Type} (_ : Receipt) (r : X → Bool)
    (h : Balanced r) : TwoPt X := by
  obtain ⟨⟨a, ha, ua⟩, ⟨b, hb, ub⟩⟩ := h
  refine ⟨a, b, ?_, ?_⟩
  · intro hab
    exact Bool.noConfusion (ha.symm.trans ((congrArg r hab).trans hb))
  · intro x
    cases hx : r x with
    | false => exact Or.inl (ua x hx)
    | true  => exact Or.inr (ub x hx)

-- No-go: the mark alone licenses nothing.
theorem receipt_does_not_license : ¬ (∀ X : Type, Receipt → TwoPt X) := by
  intro h
  obtain ⟨a, b, hab, _⟩ := h Unit Receipt.mark
  cases a; cases b; exact hab rfl

-- Statements only; proofs are T2, T3 and §6.
theorem occurrence_unique {X : Type} {a b c d : X}
    (hX : ∀ x, x = a ∨ x = b) (hcd : c ≠ d) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := sorry
theorem balanced_of_twoPt {X : Type} [DecidableEq X] (h : TwoPt X) :
    ∃ r : X → Bool, Balanced r := sorry
theorem section_unique {X : Type} {r : X → Bool} (h : Balanced r)
    {s s' : Bool → X} (hs : ∀ b, r (s b) = b) (hs' : ∀ b, r (s' b) = b) :
    s = s' := sorry
```

## 9. Exact finite Rust census

The design is exhaustive, uses only `std`, and has no randomness or floats. It has not been run here; the expected values are hand-derived predictions that the census should confirm or refute.

```rust
fn find(p: &[usize], mut x: usize) -> usize { while p[x] != x { x = p[x]; } x }

fn readout_census(max_n: u32) {
    for n in 0..=max_n {
        let (mut surj, mut inj, mut bal) = (0u64, 0u64, 0u64);
        for mask in 0u32..(1u32 << n) {          // r as bitmask over Fin n
            let t = mask.count_ones(); let f = n - t;
            let (s, i, b) = (t >= 1 && f >= 1, t <= 1 && f <= 1, t == 1 && f == 1);
            assert_eq!(b, s && i);
            assert_eq!(b, (t as u64) * (f as u64) == 1); // unique section
            if b { assert_eq!(n, 2); }                   // T1
            surj += s as u64; inj += i as u64; bal += b as u64;
        }
        assert_eq!(bal > 0, n == 2);                     // T3, existential
        println!("n={n} total={} surj={surj} inj={inj} bal={bal}", 1u64 << n);
    }
}

fn link_census(k: usize) -> (u64, u64, u64) {    // scope j has poles 2j, 2j+1
    let p = 2 * k;
    let mut edges = Vec::new();
    for a in 0..p { for b in a + 1..p { edges.push((a, b)); } }
    let (mut total, mut faithful, mut two_point) = (0u64, 0u64, 0u64);
    for sub in 0u64..(1u64 << edges.len()) {
        let mut par: Vec<usize> = (0..p).collect();
        for (i, &(a, b)) in edges.iter().enumerate() {
            if (sub >> i) & 1 == 1 {
                let (ra, rb) = (find(&par, a), find(&par, b));
                if ra != rb { par[ra] = rb; }
            }
        }
        let ok = (0..k).all(|j| find(&par, 2 * j) != find(&par, 2 * j + 1));
        let classes = (0..p).filter(|&x| par[x] == x).count();
        total += 1; faithful += ok as u64; two_point += (ok && classes == 2) as u64;
    }
    (total, faithful, two_point)
}
```

**Expected readout census:**

| n | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| total | 1 | 2 | 4 | 8 | 16 |
| surjective | 0 | 0 | 2 | 6 | 14 |
| injective | 1 | 2 | 2 | 0 | 0 |
| balanced | 0 | 0 | 2 | 0 | 0 |

**Expected link census (total, faithful, two-point):**

- K = 1: (2, 1, 1).
- K = 2: (64, 7, 2). The two are the parallel and crossed pairings.
- K = 3: (32768, 243, 64). The 64 are 4 identifications × 16 link sets each.
- K = 4: two-point count 8·38² = 11552. I did not derive the faithful count.

**Further passes to add:**

- **Observation classes.** Group all models (n ≤ 4, r, enumeration) by their observation key in each class and test whether TwoPt is constant on each group. Expected: not constant in Ω_frame and Ω_scope; forced in Ω_r exactly for keys FT and TF; in Ω_=, a function of n alone. The prefix FT without cover matches 7 models with n ≤ 4, of which 1 is two-point.
- **Partner.** For n = 2, both balanced r give τ = swap, and exactly 1 of the 4 self-maps is fixed-point-free. For n = 3, no section of a surjective r makes τ an involution.

## 10. What is not claimed

- No performed witnessing is claimed.
- No global distinction across scopes follows without the supplied links.
- Nothing is claimed about any carrier beyond what the host's binding admits.