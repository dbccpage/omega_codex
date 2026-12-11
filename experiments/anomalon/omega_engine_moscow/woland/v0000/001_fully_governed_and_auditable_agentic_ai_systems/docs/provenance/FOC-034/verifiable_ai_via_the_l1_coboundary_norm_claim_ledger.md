Claim Ledger — Paper 015: Verifiable AI via the $\ell^1$ Coboundary Norm
========================================================================

**Paper Key:** `001_finite_obstruction_calculus/034_verifiable_ai_via_the_l1_coboundary_norm`

**Paper:** `001_verifiable_ai_via_the_l1_coboundary_norm.md` (v4.0.1, 2026-06-09; GTOC/GTLA hygiene pass 2026-07-17, no version bump)
**Pipeline stage:** Improver (Stage 1) pass of 2026-06-09; GTOC/GTLA compliance pass of 2026-07-17.
**Verdict shape:** engineering-bridge paper. The prose discipline is exemplary — ill-posedness of "truth verification" stated up front, §11's explicit rejection list, certificate semantics contract-scoped. The 2026-07-17 pass found the gap is **type discipline, not honesty**: the paper argued its way to the right conclusions without declaring the types that make an integrator honour them, and its v4.0 changelog inverted an imported lemma into a robustness guarantee. Mathematics is imported; the contribution is the certificate tuple, contract boundary, and audit manifest.

---

## 1. Claim-by-claim typing

Status vocabulary per GTOC/GTLA bundle §8. Import provenance is recorded in the notes column, not fused into the type.

| # | Claim | Type | Notes |
|---|---|---|---|
| C1 | Operational claim (domain-relative structural consistency certification) | [SCOPE FENCE] | The boxed claim *is* the contract. Scoped by §0 authority firewall, §6.2 contract boundary, §6.3 detector adequacy. |
| C2 | §1.1 motivation (distributional objectives don't enforce graph constraints) | [INTERPRETIVE] | Explicitly disclaims "hallucination originates from $\ell^2$ loss". Probability/statistical semantics registered as an import in §0: motivational and comparative only, entering neither $I(s)$, $\Phi$, nor $R(s)$. No probability adapter is supplied and none is claimed. |
| C3 | §2 domain graphs, sections, defects, $I(s)$ | [DEFINITION] | Extraction-layer errors explicitly outside the certificate. **Def 2.1 item 4 tightened to $w_e>0$ (2026-07-17)**: the prior "nonnegative" admitted $w\equiv0$, certifying every output as exact, and contradicted axiom 3 of Theorem 3.1. Fiber algebraic structure remains unstated — see §5. |
| C4 | Theorem 3.1 ($\ell^1$ compatibility) | [PROVEN, CONDITIONAL + axioms 1–5 (§3.1)] | IMPORTED from Paper 004 (coordinate-wise additivity) and Paper 002 (Banach-presheaf gauge classification); not re-proven here. Conditional framing present in prose (§3.1). Source papers type their own results `[PROVEN, CONDITIONAL + H1–H5]`; the conditionality is preserved across the import, not dropped. |
| C5a | §4 quotient decomposition $(I,\Phi,R)$ | [DEFINITION] | Output-relative vs domain-floor distinction (§4.2) is a load-bearing honesty point: $\Phi([\delta(s)])$ is not a property of the domain. |
| C5b | $R(s)\ge0$ | [PROVEN] | One line: the zero repair is admissible. |
| C6 | §5 worked examples (cycle $\Phi=1$ irreducible; path fully repairable) | [WORKED EXAMPLE] | **Both re-verified by hand 2026-07-17**, not taken on the paper's word: §5.1 — any $d_0f$ has cycle sum $0$ while $\delta$ has cycle sum $1$, so $\|\delta-d_0f\|_1\ge1$, attained at $f=0$ ⟹ $\Phi=1$, $R=0$; §5.2 — $f=(0,1,1)$ gives $d_0f=\delta$ ⟹ $\Phi=0$, $R=I=1$. Sign convention consistent across Def 2.3 / §5.1 / App. A. §5.3 correctly fences penalty-graph constructions. |
| C7 | §7 LP = certified computation; median repair = heuristic | [SCOPE FENCE] | Convergence dependency routed to **PL-007-1** via the explicit caveat. Cross-checked 2026-07-17 against Paper 007's own ledger (C3: "the live script is a 1-step subgradient method, NOT this iterator") and 007 §4 (Conjecture 4.3, self-quarantined). The caveat is accurate. |
| C8 | §8 functoriality | [PROVEN, CONDITIONAL + contractive restriction maps + contractive edge aggregation] | IMPORTED from **Paper 007, Theorem 2.1** (functorial aggregation monotonicity). Previously cited only as "the synthesis paper" — unresolvable, and therefore unpriceable; source named 2026-07-17. Non-assertion without hypotheses stated in §8. |
| C9 | §11 governance rejections | [SCOPE FENCE] | Six named misinterpretations rejected: four original, plus replay-as-authority and curation-as-adequacy (added 2026-07-17 — bundle §4's non-sources of authority, on which the abstract and §1 lean). |
| C10 | Observer passivity (abstract; §6.3) | [PROVEN, CONDITIONAL + $\mathcal O$ a finite, deterministic, repair-compatible quotient map] | IMPORTED from Paper 000, **Lemma O1** — not "Theorem O1", and from `000_primitive_axiomatics_v2_6.md`, not the "v004" previously cited (no such version). A **no-creation** result with a one-way bound $\Phi_{\mathcal O}(\mathcal O(q))\le\Phi(q)$. It licenses **red** certificates (a positive finding transfers to the source) and **not green** ones (erasure is what it permits). The v4.0 changelog asserted its negation and derived "robustness" from it; **withdrawn 2026-07-17**. Prior ledger entry dropped `CONDITIONAL` — restored. |
| C11 | §0 / §11 authority typing | [SCOPE FENCE] | Added 2026-07-17. `VerifierScopedAuthority` at most, and only for a graph carrying a `DetectorAdequacy` certificate. `SemanticAuthority` **unavailable** — no semantic adapter declared, and a graph-consistent claim may be false. `ContractAuthority` reaches compliance with a specification, never that specification's fitness. |
| C12 | `DetectorAdequacy` for the submitted graph $G$ | [OPEN] | **PL-015-1** (proposed). `OracleNeeded`: adequacy relates $G$ to a domain, and this regime has no access to a domain. Owned by this paper — not routable to PL-007-1 or PL-012-1. |
| C13 | Repair-compatibility of the extraction layer | [OPEN] | **PL-015-1** (proposed). Lemma O1's hypothesis, unestablished for extraction-plus-projection. Absent it, even C10's sound (red) direction is unavailable and the instrument could manufacture defects. |
| C14 | Implementation registry (`coboundary_auditor.rs`, `quotient_solver.rs`, `audit_manifest.rs`) | [OPEN] | **None of the three exists** (verified by repository search, 2026-07-17). Intended homes only. No Lean artifact exists; ENC-0345–ENC-0350 carry `lean_status: NOT-STARTED`. **Nothing in this paper is mechanized.** |
| C15 | §2.0 Genesis-Bias fence (no prior domain authority) | [SCOPE FENCE] | Added 2026-07-17. One antecedent found and declared: expert curation of $G$ (§10.1) is an external authority source, consumed and unpriced, registered `OracleNeeded`. The graph is otherwise packet-local declared data ("part of the input specification, not a theorem about the world", §2.1). |

## 2. Definition-as-theorem audit

PASSED. The single `Theorem` (3.1) is a marked import with its axioms named; $R(s)\ge0$ carries its one-line argument; everything else is specification or fenced interpretation. No claim was upgraded in the 2026-07-17 pass; two were downgraded (C10 conditionality restored; C14 from an asserted implementation to `[OPEN]`).

## 3. Open obligations

**Owned by this paper (new, 2026-07-17):**

* **PL-015-1 (proposed)** — `DetectorAdequacy` certificate schema for submitted domain graphs (C12), plus repair-compatibility of the extraction layer (C13). ⚠️ **Named here and in §0/§6.3 of the paper, but NOT yet registered in the global proof ledger** (`encyclopedia/proof_ledgers/proof_ledger_20260609.md`) — outside the write boundary of this pass. Requires human registration.

**Routed elsewhere:**

* **PL-007-1** — convergence of the iterative repair loop (canonical home: Paper 007, Conjecture 4.3; backlog 899).

**Mechanical conformance:** the prior entry recorded LP/manifest conformance of "the Rust implementation" as falling under the PL-012-1 pattern. **That presupposed code that does not exist.** There is nothing to conform; the obligation is to build the modules, not to check them.

## 4. Improver pass record (2026-06-09)

* Part A: all six verified present (no padding).
* Claims retyped: Theorem 3.1 and §8 import-marked.
* Edits: [VERIFY] ×2 resolved (arXiv:2005.11401, arXiv:1706.04599 — titles verified live); refs [1]–[3] linked to registry records; §13 delimiters normalized; v4.0 → v4.0.1.

## 5. GTOC / GTLA compliance pass record (2026-07-17)

Red note: `published/reviews/gtoc_gtla_red_015.md` (6 P0, 8 P1, 4 P2).

* **Added:** §0 compliance note + GTOC regime declaration + classification table + lift/terminal policies (both refused) + import register + authority firewall + formalization-status firewall; §2.0 Genesis-Bias fence; §6.3 detector adequacy; §11 authority typing.
* **Corrected:** Def 2.1 item 4 ($w_e\ge0\to w_e>0$, forced by Thm 3.1 axiom 3); v4.0 changelog Lemma O1 inversion (withdrawn, verbatim original preserved in the correction); import pointers named (Papers 002/004, 007, 000); §9.1 citation mapping.
* **Not done, deliberately:** no version bump; no claim upgraded; §13 "Final Law" framing left in place (tone, not overclaim — bundle §9.16); the doctrine §6 probability-adapter sentence **not** inserted, because this paper constructs no unit-sum profile and asserting one would fabricate an import it never takes (bundle §9.15).
* **Left for human review:** PL-015-1 registration in the global proof ledger; Def 2.1's unstated fiber algebraic structure (subtraction required by Def 2.3, norm by Def 2.4, linearity of $r_e$ by $d_0$ — harmless in context, formally unstated); ENC-0349 (`$\ell^1$ Compatibility`) carries `status: PROVED-PROSE` while the paper types the claim as an import, which may warrant an encyclopedia-side reconciliation.
