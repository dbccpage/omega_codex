--- yaml
title: prompt_template
file_name: prompt_template.md
file_location: ~/anomalon_kernel/docs/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 926f8c5406aac665bd29380860c28196b36a9da5d3c3cf0be5d91392401f67ae
version: 1
---
<!--
═══════════════════════════════════════════════════════════════════════════
RED TEAM FEEDBACK (ChatGPT, 2026-03-03) — DEFERRED TO FUTURE SPRINT
═══════════════════════════════════════════════════════════════════════════

1. NO STRUCTURAL ENFORCEMENT
   - No schema validation, no grammar, no parser contract, no error mode
   - Convention, not contract. Needs strict parsing + deterministic errors.

2. SUBJECT IS UNDERSPECIFIED
   - String-matched? Case-sensitive? Versioned?
   - Should use SUBJECT_ID (stable key) instead of free-text string.
   - Registry changes could break historical geometry.

3. CATEGORY/SUBCATEGORY MAPPING IS SOFT
   - Category implies Λ range, but is this enforced in Rust or advisory?
   - If geometry says Λ17 but category says Λ86–Λ90, who wins?
   - ANSWER: Rust geometry is authority. Template is hint. Document this.

4. PROMPTBODY IS UNBOUNDED
   - No length constraint, no injection prevention, no nested tag rejection.
   - Regex parser is vulnerable to [/PROMPTBODY][TITLE]HACK[/TITLE].
   - Needs proper AST parser + strict tokenization.

5. NO SCHEMA VERSION
   - Add [SCHEMA_VERSION] 1.0 [/SCHEMA_VERSION] for future-proofing.

6. OVER-DECLARATION BIAS
   - If user declares Mathematics but body is philosophy, does declaration
     bias routing? Declared category = hint. Rust geometry = authority.
     Discrepancy should be logged as entropy signal.

7. HARDENING PLAN (when ready):
   a. Define formal BNF grammar (no regex)
   b. Replace SUBJECT with SUBJECT_ID
   c. Add SCHEMA_VERSION
   d. Enforce registry cross-check (CATEGORY must exist, SUBCATEGORY must
      belong to CATEGORY, SUBJECT must belong to SUBCATEGORY)
   e. Log declared vs inferred mismatch as entropy signal
═══════════════════════════════════════════════════════════════════════════
-->
# ============================================================================
# OMEGA PROMPT TEMPLATE
# ============================================================================
#
# Usage: Copy a template below, fill in your values, paste into:
#   python scripts/run_omega.py perceive "<your prompt>"
#
# The nesting order is:
#   PROMPT > TITLE > SUBJECT > CATEGORY > SUBCATEGORY > PROMPTBODY
#
# Pick CATEGORY and SUBCATEGORY from lambda_tower_registry.yaml
# ============================================================================


# ── TEMPLATE (copy this) ───────────────────────────────────────────────────

[PROMPT]
[TITLE] <your title> [/TITLE]
[SUBJECT] <subject from registry> [/SUBJECT]
[CATEGORY] <top-level category> [/CATEGORY]
[SUBCATEGORY] <subcategory> [/SUBCATEGORY]
[PROMPTBODY]
<your actual question or task here>
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 1: Calculus ────────────────────────────────────────────────────

[PROMPT]
[TITLE] Integrate a single-variable function f(x) [/TITLE]
[SUBJECT] Ordinary Differential Equations [/SUBJECT]
[CATEGORY] Mathematics [/CATEGORY]
[SUBCATEGORY] Calculus [/SUBCATEGORY]
[PROMPTBODY]
Integrate the function f(x) = x^3 - 2x + 1 as a single-variable 'x'
from the values 0 to 10.
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 2: Quantum Mechanics ──────────────────────────────────────────

[PROMPT]
[TITLE] Rabi Oscillation in a Two-Level System [/TITLE]
[SUBJECT] Quantum Information [/SUBJECT]
[CATEGORY] Physics [/CATEGORY]
[SUBCATEGORY] Quantum & Formal [/SUBCATEGORY]
[PROMPTBODY]
A two-level quantum system is driven by a resonant field with Rabi
frequency Ω = 2π × 10 MHz. Starting in the ground state |0⟩, compute
the probability of finding the system in |1⟩ at time t = 25 ns.
Show the full time evolution using the rotating wave approximation.
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 3: Series Convergence ─────────────────────────────────────────

[PROMPT]
[TITLE] Determine convergence of alternating series [/TITLE]
[SUBJECT] Alternating Series [/SUBJECT]
[CATEGORY] Mathematics [/CATEGORY]
[SUBCATEGORY] Series Analysis [/SUBCATEGORY]
[PROMPTBODY]
Determine whether the series Σ(n=1,∞) (-1)^n · n / (n² + 1) converges
absolutely, conditionally, or diverges. Apply the alternating series
test and the absolute convergence test.
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 4: Machine Learning ───────────────────────────────────────────

[PROMPT]
[TITLE] Derive the attention mechanism gradient [/TITLE]
[SUBJECT] Attention Mechanisms [/SUBJECT]
[CATEGORY] Computer Science [/CATEGORY]
[SUBCATEGORY] Machine Learning [/SUBCATEGORY]
[PROMPTBODY]
Derive the gradient of scaled dot-product attention
A(Q,K,V) = softmax(QK^T / √d_k) V with respect to Q.
Show the full chain rule expansion and identify which terms
contribute to vanishing gradients for large d_k.
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 5: Category Theory ────────────────────────────────────────────

[PROMPT]
[TITLE] Verify adjunction between free and forgetful functors [/TITLE]
[SUBJECT] Category Theory (Core) [/SUBJECT]
[CATEGORY] Mathematics [/CATEGORY]
[SUBCATEGORY] Category Theory [/SUBCATEGORY]
[PROMPTBODY]
Prove that the free functor F: Set → Grp is left adjoint to the
forgetful functor U: Grp → Set by constructing the unit and counit
natural transformations and verifying the triangle identities.
[/PROMPTBODY]
[/PROMPT]


# ── EXAMPLE 6: Pedagogy ───────────────────────────────────────────────────

[PROMPT]
[TITLE] Design scaffolded lesson for eigenvalues [/TITLE]
[SUBJECT] Scaffolding [/SUBJECT]
[CATEGORY] Education [/CATEGORY]
[SUBCATEGORY] Pedagogy [/SUBCATEGORY]
[PROMPTBODY]
Design a 3-phase scaffolded lesson introducing eigenvalues to
undergraduate students who understand matrix multiplication but have
not seen determinants. Use concrete 2×2 examples with geometric
interpretation before introducing the characteristic equation.
[/PROMPTBODY]
[/PROMPT]


# ── QUICK REFERENCE: Available Categories ─────────────────────────────────
#
# CATEGORY          | SUBCATEGORY                    | Λ Range
# ──────────────────|────────────────────────────────|──────────
# Mathematics       | Series Analysis                | Λ1–Λ10
# Mathematics       | Calculus                       | Λ11–Λ20
# Mathematics       | Topology & Geometry            | Λ21–Λ30
# Mathematics       | Algebra & Discrete             | Λ31–Λ40
# Mathematics       | Category Theory                | Λ86–Λ90
# Mathematics       | Higher Category Theory         | Λ161–Λ175
# Mathematics       | Advanced Structures            | Λ76–Λ85
# Physics           | Quantum & Formal               | Λ91–Λ100
# Computer Science  | Machine Learning               | Λ41–Λ50
# Computer Science  | Programming Language Theory    | Λ56–Λ60
# Education         | Pedagogy                       | Λ51–Λ55
# Education         | Meta-Pedagogy                  | Λ61–Λ70
# Education         | Russian Scientific Curriculum  | Λ111–Λ120
# Education         | Content Generation             | Λ131–Λ140
# Engineering       | Software Architecture          | Λ71–Λ75
# Engineering       | Orchestration                  | Λ101–Λ110
# Engineering       | Kernel Infrastructure          | Λ121–Λ130
# Engineering       | Codex & Governance             | Λ301–Λ325
# Philosophy        | Modal & Meta-Semantic          | Λ201–Λ250
# Philosophy        | Omniversal Logic               | Λ251–Λ300
# Governance        | System Governance              | Λ901–Λ905
# Governance        | Pre-Distinction                | Meta10
# ──────────────────────────────────────────────────────────────
