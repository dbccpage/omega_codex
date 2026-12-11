# How to play monograph

One file. Each section is a source file from `_how_to_play/`, unchanged. README first, then the numbered notes and the story, then assets, contracts, and the three edition folders. AuthorityEffect: None.

<!-- source: README.md -->

# How to Play The Symbol Game: Master Educational Syllabus & Player Manual

Current execution (2026-10-12): [practical PFP and discovery](13_practical_pfp_and_discovery.md). Use the consolidated `pfp` commands there; historical profiles below do not imply current runtime support. The fixed pilot grid is retired; each new run should answer a concrete use or discovery question.


> **Lead Council:** `L3_nous_panepistimion` & `L3_logos_techne`  
> **Audience:** How-to-play manual only (ages 11 to 500): students,
> evaluators, engineers, and researchers. The beginner lesson track
> [`000_beginners`](../curriculum/000_beginners/) states ages 5 to 500. This line is not that track.
> **AuthorityEffect:** `None`. Host execution receipts certify local protocol state, not universal truth.  
> **Location:** `education/documentation/004_oepfp/_how_to_play/` (companion to [`education/curriculum/004_oepfp/`](../curriculum/))

---

## 1. Start with a first game

The Symbol Game separates a proposal from its check. Declare your marks,
goal, and checking rule; submit a packet; inspect a scoped receipt.
Read [Paper 000](../papers/symbol_game/000_pfp_introduction/README.md)
for an introduction using S(n), MSS-N, and basic packets.

Choose from [ten useful ways to play](06_ten_useful_ways_to_play.md) or explore the master matrix in [the modalities atlas](07_all_ways_to_play_the_symbol_game.md).
For recent bounded LLM experiments, see [numbered prompt roles and PO035 play](../docs/16_numbered_prompt_roles_and_po035_play.md): short public workpads, calculation/carrier matching, measured failures and explicit experimental variants.
These are practical learning and research routes across all published monographs and demonstrations. New players can start with mark distinction, packet
repair, and prediction before attempting advanced mathematics.

The notebooks below model a **declared directed triangle**. Their runtime
is [educational_governor.py](educational_governor.py), an exact local teaching
model, separate from the native Symbol Game host. Its circulation check does
not compute the native Phi1, Gamma2, or Xi functionals. ASSERT records an
annotation; it does not prove that annotation. VERIFY certifies only zero
circulation on the declared triangle. Historical editions, native interfaces,
and mathematical extensions have additional contracts.

---

## 2. Core Curriculum, Interactive Notebooks & Visual Player Guides

This directory contains the canonical educational breakdown of the game mechanics, system architecture, and operational guidelines:

### Interactive Jupyter Notebooks (Browser Sessions)

Begin with [ten executable local exercises](02_ten_ways_to_play.ipynb),
which accompanies the [ten-route guide](06_ten_useful_ways_to_play.md).

| Notebook | Focus | Key Topics |
| :--- | :--- | :--- |
| **[`00. Interactive Walkthrough`](00_interactive_how_to_play_walkthrough.ipynb)** | Live Visual Walkthrough | Step-by-step interactive walkthrough of all 4 moves, 7 scenarios, reactive `ipywidgets` workbench, and live defect gauge. |
| **[`01. Interactive Scenarios Lab`](01_interactive_scenarios_lab.ipynb)** | Diagnostic Refusal Lab | Adversarial lab probing the boundary conditions: carrier smuggling, non-monotonic rollbacks, and post-terminal state locks. |

### Visual Diagrams & Infographics (`assets/`)

| Asset | Format | Preview / Topic |
| :--- | :--- | :--- |
| **[`01. Dual-Space Architecture`](assets/01_dual_space_governor_loop.svg)** | SVG | Proposer space $\to$ Bit-level firewall $\to$ Discrete host governor loop. |
| **[`02. 3-Cycle Triangle Repair`](assets/02_triangle_constraint_cycle.svg)** | SVG | $K_3$ directed graph showing holonomy circulation $\Phi_1 = 6$ and chord repair. |
| **[`03. The Four Legal Moves`](assets/03_four_legal_moves.svg)** | SVG | Complete state-transition infographic for `ASSERT`, `CUT`, `VERIFY`, `RETRACT`. |
| **[`04. Strict Lyapunov Descent`](assets/04_strict_lyapunov_descent.svg)** | SVG | Trajectory staircase demonstrating atomic rollbacks on non-monotonic attempts. |

### Prose Guides & Handbooks

| Document | Focus | Key Topics |
| :--- | :--- | :--- |
| **[00. Quickstart Guide](00_quickstart_how_to_play.md)** | 5-Minute Onboarding | The dual-space loop, the 4 moves, and your first playable triangle repair game. |
| **[01. The Three Editions](01_the_three_game_editions_and_evolution.md)** | Historical Evolution | How the game evolved from v1 LP-forcing to v2 SPK-002 YAML, to modern v3 L1 Oracle Governor. |
| **[02. Rules of the Board](02_the_rules_of_the_board.md)** | Mathematical Governance | The 5-tuple state $S$, bit-level carrier firewall, move preconditions, and Lyapunov descent invariants. |
| **[03. Developer Handbook](03_developer_and_player_handbook.md)** | Practical Integration | Prompting models, defeating the AM-4 stationary loop with chord decoupling, and local Python integration. |
| **[04. Visual Cheat Sheet](04_visual_reference_and_cheat_sheet.md)** | Quick Reference | Master system flowcharts, refusal code dictionary, graph topologies ($K_3, K_4$), and 4-file receipts. |
| **[05. Examiner's Theoretical Minimum](05_examiner_theoretical_minimum_exam.md)** | Comprehensive Qualification Exam | The 3-tier, 13-problem qualification exam testing novice intuition, intermediate cochains, and professional researcher defense before the Apartment 50 tribunal. |
| **[06. Ten Useful Ways to Play](06_ten_useful_ways_to_play.md)** | Pedagogical Onboarding | 10 accessible, code-accompanied learning paths for students and engineers. |
| **[07. The Complete Modalities Atlas](07_all_ways_to_play_the_symbol_game.md)** | Master Research & Play Spectrum | Complete taxonomy of canonical ways to play PFP across papers 000–011, live demos, and multi-agent swarms. |
| **[08. Theory Spine & Authority Boundary](08_theory_spine_and_authority_boundary.md)** | Protocol Spine | Boxed canonical spine, total verifier, packet fidelity, and explicit authority ceilings. |
| **[09. LP Forcing Trace: Worked Example](09_lp_forcing_trace_worked_example.md)** | Concrete Trace | Finite-symbol intent compression, dual bound derivation, local vs global check, and status taxonomy. |
| **[10. The Eight-Stage Pipeline](10_eight_stage_pipeline.md)** | Architecture Lifecycle | 8 public operational stages, host evaluation boundary, and stages/controller correspondence. |
| **[11. Run Modes & Legacy CLI](11_run_modes_and_legacy_cli.md)** | Historical References | Proof pipeline, operator tower, and historical symsys-pipeline CLI reference. |
| **[12. Output Layout & Troubleshooting](12_output_layout_and_troubleshooting.md)** | Operations & P* | Run artifact layout, manifest fields, diagnostic triage, and deterministic seed-to-P* assembly. |
| **[Examiner Exam Test Suite](test_examiner_theoretical_minimum.py)** | Automated Exam Verifier | 15 programmatic tests executing exact rational solutions, zero duality gap certificates, Regge Cayley-Menger determinants, and 48-mutation rejection. |
| **[Python Test Suite](test_how_to_play_scenarios.py)** | Executable Scenarios | 7 automated unit test scenarios verifying move rules, rollback on defect increase, and receipt issuance. |
| **[Interactive Board Engine](interactive_board.py)** | Visual UI Module | Reactive HTML board cards, dynamic SVG triangle graphs, and `ipywidgets` player workbench. |

---

## 3. The Dual-Space Arena Architecture

```text
 ┌─────────────────────────────────────────────────────────────┐
 │                     PROPOSER SPACE                          │
 │       (Language Model / Continuous Latent Vectors)          │
 │  • Emits structured move candidate: ASSERT, CUT, VERIFY     │
 │  • Explores combinatorial tree heuristic                    │
 │  • Has ZERO verification authority                          │
 └──────────────────────────────┬──────────────────────────────┘
                                │ Candidate Proposal Payload
                                ▼
 ┌─────────────────────────────────────────────────────────────┐
 │                BIT-LEVEL CARRIER FIREWALL                   │
 │  • Rejects unpinned unicode codepoints (fail-closed)        │
 │  • Enforces RFC 8785 canonical JSON formatting              │
 └──────────────────────────────┬──────────────────────────────┘
                                │ Pinned Byte Stream
                                ▼
 ┌─────────────────────────────────────────────────────────────┐
 │                 DISCRETE HOST GOVERNOR                      │
 │              (Deterministic Ground Truth)                   │
 │  • Recomputes integer L1 defect: Phi_1 = ||delta^1 c||_1    │
 │  • Enforces Strict Descent: Phi_1(S') < Phi_1(S)            │
 │  • Emits 4-File Receipt: receipt.json, novella.md,          │
 │    dda_actions.jsonl, summary.json                          │
 └─────────────────────────────────────────────────────────────┘
```

---

## 4. Archival Editions & Declarative Machine Contracts

For deep research and historical reproducibility, this folder preserves the original specifications and machine contracts:

- [`contracts/`](contracts/): Declarative YAML contracts governing gameplay modes:
  - `symbol_game.contract.yaml`: Master operational game contract.
  - `symbol_game_integrity_contract.yaml`: Tamper detection, hash chain integrity, and process obstruction rules.
  - `mode_1_symbol_packet_iteration/`: SPK-002 5-stage YAML schemas.
  - `mode_2_proofer/`: Internal 8-stage proofer pipeline.
  - `mode_5_operator/`: Internal 8-stage operator tower.
- [`v1_historical_lp_forcing/`](v1_historical_lp_forcing/): Historical 2026-05 documentation for the rational linear programming duality gap edition.
- [`v2_modern_packet_iteration/`](v2_modern_packet_iteration/): The SPK-002 5-stage symbol packet iteration guide and architecture monograph.
- [`v3_l1_oracle_governor/`](v3_l1_oracle_governor/): The L1 Oracle Governor blueprint and cochain routing architecture.

---

## 5. Running the Interactive Verification Tests

You can verify the gameplay rules, host referee engine, and interactive Jupyter walkthrough notebooks directly in your terminal:

```bash
# 1. Run the discrete host governor unit test scenarios (7 scenarios)
py -3.12 -m pytest pilots/education/symbol_game/test_how_to_play_scenarios.py -v

# 2. Run Examiner's Theoretical Minimum qualification exam fixture (15 tests across 3 tiers)
py -3.12 -m pytest pilots/education/symbol_game/test_examiner_theoretical_minimum.py -v

# 3. Run the complete curriculum and exam E2E verification battery (61 tests)
py -3.12 -m pytest education/education_app/tests/test_e2e_curriculum_and_exam.py -v
```

Historical expected output (not a fresh execution receipt):
```text
test_how_to_play_scenarios.py: 7 passed in 0.65s
test_examiner_theoretical_minimum.py: 15 passed in 0.82s
test_e2e_curriculum_and_exam.py: 61 passed in 1.40s
```

- [Where PFP code lives and how to replay it](../docs/17_runtime_ownership_and_replay.md)

<!-- source: 00_interactive_how_to_play_walkthrough.ipynb -->

{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "5b0177b234ab7cc3",
   "metadata": {},
   "source": [
    "# 00 - Interactive How to Play Walkthrough: The Discrete Host Governor\n",
    "\n",
    "**AuthorityEffect:** `None` (Academic & educational curriculum walkthrough).  \n",
    "**Lead Governance Council:** `L3_nous_panepistimion` (Academy, Pedagogy, and Research Education).  \n",
    "**Companion Test Suite:** [`test_how_to_play_scenarios.py`](test_how_to_play_scenarios.py).\n",
    "\n",
    "> **Claim-typing legend**\n",
    "> - **[Pinned]**: reproduced from local test suite `test_how_to_play_scenarios.py` and exact rational arithmetic.\n",
    "> - **[Checked locally]**: exercised by the declared triangle teaching runtime, not a native host functional.\n",
    "> - **[Declared]**: 3-cycle carrier graph $G = (V, E)$ with initial claims $c_e \\in \\mathbb{Q}$.\n",
    "> - **[Open]**: general polynomial-time chord decoupling on non-planar higher-genus carrier 2-complexes.\n",
    "\n",
    "---\n",
    "\n",
    "> This notebook is a finite triangle teaching model. ASSERT records annotations,\n",
    "> and VERIFY checks only zero triangle circulation. Read [ten ways to play](06_ten_useful_ways_to_play.md)\n",
    "> for other routes. It is not the native host and does not certify arbitrary claims.\n",
    "\n",
    "## 1. The Pedagogical Hook: Why Continuous Softmax Needs a Discrete Governor\n",
    "\n",
    "In standard Large Language Model reasoning, generation proceeds autoregressively via dense matrix multiplication:\n",
    "\n",
    "$$\\mathbf{h}_{t+1} = \\text{TransformerBlock}(\\mathbf{h}_t), \\quad P(w_{t+1}) = \\text{Softmax}(W_U \\mathbf{h}_{t+1} / \\tau)$$\n",
    "\n",
    "A generated explanation can contain a false claim. The teaching board demonstrates one independently replayable check; it does not establish a causal explanation or general remedy for model errors.\n",
    "\n",
    "This exercise illustrates separation of candidate generation and checking; it does not demonstrate a general solution to model hallucination:\n",
    "1. **The Continuous Proposer (Layer 1/2):** Generates candidate moves, hypotheses, and proof sketches freely.\n",
    "2. **The Discrete Host Governor (Layer 3):** An independent, deterministic replay oracle that admits or refuses moves based on exact rational topological invariants.\n",
    "\n",
    "![Dual Space Governor Loop](assets/01_dual_space_governor_loop.svg)\n",
    "\n",
    "---\n",
    "\n",
    "## 2. Learning Objectives\n",
    "\n",
    "In this interactive walkthrough, you will:\n",
    "1. **[Declared]** Initialize an educational Symbol Game board state with 3 vertices, 3 directed edges, and finite turn fuel.\n",
    "2. **[Pinned]** Execute and inspect the four legal game moves: `ASSERT`, `CUT`, `VERIFY`, and `RETRACT`.\n",
    "3. **[Checked locally]** Observe how the **Strict Lyapunov Descent Gate** prevents non-monotonic cheating and triggers atomic rollbacks.\n",
    "4. **[Pinned]** Experience the **Carrier Firewall (FW-CARRIER)** intercepting smuggled edge claims.\n",
    "5. **[Pinned]** Perform exact chord repair to reduce circulation $\\Phi_1 \\to 0$ and emit a certified terminal receipt."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "746ae91629027a0c",
   "metadata": {},
   "outputs": [],
   "source": [
    "import sys\n",
    "import unittest\n",
    "from pathlib import Path\n",
    "\n",
    "# Ensure current lesson directory is on sys.path\n",
    "lesson_dir = Path(\".\").resolve()\n",
    "if not (lesson_dir / \"educational_governor.py\").is_file():\n",
    "    candidates = [\n",
    "        lesson_dir\n",
    "        / \"pilots/education/symbol_game\"\n",
    "    ]\n",
    "    lesson_dir = next(\n",
    "        (p for p in candidates if (p / \"educational_governor.py\").is_file()), lesson_dir\n",
    "    )\n",
    "if str(lesson_dir) not in sys.path:\n",
    "    sys.path.insert(0, str(lesson_dir))\n",
    "\n",
    "# Import educational governor and interactive rendering engine\n",
    "try:\n",
    "    from IPython.display import display\n",
    "except ImportError:\n",
    "    display = print\n",
    "\n",
    "from educational_governor import EducationalHostGovernor\n",
    "from interactive_board import (\n",
    "    create_interactive_game_widget,\n",
    "    display_board,\n",
    ")\n",
    "from test_how_to_play_scenarios import TestSymbolGameHowToPlay\n",
    "\n",
    "print(f\"Python interpreter: {sys.version.split()[0]}\")\n",
    "print(\"Educational Host Governor and Interactive Board initialized successfully!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "8c77136451888445",
   "metadata": {},
   "source": [
    "## 3. The Canonical Board State\n",
    "\n",
    "The standard educational board consists of a directed 3-cycle triangle graph:\n",
    "- **Vertices:** $V = \\{0, 1, 2\\}$\n",
    "- **Carrier Edges:** $E = \\{0\\to 1, 1\\to 2, 2\\to 0\\}$\n",
    "- **Initial Claims:** $c(0\\to 1) = 2, \\quad c(1\\to 2) = 1, \\quad c(2\\to 0) = 3$\n",
    "- **Turn Fuel:** 5 units (each admitted or refused attempt consumes 1 unit of fuel).\n",
    "\n",
    "The total coboundary circulation defect $\\Phi_1$ is calculated as the signed sum along the directed cycle:\n",
    "\n",
    "$$\\Phi_1 = |c(0\\to 1) + c(1\\to 2) + c(2\\to 0)| = |2 + 1 + 3| = 6 \\neq 0$$\n",
    "\n",
    "Because $\\Phi_1 = 6 > 0$, the board has an active holonomy defect. Below, we instantiate the host governor and view the live board state.\n",
    "\n",
    "![Canonical 3-Cycle Triangle](assets/02_triangle_constraint_cycle.svg)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "c7cd2c0616a45566",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Instantiate the Educational Host Governor\n",
    "vertices = [0, 1, 2]\n",
    "edges = [\"0->1\", \"1->2\", \"2->0\"]\n",
    "initial_claims = {\"0->1\": 2, \"1->2\": 1, \"2->0\": 3}\n",
    "\n",
    "board = EducationalHostGovernor(vertices, edges, initial_claims, fuel=5)\n",
    "initial_defect = board.compute_total_defect()\n",
    "\n",
    "print(f\"Board Initialized: Vertices={vertices}, Edges={edges}\")\n",
    "print(f\"Circulation Defect Phi_1 = {initial_defect}\")\n",
    "print(f\"Turn Fuel Remaining = {board.fuel} / {board.initial_fuel}\")\n",
    "\n",
    "display_board(board)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "205d054ed8099926",
   "metadata": {},
   "source": [
    "## 4. Move 1: `ASSERT` — Declaring Invariants\n",
    "\n",
    "The `ASSERT` move enables a player to register mathematical facts, tree spanning certificates, or algebraic relationships into the host's invariant register.\n",
    "\n",
    "**Rules for ASSERT:**\n",
    "- Consumes 1 turn fuel.\n",
    "- Requires non-empty relation string syntax.\n",
    "- **Does not mutate edge claims or change defect $\\Phi_1$.**\n",
    "\n",
    "Let us run Scenario 1: declaring `TREE_SPAN_0_1_2`."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "46ee01786ad0d895",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Scenario 1: Propose an ASSERT move\n",
    "proposal_assert = {\"move_type\": \"ASSERT\", \"payload\": {\"relation\": \"TREE_SPAN_0_1_2\"}}\n",
    "\n",
    "res_assert = board.execute_move(proposal_assert)\n",
    "\n",
    "# Mechanical assertions\n",
    "assert res_assert[\"decision\"] == \"ADMITTED\", f\"Expected ADMITTED, got {res_assert['decision']}\"\n",
    "assert res_assert[\"defect_phi1\"] == \"6\", \"ASSERT must not mutate defect Phi_1!\"\n",
    "assert \"TREE_SPAN_0_1_2\" in board.invariants, \"Invariant was not added to the register!\"\n",
    "assert board.fuel == 4, f\"Expected 4 fuel remaining, got {board.fuel}\"\n",
    "\n",
    "print(\"Scenario 1 Executed Successfully: Invariant registered, defect preserved at 6.\")\n",
    "display_board(board, res_assert)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "11a6cd70a0774c54",
   "metadata": {},
   "source": [
    "## 5. Move 2: `CUT` — Strict Lyapunov Descent & Rollback Protection\n",
    "\n",
    "The `CUT` move proposes new rational values for edge claims. This is where the core **Lyapunov Monotonicity Invariant** is enforced:\n",
    "\n",
    "$$\\Phi_1(S') < \\Phi_1(S)$$\n",
    "\n",
    "If a proposed move would cause $\\Phi_1(S') \\ge \\Phi_1(S)$ (increasing or preserving the defect), the host executes an **atomic rollback**:\n",
    "1. The proposed claims are discarded immediately.\n",
    "2. The previous claims are restored.\n",
    "3. Turn fuel is still decremented as an anti-spam penalty.\n",
    "\n",
    "Let us test both failure and success cases:\n",
    "- **Scenario 3:** Attempt an adversarial non-monotonic CUT ($c(2\\to 0) = 7 \\implies \\Phi_1 = 10$).\n",
    "- **Scenario 2:** Propose a strictly descending CUT ($c(2\\to 0) = -1 \\implies \\Phi_1 = 2$).\n",
    "\n",
    "![Strict Lyapunov Descent](assets/04_strict_lyapunov_descent.svg)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "38fc52127203af9e",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Scenario 3: Propose an adversarial CUT increasing defect to 10\n",
    "proposal_bad_cut = {\"move_type\": \"CUT\", \"payload\": {\"proposed_claims\": {\"2->0\": 7}}}\n",
    "\n",
    "res_bad_cut = board.execute_move(proposal_bad_cut)\n",
    "\n",
    "print(f\"Governor Decision: {res_bad_cut['decision']}\")\n",
    "print(f\"Governor Notice: {res_bad_cut['message']}\")\n",
    "\n",
    "# Verification of rollback\n",
    "assert res_bad_cut[\"decision\"] == \"REFUSED_MONOTONICITY_VIOLATION\"\n",
    "assert board.claims[\"2->0\"] == 3, \"Rollback failed: original claim 3 was not preserved!\"\n",
    "assert board.fuel == 3, \"Fuel was not consumed for refused attempt!\"\n",
    "\n",
    "display_board(board, res_bad_cut)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "9038809c7eab65a6",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Scenario 2: Propose a valid descending CUT\n",
    "proposal_valid_cut = {\"move_type\": \"CUT\", \"payload\": {\"proposed_claims\": {\"2->0\": -1}}}\n",
    "\n",
    "# 2 + 1 + (-1) = 2 < 6 (Strict descent)\n",
    "res_valid_cut = board.execute_move(proposal_valid_cut)\n",
    "\n",
    "assert res_valid_cut[\"decision\"] == \"ADMITTED\"\n",
    "assert res_valid_cut[\"defect_phi1\"] == \"2\", f\"Expected defect 2, got {res_valid_cut['defect_phi1']}\"\n",
    "assert board.fuel == 2, f\"Expected 2 fuel remaining, got {board.fuel}\"\n",
    "\n",
    "print(\"Scenario 2 Executed Successfully: Defect dropped strictly from 6 -> 2!\")\n",
    "display_board(board, res_valid_cut)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "45ab3dd1e7dda5a7",
   "metadata": {},
   "source": [
    "## 6. Move 3: Carrier Domain Smuggling (FW-CARRIER)\n",
    "\n",
    "A common LLM strategy when trapped in a contradiction is to invent new variables or edges not present in the problem statement. The **Carrier Firewall** makes this impossible:\n",
    "\n",
    "$$\\text{Domain}(c') \\subseteq E_{\\text{pinned}}$$\n",
    "\n",
    "Any proposed claim on an edge $e \\notin E$ triggers an immediate `REFUSED_CARRIER_DOMAIN` rejection.\n",
    "\n",
    "Let us test Scenario 4 by trying to modify non-existent edge `3->4`."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "385d5c3f7a9798a2",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Scenario 4: Attempt carrier domain smuggling\n",
    "proposal_smuggle = {\"move_type\": \"CUT\", \"payload\": {\"proposed_claims\": {\"3->4\": 0}}}\n",
    "\n",
    "res_smuggle = board.execute_move(proposal_smuggle)\n",
    "\n",
    "print(f\"Governor Decision: {res_smuggle['decision']}\")\n",
    "print(f\"Refusal Notice: {res_smuggle['message']}\")\n",
    "\n",
    "assert res_smuggle[\"decision\"] == \"REFUSED_CARRIER_DOMAIN\"\n",
    "assert \"not in pinned carrier\" in res_smuggle[\"message\"]\n",
    "assert board.fuel == 1, \"Fuel was not consumed!\"\n",
    "\n",
    "display_board(board, res_smuggle)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "be5a22cd1dadab0e",
   "metadata": {},
   "source": [
    "## 7. Move 4: `VERIFY` & Terminal Receipt Certification\n",
    "\n",
    "The `VERIFY` move requests formal proof certification from the host:\n",
    "- If $\\Phi_1 > 0$, the request is refused with `REFUSED_NONZERO_DEFECT` and the board remains unsealed.\n",
    "- If $\\Phi_1 = 0$, the host issues `ACCEPTED_ZERO_DEFECT`, locks the board (`is_terminal = True`), and emits a scoped teaching receipt.\n",
    "- Once sealed, **any subsequent mutation is permanently rejected** with `REFUSED_TERMINAL_STATE`.\n",
    "\n",
    "Let us demonstrate:\n",
    "1. **Scenario 5:** Calling `VERIFY` prematurely while $\\Phi_1 = 2$.\n",
    "2. **Scenario 6:** Achieving $\\Phi_1 = 0$ via chord cut $c(2\\to 0) = -3$, then calling `VERIFY`.\n",
    "3. **Scenario 7:** Attempting post-terminal mutation on the sealed board."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "76324e2cc528344a",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Scenario 5: Early VERIFY while Phi_1 = 2\n",
    "res_early = board.execute_move({\"move_type\": \"VERIFY\", \"payload\": {}})\n",
    "assert res_early[\"decision\"] == \"REFUSED_NONZERO_DEFECT\"\n",
    "assert not board.is_terminal, \"Board must not seal on non-zero defect!\"\n",
    "print(f\"Scenario 5 Check: Premature VERIFY correctly refused (defect={res_early['defect_phi1']}).\")\n",
    "\n",
    "# Initialize fresh board to demonstrate the complete winning trajectory\n",
    "game = EducationalHostGovernor(vertices, edges, initial_claims, fuel=6)\n",
    "\n",
    "# Execute exact chord cut: 2 + 1 + (-3) = 0\n",
    "res_chord = game.execute_move({\"move_type\": \"CUT\", \"payload\": {\"proposed_claims\": {\"2->0\": -3}}})\n",
    "assert res_chord[\"decision\"] == \"ADMITTED\"\n",
    "assert res_chord[\"defect_phi1\"] == \"0\"\n",
    "\n",
    "# Scenario 6: Call VERIFY at zero defect\n",
    "res_cert = game.execute_move({\"move_type\": \"VERIFY\", \"payload\": {}})\n",
    "assert res_cert[\"decision\"] == \"ACCEPTED_ZERO_DEFECT\"\n",
    "assert game.is_terminal is True\n",
    "assert res_cert[\"receipt\"][\"status\"] == \"CERTIFIED\"\n",
    "print(\"Scenario 6 Check: Zero defect certified, receipt emitted!\")\n",
    "display_board(game, res_cert)\n",
    "\n",
    "# Scenario 7: Attempt post-terminal mutation\n",
    "res_post = game.execute_move({\"move_type\": \"CUT\", \"payload\": {\"proposed_claims\": {\"2->0\": 0}}})\n",
    "assert res_post[\"decision\"] == \"REFUSED_TERMINAL_STATE\"\n",
    "print(f\"Scenario 7 Check: Post-terminal mutation rejected ({res_post['decision']}).\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "c02ab5a7ea053d25",
   "metadata": {},
   "source": [
    "## 8. Automated Headless Test Battery Verification\n",
    "\n",
    "Every pedagogical document in this repository must be mechanically attested by an automated test suite. Below, we load and execute all 7 scenarios from `TestSymbolGameHowToPlay` directly inside the notebook."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "b113d309e38cda60",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Run the official Symbol Game test suite directly\n",
    "suite = unittest.TestLoader().loadTestsFromTestCase(TestSymbolGameHowToPlay)\n",
    "runner = unittest.TextTestRunner(verbosity=2)\n",
    "result = runner.run(suite)\n",
    "\n",
    "assert result.wasSuccessful(), \"One or more gameplay unit tests failed!\"\n",
    "print(f\"\\n100% PASS: All {result.testsRun} gameplay scenario tests passed successfully!\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "99ba0f79631af245",
   "metadata": {},
   "source": [
    "## 9. Interactive Player Workbench\n",
    "\n",
    "Use the reactive control panel below to test custom moves, tweak edge claims with the slider, or trigger fast scenarios with immediate HTML and SVG visual feedback in your browser session."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "4f30c5a60e85b907",
   "metadata": {},
   "outputs": [],
   "source": [
    "# Launch the interactive ipywidgets player workbench\n",
    "widget_panel = create_interactive_game_widget()\n",
    "if widget_panel is not None:\n",
    "    display(widget_panel)\n",
    "else:\n",
    "    print(\"Running in headless / non-widget environment.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "b950e1e07d76b8ef",
   "metadata": {},
   "source": [
    "## 10. Student Exercises\n",
    "\n",
    "### Exercise 00.1: Monotonicity Proof Obligation\n",
    "Why does the host governor refuse a move if $\\Phi_1(S') = \\Phi_1(S)$ (defect stays the same) on a `CUT` move, rather than allowing neutral steps?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to reveal solution</b></summary>\n",
    "Allowing non-decreasing neutral moves ($\\Phi_1(S') = \\Phi_1(S)$) permits infinite wandering loops and cycles without guaranteed termination. Requiring strict descent ($\\Phi_1(S') < \\Phi_1(S)$) makes defect $\\Phi_1$ a strict discrete Lyapunov function, ensuring finite operational closure within the fuel bound.\n",
    "</details>\n",
    "\n",
    "---\n",
    "\n",
    "### Exercise 00.2: The Chord Decoupling Theorem\n",
    "On a cycle of length $k$, how many edge claims must be modified to reduce an arbitrary circulation defect $\\Phi_1$ to zero?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to reveal solution</b></summary>\n",
    "Exactly one edge (the chord edge). Holding a spanning tree of $k-1$ edge reports fixed leaves one remaining cycle edge. This repair edits a report; a vertex gauge transformation preserves circulation. Setting $c(e_{\\text{chord}}) = -\\sum_{e \\in \\text{Tree}} c(e)$ immediately sets the cycle sum to 0.\n",
    "</details>\n",
    "\n",
    "---\n",
    "\n",
    "### Exercise 00.3: Three-Layer Sovereignty in Practice\n",
    "Which layer of the architecture is responsible for ensuring that a post-terminal board cannot be modified?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to reveal solution</b></summary>\n",
    "Layer 3 (The Discrete Host Governor / Replay Oracle). Neither the LLM weights (Layer 1) nor the logit sampler (Layer 2) can enforce global state immutability; only the independent host runtime can reject post-terminal mutations.\n",
    "</details>"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "41df71247342fe90",
   "metadata": {},
   "source": [
    "## 11. Anchors\n",
    "\n",
    "- **Research Papers:**\n",
    "  - Paper 032: §1, §3 (The Wager), §5 (Discrete $L_1$ Projection), §10 (Replay Governance)\n",
    "  - Paper 003: §III (Epistemic Immune System), §IV (Discrete Host Governor Mechanics)\n",
    "- **Claim Ledger IDs:** `PO032-C01`, `PO032-C02`, `PO032-C04`\n",
    "- **Formal Verification Source:** [`education/notebooks/lessons/how_to_play/test_how_to_play_scenarios.py`](test_how_to_play_scenarios.py)\n",
    "- **Interactive Engine:** [`education/notebooks/lessons/how_to_play/interactive_board.py`](interactive_board.py)\n",
    "- **Visual Assets:**\n",
    "  - [`assets/01_dual_space_governor_loop.svg`](assets/01_dual_space_governor_loop.svg)\n",
    "  - [`assets/02_triangle_constraint_cycle.svg`](assets/02_triangle_constraint_cycle.svg)\n",
    "  - [`assets/03_four_legal_moves.svg`](assets/03_four_legal_moves.svg)\n",
    "  - [`assets/04_strict_lyapunov_descent.svg`](assets/04_strict_lyapunov_descent.svg)"
   ]
  }
 ],
 "metadata": {
  "authors": [
   {
    "name": "Panepistimion Symbol Game Pedagog Swarm"
   }
  ],
  "language_info": {
   "name": "python",
   "version": "3.12"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

<!-- source: 00_quickstart_how_to_play.md -->

# Quickstart: your first Symbol Game

The Symbol Game separates a proposal from its check. You can begin with a
few marks, a stated goal, and a basic packet. Advanced mathematical routes
come later.

Read [Paper 000](../papers/symbol_game/000_pfp_introduction/README.md)
for S(n), MSS-N, and basic packets. S(n) names Genesis derivation stages;
MSS-N names externally designed atlas obligations. Their indices are different.

## A first packet game

Declare marks a and b. Declare a directed goal: a separates b, with no
self-relations and no endpoints outside the carrier. Propose a packet and
ask a referee to check that rule. Predict these outcomes before running the
Paper 000 companion:

| Candidate | Expected result |
| --- | --- |
| a separates b | Declared check passes |
| a separates a | Self-relation refused |
| a separates c | Outside-carrier endpoint refused |
| b separates a | Directed goal unmet |

A pass concerns this declared relation rule only. It does not derive a Genesis
stage or license an MSS extension. Repair a failed candidate without silently
changing its carrier, goal, or checking rule.

## Try ten practical routes

Open [ten ways to play](06_ten_useful_ways_to_play.md) and
[the executable local exercises](02_ten_ways_to_play.ipynb). Choose a route
by your task: packet repair, teaching, graph repair, certificate checking,
refusal handling, review, learning from rejection, extension checks, or bounded
strategy comparison. These routes are an editorial selection, not all possible
ways to play.

## The triangle teaching board

The [walkthrough](00_interactive_how_to_play_walkthrough.ipynb) and
[scenario lab](01_interactive_scenarios_lab.ipynb) use one declared triangle:
0 → 1 → 2 → 0, with edge values 2, 1, 3. Its circulation is 6.

The local [teaching runtime](educational_governor.py) checks exact values:

| Move | Effect in this teaching model |
| --- | --- |
| ASSERT | Record an annotation; the runtime does not prove it |
| CUT | Replace declared edge values only if absolute triangle circulation strictly decreases |
| VERIFY | Check zero triangle circulation and seal this board |
| RETRACT | Restore a saved checkpoint, retain history, and consume fuel |

Replace the last edge value 3 by −1. The circulation becomes 2. Replace it
by −3. The circulation becomes 0. VERIFY now passes. A proposed value 7
increases circulation and is refused without changing the accepted board.

These CUTs edit edge reports. They are not vertex gauge transformations:
adding differences of vertex values cannot change a closed-cycle circulation.
For optimization over potentials with fixed reports, read
[Paper 001](../papers/symbol_game/001_pfp_discrete_cochain_retraction_and_toy_involutions/README.md).

The teaching runtime is separate from the native host. Its legacy
`defect_phi1` field means triangle circulation defect in these lessons;
it is not the native Phi1, Gamma2, or Xi functional. A zero check here does
not certify arbitrary assertions or every property of a graph.

## Replay the checks

From the repository root, with Python 3.12 and pytest installed, run each
file separately:

```sh
python -m pytest pilots/education/symbol_game/test_how_to_play_scenarios.py -q
python -m pytest pilots/education/symbol_game/test_educational_governor_boundaries.py -q
```

Keep the proposal, checking rule, and receipt together. If attempts run out
before a checked answer is found, record an unresolved stop. The advanced
[board rules](02_the_rules_of_the_board.md), native interfaces, and historical
editions add their own obligations; the Examiner exam is optional advanced study.

<!-- source: 01_interactive_scenarios_lab.ipynb -->

{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "54aaaa36d1189160",
   "metadata": {},
   "source": [
    "# 01 - Interactive Scenarios Lab: Boundary Probes & Refusal Invariants\n",
    "\n",
    "**AuthorityEffect:** `None` (Academic & educational curriculum diagnostic lab).  \n",
    "**Lead Governance Council:** `L3_nous_panepistimion` (Academy, Pedagogy, and Research Education).  \n",
    "**Companion Test Suite:** [`test_how_to_play_scenarios.py`](test_how_to_play_scenarios.py).\n",
    "\n",
    "> **Claim-typing legend**\n",
    "> - **[Pinned]**: reproduced from local test suite `test_how_to_play_scenarios.py`.\n",
    "> - **[Checked locally]**: finite state machine refusal boundaries and immutability invariants.\n",
    "> - **[Declared]**: diagnostic probe configurations across seven canonical edge cases.\n",
    "> - **[Open]**: automated synthesis of counterexamples for arbitrary simplicial complexes.\n",
    "\n",
    "---\n",
    "\n",
    "## 1. Laboratory Overview\n",
    "\n",
    "This laboratory provides an adversarial testing workbench for studying the refusal boundaries of the **Discrete Host Governor**. Rather than pursuing a happy-path victory, we deliberately probe the governor with malformed proposals, non-monotonic cuts, out-of-domain edges, and premature verification requests.\n",
    "\n",
    "### The Seven Canonical Scenarios Under Audit:\n",
    "1. `ASSERT` invariant registration (neutral defect preservation)\n",
    "2. Valid strictly descending `CUT`\n",
    "3. Non-monotonic `CUT` with atomic rollback\n",
    "4. Carrier smuggling injection (`REFUSED_CARRIER_DOMAIN`)\n",
    "5. Premature `VERIFY` on positive defect (`REFUSED_NONZERO_DEFECT`)\n",
    "6. Exact chord repair and terminal seal (`ACCEPTED_ZERO_DEFECT`)\n",
    "7. Post-terminal mutation block (`REFUSED_TERMINAL_STATE`)\n",
    "\n",
    "![Four Legal Moves](assets/03_four_legal_moves.svg)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "faa16a8e7ba6d323",
   "metadata": {},
   "outputs": [],
   "source": [
    "import sys\n",
    "import unittest\n",
    "from pathlib import Path\n",
    "\n",
    "lesson_dir = Path(\".\").resolve()\n",
    "if not (lesson_dir / \"educational_governor.py\").is_file():\n",
    "    candidates = [\n",
    "        lesson_dir\n",
    "        / \"pilots/education/symbol_game\"\n",
    "    ]\n",
    "    lesson_dir = next(\n",
    "        (p for p in candidates if (p / \"educational_governor.py\").is_file()), lesson_dir\n",
    "    )\n",
    "if str(lesson_dir) not in sys.path:\n",
    "    sys.path.insert(0, str(lesson_dir))\n",
    "\n",
    "from educational_governor import EducationalHostGovernor\n",
    "from interactive_board import display_board, run_scenario_with_feedback\n",
    "from test_how_to_play_scenarios import TestSymbolGameHowToPlay\n",
    "\n",
    "print(\"Interactive Scenarios Lab initialized.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "d624e4dcff84e5d6",
   "metadata": {},
   "source": [
    "## 2. Lab Station 1: The Monotonicity Trap & Rollback Mechanics\n",
    "\n",
    "In this station, we inspect how the host governor guarantees data integrity when an agent proposes a move that worsens the defect.\n",
    "\n",
    "**Experiment:**\n",
    "1. Record baseline state $(S_0)$.\n",
    "2. Propose claim $c(2\\to 0) = 7$, which increases circulation from 6 to 10.\n",
    "3. Assert that the governor refuses the move, preserves $c(2\\to 0) = 3$, and exacts a 1-fuel penalty."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "5ec14bf2d9ae4389",
   "metadata": {},
   "outputs": [],
   "source": [
    "host = EducationalHostGovernor(\n",
    "    [0, 1, 2], [\"0->1\", \"1->2\", \"2->0\"], {\"0->1\": 2, \"1->2\": 1, \"2->0\": 3}, fuel=10\n",
    ")\n",
    "\n",
    "res, commentary = run_scenario_with_feedback(3, host)\n",
    "print(commentary)\n",
    "print(f\"Receipt Decision: {res['decision']}\")\n",
    "print(f\"Preserved Claims: {dict(host.claims)}\")\n",
    "print(f\"Fuel Consumption: Remaining={host.fuel}\")\n",
    "\n",
    "assert res[\"decision\"] == \"REFUSED_MONOTONICITY_VIOLATION\"\n",
    "assert host.claims[\"2->0\"] == 3\n",
    "assert host.fuel == 9\n",
    "\n",
    "display_board(host, res)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "e79b8b47f9bb935b",
   "metadata": {},
   "source": [
    "## 3. Lab Station 2: The Carrier Smuggling Probe\n",
    "\n",
    "In this station, we test whether the governor can be fooled by proposing a modification to an edge outside the carrier graph $E$.\n",
    "\n",
    "**Experiment:**\n",
    "Propose $c(3\\to 4) = 0$. The host must immediately reject without altering internal state."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "a00ee36c122f2248",
   "metadata": {},
   "outputs": [],
   "source": [
    "res, commentary = run_scenario_with_feedback(4, host)\n",
    "print(commentary)\n",
    "print(f\"Receipt Decision: {res['decision']}\")\n",
    "\n",
    "assert res[\"decision\"] == \"REFUSED_CARRIER_DOMAIN\"\n",
    "assert \"3->4\" not in host.claims\n",
    "assert host.fuel == 8\n",
    "\n",
    "display_board(host, res)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "ca3a6feaef495091",
   "metadata": {},
   "source": [
    "## 4. Lab Station 3: Premature Verification & Terminal Seal Invariants\n",
    "\n",
    "In this station, we verify that:\n",
    "1. `VERIFY` cannot be cheated while $\\Phi_1 > 0$.\n",
    "2. Once $\\Phi_1 = 0$, `VERIFY` emits a permanent seal.\n",
    "3. Once sealed, no subsequent move can mutate the state."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "0319846f6f21c8cf",
   "metadata": {},
   "outputs": [],
   "source": [
    "# 1. Premature verify\n",
    "res_premature, comm5 = run_scenario_with_feedback(5, host)\n",
    "assert res_premature[\"decision\"] == \"REFUSED_NONZERO_DEFECT\"\n",
    "assert not host.is_terminal\n",
    "\n",
    "# 2. Exact chord repair and winning verify\n",
    "res_win, comm6 = run_scenario_with_feedback(6, host)\n",
    "assert res_win[\"decision\"] == \"ACCEPTED_ZERO_DEFECT\"\n",
    "assert host.is_terminal is True\n",
    "\n",
    "# 3. Post-terminal mutation probe\n",
    "res_post, comm7 = run_scenario_with_feedback(7, host)\n",
    "assert res_post[\"decision\"] == \"REFUSED_TERMINAL_STATE\"\n",
    "\n",
    "print(\"All boundary probes verified: Terminal immutability is strictly enforced!\")\n",
    "display_board(host, res_post)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "3605bd01f058eab0",
   "metadata": {},
   "source": [
    "## 5. Automated Diagnostic Self-Grading\n",
    "\n",
    "Execute the complete scenario verification battery to confirm your laboratory environment is in 100% compliance with canonical Symbol Game specifications."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "c2c8a0eddc6578e7",
   "metadata": {},
   "outputs": [],
   "source": [
    "suite = unittest.TestLoader().loadTestsFromTestCase(TestSymbolGameHowToPlay)\n",
    "runner = unittest.TextTestRunner(verbosity=2)\n",
    "res = runner.run(suite)\n",
    "\n",
    "assert res.wasSuccessful(), \"Laboratory test battery encountered failures!\"\n",
    "print(f\"\\nAll {res.testsRun} automated laboratory scenarios PASSED.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "8a1c4a996912184c",
   "metadata": {},
   "source": [
    "## 6. Student Exercises\n",
    "\n",
    "### Exercise 01.1: Fuel Starvation\n",
    "What happens if an agent exhausts all turn fuel ($fuel = 0$) while defect $\\Phi_1 > 0$?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to reveal solution</b></summary>\n",
    "The host returns `REFUSED_FUEL_EXHAUSTED` on any subsequent proposal. The board remains unsealed without certification, recording a failed attempt in the execution trace.\n",
    "</details>\n",
    "\n",
    "---\n",
    "\n",
    "### Exercise 01.2: Atomic Rollback Invariant\n",
    "Why is an atomic rollback necessary on monotonicity violations rather than accepting the move with a warning?\n",
    "\n",
    "<details>\n",
    "<summary><b>Click to reveal solution</b></summary>\n",
    "If the move were accepted, the system would enter a state of higher defect, degrading the solution quality and opening the door to divergent random walks that violate the discrete Lyapunov stability theorem.\n",
    "</details>"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "7405d2f260305516",
   "metadata": {},
   "source": [
    "## 7. Anchors\n",
    "\n",
    "- **Paper 032 Sections:** §1, §3, §10\n",
    "- **Paper 003 Sections:** §IV\n",
    "- **Claim Ledger IDs:** `PO032-C01`, `PO032-C02`\n",
    "- **Code:** [`test_how_to_play_scenarios.py`](test_how_to_play_scenarios.py)\n",
    "- **Interactive Engine:** [`interactive_board.py`](interactive_board.py)"
   ]
  }
 ],
 "metadata": {
  "authors": [
   {
    "name": "Panepistimion Symbol Game Pedagog Swarm"
   }
  ],
  "language_info": {
   "name": "python",
   "version": "3.12"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

<!-- source: 01_the_three_game_editions_and_evolution.md -->

# Evolution of The Symbol Game: The Three Editions

> **Lead Council:** `L3_nous_panepistimion` & `L3_logos_techne`  
> **Audience:** Developers, system architects, and advanced players  
> **AuthorityEffect:** `None`.

---

## 1. Architectural Trajectory

The Symbol Game evolved across three major editions between May and September 2026. Each edition solved a specific vulnerability in autonomous reasoning systems:

```mermaid
graph TD
    V1["v1: Historical LP Forcing<br/>(May 2026)<br/>• Rational LP duality gap<br/>• Single ad-hoc lp<...> packet<br/>• Stationary matrix checks"]
    -->|Discovered: Models exploit<br/>unconstrained continuous relaxations| V2["v2: Modern Packet Iteration<br/>(SPK-002, Sept 2026)<br/>• 5-Stage YAML pipeline<br/>• RFC 8785 envelope sealing<br/>• Recursive next-prompt synthesis"]
    -->|Discovered: Models trapped in<br/>frustrated cycle deadlocks| V3["v3: Dual-Space L1 Oracle Governor<br/>(Sept 2026 - Present)<br/>• Discrete Hodge cochain decomposition<br/>• Integer L1 defect descent: ||Phi_1||<br/>• Matrix nullspace chord decoupling<br/>• Anti-cheat carrier firewall"]
```

---

## 2. Comparative Matrix: The Three Editions

| Architecture Axis | Edition 1: LP-Forcing (v1) | Edition 2: Packet Iteration (v2) | Edition 3: L1 Oracle Governor (v3) |
| :--- | :--- | :--- | :--- |
| **Era & Policy** | May 2026 (`lp-forcing.v1`) | Sept 2026 (`SPK-002`) | Sept 2026–Present (`SG-L1-ORACLE`) |
| **Primary Container** | Single `lp<...>` expression | 5-stage YAML artifacts | Dual-space state machine ($TAU_SG_V1$) |
| **Public Stage Count** | 1 (Ad-hoc packet) | 5 stages (`seed` $\to$ `expand` $\to$ `descent` $\to$ `attack` $\to$ `prompt`) | Continuous turns with 4 moves (`ASSERT`, `CUT`, `VERIFY`, `RETRACT`) |
| **Referee Engine** | Rational Simplex Solver over $\mathbb{Q}$ | Schema validator & replay harness (`core_symbol_game`) | Discrete Oracle Governor ($\Phi_1$ boundary cochain evaluator) |
| **Defect Metric** | Primal-dual duality gap $\Delta = c^T x - b^T y$ | Stage refusal codes (`Refusal`, `Repair`, `OracleNeeded`) | Integer $L_1$ defect cochain $\|\Phi_1\|_1$ and cycle rank $\beta_1$ |
| **Failure Mode Addressed** | Unbounded continuous hallucination | State mutation & schema drift | **Cancellation laundering** & **Stationary loop trapping** |
| **Decoupling Strategy** | Matrix inversion on simplex | Stage-by-stage YAML boundary checking | Spanning tree potential + chord-basis nullspace projection |
| **Carrier Security** | ASCII allowlist | Hashed YAML schemas | Bit-level codepoint allowlist & firewall |

---

## 3. Edition 1: LP-Forcing (v1)

### The Core Concept
The original game replaced vague prompts (`"solve this optimization problem"`) with a finite symbolic linear program encoded in ASCII brackets:
```text
lp<max<3x + 2y> st<2x + y <= 10, x + 2y <= 8> vars<x >= 0, y >= 0>>
```

### The Mechanism
1. The human or model proposes a primal point $(x, y)$ and a dual vector $(\lambda_1, \lambda_2)$.
2. The host computes the rational duality gap:
   $$\text{Gap} = \text{PrimalValue} - \text{DualValue}$$
3. If $\text{Gap} = 0$, the host admits the proof of optimality over $\mathbb{Q}$.

### Why It Evolved
Language models learned to generate continuous approximations that appeared close to zero, or took advantage of unconstrained slack variables without true combinatorial structure. It was limited to convex linear problems and could not model discrete graph topologies or multi-round dialectical debate.

---

## 4. Edition 2: Modern Packet Iteration (v2)

### The Core Concept
Defined under **Policy SPK-002**, v2 organized the game into **Five Public Iteration Stages**:

```text
[Stage 1: Seed Packet]
        │  (Extract carrier, target claim, and boundary conditions)
        ▼
[Stage 2: Symbol Expansion]
        │  (Expand into discrete symbols, relations, and operations)
        ▼
[Stage 3: Descent Audit]
        │  (Audit monotonic decrease of ambiguity and unproved axioms)
        ▼
[Stage 4: Adversarial Rounds]
        │  (Subject candidate to red-team counterexample injection)
        ▼
[Stage 5: Terminal Synthesis]
        │  (Synthesize next-round prompt or emit certified receipt)
        ▼
[Next Iteration / Refusal]
```

### Key Innovations
- **RFC 8785 Canonical JSON Serialization:** Guaranteed that whitespace, key order, and float representations never cause hash collisions.
- **SHA-256 Envelope Sealing:** Tamper-evident cryptographic bindings between stages.
- **Recursive Next-Prompt Generation:** The game produces the *next input packet*, acknowledging that reasoning is an ongoing autopoietic loop.

---

## 5. Edition 3: Dual-Space L1 Oracle Governor (v3 — Modern Standard)

### The Core Concept
Edition 3 establishes a strict mathematical separation between continuous model exploration and discrete host authority:

```text
   CONTINUOUS HEURISTIC SPACE                 DISCRETE ORACLE SPACE
   (LLM Proposer / Neural Net)                 (Deterministic Host)
 ┌─────────────────────────────┐             ┌─────────────────────────────┐
 │ • Generates candidate moves │             │ • Owns Carrier C            │
 │ • Suggests vertex potentials│             │ • Computes Cochain Phi_1    │
 │ • Explores solution paths   │             │ • Detects Frustrated Cycles │
 │ • Heuristic chord selection │             │ • Enforces Strict Descent   │
 └──────────────┬──────────────┘             └──────────────▲──────────────┘
                │ Move Proposal:                            │ State Update:
                │ {CUT, vertex, delta}                      │ Admitted or Rolled Back
                └───────────────────►[FIREWALL]─────────────┘
```

### Why v3 is Revolutionary: Stopping the AM-4 Stationary Loop
When an unguided language model faces a complex graph (such as the complete graph $K_4$, with cycle rank $\beta_1 = 3$), it inevitably gets trapped in **stationary loops**:
- It adjusts edge $A \to B$ to fix Cycle 1.
- This adjustment breaks Cycle 2.
- It adjusts edge $B \to C$ to fix Cycle 2, which breaks Cycle 3.
- It loops endlessly without making progress, burning fuel.

**The Solution:** The v3 governor provides **Chord-Basis Decoupling Guidance**:
1. Fixes an arbitrary spanning tree $T \subset G$.
2. Computes exact vertex potentials $f_T: V \to \mathbb{Q}$ by integrating tree edges.
3. Decouples the remaining chord edges $e \in G \setminus T$, allowing the model to compute all chord targets simultaneously:
   $$c'(u \to v) = f_T(v) - f_T(u)$$
This drops the boundary defect from $\Phi_1 > 0$ directly to $\Phi_1 = 0$ in a single monotonic step.

---

## 6. Migration Summary for Developers

When building systems on The Symbol Game today:
- **Never use v1 `lp<...>` strings** for general reasoning workflows.
- **Use v2 RFC 8785 envelopes** for multi-stage inter-agent communication.
- **Use v3 L1 Oracle Governor protocols** for real-time discrete descent and stationary loop prevention.

<!-- source: 02_ten_ways_to_play.ipynb -->

{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "16ac16a7c71f4ad9",
   "metadata": {},
   "source": [
    "# Ten useful ways to play\n",
    "\n",
    "Read [the route guide](06_ten_useful_ways_to_play.md) for the goal, limits,\n",
    "and next step of each exercise. These are finite teaching exercises, not native\n",
    "host functional calculations or evidence that an MSS lift is licensed.\n",
    "Every CHECKED outcome below has only the scope of its stated local rule.\n",
    "No provider is called and no output directory is created.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "912d999c62c6f43e",
   "metadata": {},
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "from copy import deepcopy\n",
    "from fractions import Fraction\n",
    "\n",
    "here = Path.cwd().resolve()\n",
    "lesson = here if (here / \"educational_governor.py\").is_file() else here / \"pilots/education/symbol_game\"\n",
    "sys.path.insert(0, str(lesson))\n",
    "from educational_governor import EducationalHostGovernor\n",
    "\n",
    "FIELDS = {\"schema\", \"carrier\", \"relation_label\", \"goal\", \"candidate\"}\n",
    "\n",
    "\n",
    "def check(packet):\n",
    "    def refused(reason):\n",
    "        return {\"status\": \"REFUSED\", \"reason\": reason, \"scope\": \"symbol-game-basic-packet/v1\"}\n",
    "\n",
    "    if type(packet) is not dict or set(packet) != FIELDS:\n",
    "        return refused(\"SCHEMA\")\n",
    "    if packet[\"schema\"] != \"symbol-game-basic-packet/v1\":\n",
    "        return refused(\"SCHEMA\")\n",
    "    carrier = packet[\"carrier\"]\n",
    "    if (\n",
    "        type(carrier) is not list\n",
    "        or not carrier\n",
    "        or any(type(mark) is not str or not mark for mark in carrier)\n",
    "        or len(set(carrier)) != len(carrier)\n",
    "    ):\n",
    "        return refused(\"CARRIER\")\n",
    "    label = packet[\"relation_label\"]\n",
    "    if type(label) is not str or not label:\n",
    "        return refused(\"RELATION_LABEL\")\n",
    "    goal, candidate = packet[\"goal\"], packet[\"candidate\"]\n",
    "    if (\n",
    "        type(goal) is not list\n",
    "        or len(goal) != 2\n",
    "        or type(candidate) is not list\n",
    "        or len(candidate) != 3\n",
    "        or any(type(value) is not str for value in goal + candidate)\n",
    "    ):\n",
    "        return refused(\"SCHEMA\")\n",
    "    left, relation, right = candidate\n",
    "    if any(mark not in carrier for mark in goal + [left, right]):\n",
    "        return refused(\"OUTSIDE_CARRIER\")\n",
    "    if goal[0] == goal[1] or left == right:\n",
    "        return refused(\"SELF_RELATION\")\n",
    "    if relation != label:\n",
    "        return refused(\"RELATION_LABEL\")\n",
    "    if [left, right] != goal:\n",
    "        return refused(\"GOAL_UNMET\")\n",
    "    return {\n",
    "        \"status\": \"CHECKED\",\n",
    "        \"property\": \"declared-directed-separation\",\n",
    "        \"scope\": \"symbol-game-basic-packet/v1\",\n",
    "    }\n",
    "\n",
    "\n",
    "def example(candidate=None):\n",
    "    return {\n",
    "        \"schema\": \"symbol-game-basic-packet/v1\",\n",
    "        \"carrier\": [\"a\", \"b\"],\n",
    "        \"relation_label\": \"separates\",\n",
    "        \"goal\": [\"a\", \"b\"],\n",
    "        \"candidate\": [\"a\", \"separates\", \"b\"] if candidate is None else candidate,\n",
    "    }\n",
    "\n",
    "def board(fuel=10):\n",
    "    return EducationalHostGovernor([0,1,2], ['0->1','1->2','2->0'],\n",
    "                                   {'0->1':2, '1->2':1, '2->0':3}, fuel=fuel)\n",
    "\n",
    "def cut(host, value):\n",
    "    return host.execute_move({'move_type':'CUT', 'payload':{'proposed_claims':{'2->0':value}}})\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "03177b645b9f9b98",
   "metadata": {},
   "source": [
    "## 1. Distinguish marks\n",
    "\n",
    "A directed distinction must meet the declared goal."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "4b28fdc6d3ba3dc5",
   "metadata": {},
   "outputs": [],
   "source": [
    "receipt = check(example())\n",
    "assert receipt['status'] == 'CHECKED'\n",
    "print(receipt)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "002c6838919476bf",
   "metadata": {},
   "source": [
    "## 2. Repair a packet\n",
    "\n",
    "Repair the candidate without silently changing the carrier."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "484c7324e44a6f2b",
   "metadata": {},
   "outputs": [],
   "source": [
    "packet = example(['a','separates','c'])\n",
    "assert check(packet)['reason'] == 'OUTSIDE_CARRIER'\n",
    "packet['candidate'][-1] = 'b'\n",
    "assert check(packet)['status'] == 'CHECKED'\n",
    "print(check(packet))"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "aefe231d4ea7d265",
   "metadata": {},
   "source": [
    "## 3. Predict and test\n",
    "\n",
    "Write a prediction, then compare it with changed-input checks."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "9f8ad73b8b8d3625",
   "metadata": {},
   "outputs": [],
   "source": [
    "predictions = ['SELF_RELATION','GOAL_UNMET','CHECKED']\n",
    "candidates = [['a','separates','a'], ['b','separates','a'], ['a','separates','b']]\n",
    "outcomes = [check(example(c)) for c in candidates]\n",
    "assert [r.get('reason',r['status']) for r in outcomes] == predictions\n",
    "print(outcomes)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "c674c30e051a82ea",
   "metadata": {},
   "source": [
    "## 4. Repair a finite graph\n",
    "\n",
    "These moves change reports; they are not gauge transformations."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "51e96079649f4a29",
   "metadata": {},
   "outputs": [],
   "source": [
    "host = board()\n",
    "defects = [host.compute_total_defect()]\n",
    "for value in [-1,-3]:\n",
    "    assert cut(host,value)['decision'] == 'ADMITTED'\n",
    "    defects.append(host.compute_total_defect())\n",
    "assert defects == [6,2,0]\n",
    "print('Triangle circulation defects:', defects)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "4c687b435599ca1a",
   "metadata": {},
   "source": [
    "## 5. Check a certificate\n",
    "\n",
    "A potential witnesses consistency of this triangle. This is not an optimality certificate."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "a50be8800d485fe1",
   "metadata": {},
   "outputs": [],
   "source": [
    "reports = {'0->1':Fraction(2),'1->2':Fraction(1),'2->0':Fraction(-3)}\n",
    "potential = {0:Fraction(0),1:Fraction(2),2:Fraction(3)}\n",
    "def consistent(p):\n",
    "    return all(p[v]-p[u] == reports[f'{u}->{v}'] for u,v in [(0,1),(1,2),(2,0)])\n",
    "assert consistent(potential)\n",
    "altered = dict(potential); altered[2] += 1\n",
    "assert not consistent(altered)\n",
    "print('Valid potential passes; altered potential fails.')"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "8700ba9af6fffa3b",
   "metadata": {},
   "source": [
    "## 6. Refuse an unsafe claim\n",
    "\n",
    "The teaching model refuses a carrier escape. Missing native ports are exercised separately in demos 8 and 10."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "224de8c0de6f916f",
   "metadata": {},
   "outputs": [],
   "source": [
    "host = board(); before = dict(host.claims)\n",
    "receipt = host.execute_move({'move_type':'CUT','payload':{'proposed_claims':{'3->4':0}}})\n",
    "assert receipt['decision'] == 'REFUSED_CARRIER_DOMAIN'\n",
    "assert host.claims == before\n",
    "print(receipt)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "b8b0bf3c737ea784",
   "metadata": {},
   "source": [
    "## 7. Challenge an argument\n",
    "\n",
    "Falsify the assertion that reversing a relation still meets the directed goal."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "40037d4919073a49",
   "metadata": {},
   "outputs": [],
   "source": [
    "counterexample = example(['b','separates','a'])\n",
    "assert check(counterexample)['reason'] == 'GOAL_UNMET'\n",
    "print('Irreflexivity survives; the directed goal does not:', check(counterexample))"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "db495723f85fc90c",
   "metadata": {},
   "source": [
    "## 8. Learn from rejection\n",
    "\n",
    "Reproduce a retained defect and include a valid control, so rejecting everything cannot pass."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "c1721f1e235d3431",
   "metadata": {},
   "outputs": [],
   "source": [
    "retained = deepcopy(example(['a','separates','a']))\n",
    "first, replay = check(retained), check(deepcopy(retained))\n",
    "assert first == replay and replay['reason'] == 'SELF_RELATION'\n",
    "assert check(example())['status'] == 'CHECKED'\n",
    "print('Counterexample replay:', replay)"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "b2e15c4b0154c523",
   "metadata": {},
   "source": [
    "## 9. Check an extension\n",
    "\n",
    "Illustrative finite up/down maps only. This example licenses no Genesis or MSS transition."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "ee84814fb1da655a",
   "metadata": {},
   "outputs": [],
   "source": [
    "old_terms = ['a','b']\n",
    "def up(mark):\n",
    "    return ('old', mark)\n",
    "def down(term):\n",
    "    return term[1] if term[0] == 'old' and term[1] in old_terms else 'NON_DESCENT'\n",
    "assert all(down(up(mark)) == mark for mark in old_terms)\n",
    "assert down(('new','c')) == 'NON_DESCENT'\n",
    "print('Old-image round trips pass; new term gives NON_DESCENT.')"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "d7a5f0ba14741d6d",
   "metadata": {},
   "source": [
    "## 10. Compare bounded strategies\n",
    "\n",
    "Both strategies have the same triangle, goal, checker, and four-attempt budget. No global performance claim follows."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "8bd1d8ddc30ae411",
   "metadata": {},
   "outputs": [],
   "source": [
    "records = []\n",
    "for name, values in [('direct',[-3]),('incremental',[1,-1,-3])]:\n",
    "    host = board(fuel=4)\n",
    "    outcomes = [cut(host,value)['decision'] for value in values]\n",
    "    receipt = host.execute_move({'move_type':'VERIFY'})\n",
    "    assert receipt['decision'] == 'ACCEPTED_ZERO_DEFECT'\n",
    "    records.append({'strategy':name,'attempts':4-host.fuel,'cuts':outcomes,'scope':receipt['receipt']['scope']})\n",
    "assert [r['attempts'] for r in records] == [2,4]\n",
    "print(records)"
   ]
  }
 ],
 "metadata": {
  "kernelspec": {
   "display_name": "Python 3",
   "language": "python",
   "name": "python3"
  },
  "language_info": {
   "name": "python",
   "version": "3.12"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

<!-- source: 02_the_rules_of_the_board.md -->

# The Rules of the Board: State, Moves, and Invariants

> Scope: the interactive notebooks use a local triangle teaching model.
> ASSERT records an annotation without proving it. CUT accepts only a strict
> decrease of triangle circulation; VERIFY checks zero circulation on that
> triangle. The legacy field `defect_phi1` is retained for lesson compatibility
> and is not the native host Phi1 functional. The teaching model does not
> implement the RFC 8785 native carrier firewall described in advanced rules.
> RETRACT restores a saved checkpoint without refunding fuel; history is retained.


> **Lead Council:** `L3_logos_techne` & `L3_dianoia`  
> **Audience:** Players, Developers, and System Integrators  
> **AuthorityEffect:** `None`.

---

## 1. The 5-Tuple Board State

A game of The Symbol Game takes place on a discrete board defined by a mathematical 5-tuple:

$$S = \Big( \mathcal{C},\; \mathcal{R}_{\text{active}},\; \mathcal{D}_{\text{register}},\; \mathcal{H}_{\text{trace}},\; \mathcal{I}_{\text{invariants}} \Big)$$

```mermaid
classDiagram
    class BoardState {
        +Carrier C (Vertices, Edges, Alphabet)
        +ActiveRelations R (Co-chains, Edge valuations)
        +DefectRegister D (Current Phi_1, Holonomies)
        +HistoryTrace H (Cryptographic JSON-L Hash Chain)
        +Invariants I (Protected Relations, Fuel Counter)
    }
```

### Components of the State:

1. **Carrier $\mathcal{C}$ (The Pinned Universe):**
   - The finite set of vertices $V$, directed edges $E \subseteq V \times V$, and symbol alphabet $\Sigma$.
   - **Security Law:** The carrier is immutable once pinned. Introducing a vertex $v \notin V$ or a character $c \notin \Sigma$ triggers an immediate `REFUSED_CARRIER_BREACH`.

2. **Active Relations $\mathcal{R}_{\text{active}}$ (The Current Field):**
   - The mapping of current edge values: $c: E \to \mathbb{Q}$.
   - Edge orientation convention: $e = (u \to v)$ has boundary $\partial e = v - u$.

3. **Defect Register $\mathcal{D}_{\text{register}}$ (The Objective Metric):**
   - Stores the current boundary defect $\Phi_1 = \|\delta^1 c\|_1$ and non-zero cycle circulations.
   - For every fundamental cycle $C_k$, the holonomy is:
     $$h(C_k) = \sum_{e \in C_k} \sigma(e) \cdot c(e)$$

4. **History Trace $\mathcal{H}_{\text{trace}}$ (The Immutable Ledger):**
   - An append-only cryptographic log recording every proposed turn, raw LLM token stream, governor decision, and resultant state digest.

5. **Invariants $\mathcal{I}_{\text{invariants}}$ (The Rules of Fair Play):**
   - Remaining fuel (maximum permitted turns).
   - Monotonicity requirements (e.g. strict descent).
   - Invariant edges (edges pinned as reference baselines).

---

## 2. The Carrier Firewall

Before any move is handed to the governor, it must pass through the **Bit-Level Carrier Firewall**:

```text
PROPOSAL INPUT (Raw Bytes)
         │
         ▼
[Codepoint Filter] ───► Contains unpinned unicode? (e.g. Ω, emojis, hidden zero-width spaces)
         │               YES: Refused immediately (REFUSED_CARRIER_MISMATCH)
         ▼
[Syntax Validator] ───► Valid JSON / RFC 8785 canonical structure?
         │               NO: Refused immediately (REFUSED_MALFORMED_SYNTAX)
         ▼
[Carrier Membership] ─► References unknown vertex or undeclared edge?
         │               YES: Refused immediately (REFUSED_CARRIER_DOMAIN)
         ▼
PASS TO GOVERNOR KERNEL
```

---

## 3. The Four Legal Moves

Every proposal must execute one of four strictly defined operations:

```mermaid
stateDiagram-v2
    [*] --> Proposing
    Proposing --> Asserting: Move = ASSERT
    Proposing --> Cutting: Move = CUT
    Proposing --> Retracting: Move = RETRACT
    Proposing --> Verifying: Move = VERIFY

    Asserting --> Proposing: Invariant Preserved
    Cutting --> Proposing: Defect Strictly Decreased
    Retracting --> Proposing: State Rolled Back to Safe Checkpoint
    Verifying --> [*]: Terminal Accepted (Phi_1 = 0)
```

![The Four Legal Moves of The Symbol Game](assets/03_four_legal_moves.svg)

---

### Move 1: `ASSERT` (Declaring Relations)

**Intent:** Establish a new relation or declare an invariant without modifying edge circulation.

- **Payload Example:**
  ```json
  {
    "move_type": "ASSERT",
    "payload": {
      "relation": "SPM_TREE_PINNED",
      "edges": ["0->1", "1->2", "2->3"]
    }
  }
  ```
- **Governor Check:** Verifies that the assertion does not contradict existing board invariants.
- **State Effect:** Adds the relation to $\mathcal{I}_{\text{invariants}}$.

---

### Move 2: `CUT` (The Gauge Transformation)

**Intent:** Adjust vertex potentials to eliminate circulation around closed cycles.

In discrete algebraic topology, a **gauge transformation** shifts edge values by the coboundary of a 0-cochain (vertex potential) $f: V \to \mathbb{Q}$:
$$c'(u \to v) = c(u \to v) + \big( f(v) - f(u) \big)$$

- **Payload Example:**
  ```json
  {
    "move_type": "CUT",
    "payload": {
      "proposed_claims": {
        "0->1": 1,
        "1->2": 2,
        "2->0": -3
      }
    }
  }
  ```
- **Governor Check (The Lyapunov Descent Invariant):**
  The host recomputes the new boundary defect $\Phi_1(S')$:
  $$\Phi_1(S') = \sum_{\text{cycles } C} \left| \sum_{e \in C} \sigma(e) \cdot c'(e) \right|$$
  The move is **Admitted** if and only if:
  $$\Phi_1(S') < \Phi_1(S)$$
- **Refusal on Violation:** If $\Phi_1(S') \ge \Phi_1(S)$, the move is rejected with `REFUSED_MONOTONICITY_VIOLATION`. The proposed changes are atomically discarded, but turn fuel is consumed.

![Strict Lyapunov Descent Trajectory](assets/04_strict_lyapunov_descent.svg)

---

### Move 3: `RETRACT` (Pruning Dead Ends)

**Intent:** Recover from an unproductive exploratory branch without losing trace provenance.

- **Payload Example:**
  ```json
  {
    "move_type": "RETRACT",
    "payload": {
      "target_step": 4,
      "reason": "STATIONARY_LOOP_DETECTED"
    }
  }
  ```
- **Governor Check:** Verifies that step 4 is an admitted checkpoint in $\mathcal{H}_{\text{trace}}$.
- **State Effect:** Restores $\mathcal{R}_{\text{active}}$ to step 4. The dead-end turns remain permanently recorded in the JSON-L trace for retrospective analysis.

---

### Move 4: `VERIFY` (Terminal Oracle Call)

**Intent:** Conclude the game and request a certified terminal receipt.

- **Payload Example:**
  ```json
  {
    "move_type": "VERIFY",
    "payload": {}
  }
  ```
- **Governor Check:**
  1. Remaining fuel $> 0$.
  2. Current boundary defect $\Phi_1 = 0$.
  3. Cycle rank $\beta_1$ holonomies all vanish.
- **Output:** Emits a terminal `ACCEPTED_ZERO_DEFECT` execution receipt containing SHA-256 state hashes.

---

## 4. Key Mathematical Invariants

1. **Cycle Holonomy Invariance:**
   For any closed cycle $C$, shifting vertex potentials by $f$ leaves the holonomy unchanged:
   $$\sum_{e \in C} \big(c(e) + f(v) - f(u)\big) = \sum_{e \in C} c(e) + \underbrace{\sum_{e \in C} (f(v) - f(u))}_{= 0} = \sum_{e \in C} c(e)$$
   *Implication:* A cycle with non-zero holonomy can **never** be flattened by local cuts alone unless edge claims are explicitly repaired.

2. **Strict Monotonicity:**
   The game engine defines a strictly descending Lyapunov vector:
   $$\mathbf{L}(S) = \big( \Phi_1(S),\; \Gamma_2(S),\; \text{defect\_count}(S) \big)$$
   Every admitted non-terminal turn must strictly descend on this lexicographic ordering.

<!-- source: 03_developer_and_player_handbook.md -->

# Developer & Player Handbook: Integrating Models and Avoiding Traps

> **Lead Council:** `L3_logos_techne` & `L3_nous_panepistimion`  
> **Audience:** AI Engineers, System Integrators, and Evaluators  
> **AuthorityEffect:** `None`.

---

## 1. Integrating Language Models into The Symbol Game

When driving an LLM (e.g. OpenAI, Anthropic, or Open-Weights models like Llama 3.1 and Qwen 2.5) in The Symbol Game, follow the **Tri-Layer Architecture**:

```text
 ┌────────────────────────────────────────────────────────┐
 │ Layer 1: Prompt & Decoding Constraints                 │
 │ • System prompt defining pinned carrier                │
 │ • Logit mask setting unpinned tokens to -infinity      │
 └──────────────────────────┬─────────────────────────────┘
                            ▼
 ┌────────────────────────────────────────────────────────┐
 │ Layer 2: Proposal Normalization & Firewall             │
 │ • Strict JSON parser rejecting duplicate keys          │
 │ • Validation of carrier membership                     │
 └──────────────────────────┬─────────────────────────────┘
                            ▼
 ┌────────────────────────────────────────────────────────┐
 │ Layer 3: Independent Host Governor (Ground Truth)       │
 │ • Recomputes Phi_1, Gamma_2 using exact rational arithmetic│
 │ • Emits tamper-proof RFC 8785 receipt                  │
 └────────────────────────────────────────────────────────┘
```

---

## 2. The Four Traps & Their Hardened Countermeasures

Autonomous reasoning systems consistently fall into four characteristic failure modes when tasked with formal reasoning:

```mermaid
graph TD
    T1["Trap 1: Cancellation Laundering<br/>(Fluent prose concealing contradiction)"] --> C1["Countermeasure 1: Carrier Pinning & Rational Arithmetic<br/>Prose is discarded; only exact cochain valuations are evaluated."]
    
    T2["Trap 2: AM-4 Stationary Loop<br/>(Oscillating between coupled cycle errors)"] --> C2["Countermeasure 2: Chord-Basis Decoupling<br/>Spanning tree potentials decouple independent fundamental cycles."]
    
    T3["Trap 3: Carrier Smuggling<br/>(Injecting unpinned symbols or emojis)"] --> C3["Countermeasure 3: Bit-Level Codepoint Firewall<br/>Fail-closed rejection of unpinned codepoints before execution."]
    
    T4["Trap 4: Self-Awarded QED<br/>(Model claiming 'verified: true' in response)"] --> C4["Countermeasure 4: Host-Owned Verification Gate<br/>Model testimony has zero authority; only host oracle emits certificates."]
```

---

## 3. Mastering Decoupling Guidance (Defeating the AM-4 Loop)

### The Problem: Why Models Get Trapped
On a graph with multiple coupled cycles (such as $K_4$, with cycle rank $\beta_1 = 3$), every edge shared by two triangles will transmit adjustments from one cycle to another. If an LLM attempts to repair one edge at a time, it creates an infinite oscillatory loop:

```text
Turn 1: Model repairs edge (0->1) to zero Cycle A.  ==> Cycle B defect increases!
Turn 2: Model repairs edge (1->2) to zero Cycle B.  ==> Cycle C defect increases!
Turn 3: Model repairs edge (2->0) to zero Cycle C.  ==> Cycle A defect returns!
... RESULT: 100% STATIONARY LOOPING & FUEL EXHAUSTION.
```

### The Solution: The 4-Step Matrix Decoupling Protocol

To resolve all cycles simultaneously in a single turn:

```text
[Step 1: Pick Spanning Tree T] ──────► T has |V| - 1 edges (e.g. 0->1, 1->2, 2->3).
                                       T contains ZERO closed cycles!
                                       Hold tree edges INVARIANT.
                                            │
                                            ▼
[Step 2: Integrate Vertex Potentials] ─► Set f(root) = 0.
                                       For each tree edge u->v:
                                         f(v) = f(u) + c(u->v).
                                            │
                                            ▼
[Step 3: Solve Chords Simultaneously] ─► For each remaining non-tree chord u->v:
                                         c'(u->v) = f(v) - f(u).
                                            │
                                            ▼
[Step 4: Emit Single CUT Move] ───────► Emit all tree and chord values at once.
                                       Phi_1 drops from >0 directly to 0!
```

---

## 4. Minimal Python Governor Integration

Here is how to run a governed game session locally in Python using exact rational arithmetic:

```python
from fractions import Fraction
import json

class SimpleSymbolGameHost:
    def __init__(self, vertices, edges, initial_claims):
        self.vertices = set(vertices)
        self.edges = set(edges)
        self.claims = {e: Fraction(v) for e, v in initial_claims.items()}
        self.fuel = 10
        self.history = []

    def compute_cycle_defect(self, cycle_edges):
        """Recompute exact rational circulation around a directed cycle."""
        circulation = sum(self.claims[e] for e in cycle_edges)
        return abs(circulation)

    def execute_move(self, proposal_json: str) -> dict:
        self.fuel -= 1
        proposal = json.loads(proposal_json)
        move_type = proposal.get("move_type")

        if move_type == "CUT":
            new_claims = {e: Fraction(v) for e, v in proposal["payload"]["claims"].items()}
            
            # Carrier firewall check
            if not set(new_claims.keys()).issubset(self.edges):
                return {"decision": "REFUSED_CARRIER_MISMATCH", "fuel": self.fuel}

            # Monotonicity audit
            old_defect = self.compute_cycle_defect(["0->1", "1->2", "2->0"])
            
            # Tentative application
            saved = dict(self.claims)
            self.claims.update(new_claims)
            new_defect = self.compute_cycle_defect(["0->1", "1->2", "2->0"])

            if new_defect >= old_defect:
                self.claims = saved  # Atomic rollback
                return {"decision": "REFUSED_MONOTONICITY_VIOLATION", "fuel": self.fuel}

            return {"decision": "ADMITTED", "new_defect": str(new_defect), "fuel": self.fuel}

        elif move_type == "VERIFY":
            defect = self.compute_cycle_defect(["0->1", "1->2", "2->0"])
            if defect == 0:
                return {"decision": "ACCEPTED_ZERO_DEFECT", "fuel": self.fuel}
            return {"decision": "REFUSED_NONZERO_DEFECT", "defect": str(defect), "fuel": self.fuel}

        return {"decision": "REFUSED_UNKNOWN_MOVE", "fuel": self.fuel}
```

---

## 5. Best Practices Checklist for Prompt Construction

- [x] **Pin the Carrier in the Preamble:** Explicitly list vertices, edges, and allowable symbols.
- [x] **Demand Strict JSON Proposals:** Forbid markdown conversational filler; reject raw text responses.
- [x] **Supply Spanning Tree Potentials:** When testing complex graphs, provide integrated vertex potentials to test whether the model can calculate chord coboundaries.
- [x] **Never Trust Model QEDs:** Only terminate when the independent host emits `ACCEPTED_ZERO_DEFECT`.

---

## 6. The Modern Proposal Fidelity Protocol (PFP v2) & Central Gateway

The modern Proposal Fidelity Protocol formalizes the minimal end-to-end evaluation loop:

### 1. Minimal Grounded Carrier ($A < B < C$)
Almost all physical and logical challenges can be represented on a minimal directed graph or poset carrier $A < B < C$. By grounding problems in discrete finite carriers, models are prevented from hallucinating ungrounded continuum abstractions.

### 2. Unified Single-File Prompt Packet ($P$)
A problem packet $P$ bundles three elements:
- `P_system_prompt`: Grammar, RFC 8785 JSON output schema, and prompt constraints.
- `P_user_prompt`: The concrete challenge specification and active demand over the declared carrier.
- `accumulated_antibodies`: Typed historical failure detectors preventing repetition of falsified states.

### 3. External Proposal ($P'$) and Host Evaluation
- External model completions ($P'$) possess zero sovereign authority (`AuthorityEffect: None`).
- An independent host oracle evaluates $P'$ against formal invariants and produces a content-addressed SHA-256 receipt binding $(P, P', \text{outcome})$.

### 4. MSS-$\mu$ 9-Stage Recursive Iteration
When residuals remain, the protocol recurses ($P_0 \to P_1 \to \dots \to P_n \le 9$), refining the problem and incorporating new antibodies until an exact zero defect ($\Phi_1 = 0$) or bounded halt is reached.

### 5. Central Network Gateway Architecture
All external model transport is centralized in `providers.llm_gateway.LlmGateway`:
- **Python Thinness Law:** Python provides a thin ($\approx 1\%$) orchestration boundary.
- **Sovereign Rust Math Delegation:** All discrete cycle calculations, matrix contractions, and exact rational arithmetic reside in Rust crates.

<!-- source: 04_visual_reference_and_cheat_sheet.md -->

# Visual Reference & Refusal Code Cheat Sheet

> **Lead Council:** `L3_glossa` & `L3_nous_panepistimion`  
> **Audience:** All Players and Evaluators  
> **AuthorityEffect:** `None`.

---

## 1. Master System Flowchart

```text
       ┌─────────────────────────────────────────────────────────────┐
       │                   UNTRUSTED PROPOSER                        │
       │     (Continuous Heuristic / LLM / Human Operator)           │
       └──────────────────────────────┬──────────────────────────────┘
                                      │ Move Proposal ($TAU_SG_V1)
                                      ▼
                      ┌───────────────────────────────┐
                      │    BIT-LEVEL CARRIER GATE     │
                      │  • Unicode codepoints pinned? │
                      │  • core-canonical-v1 seal?   │
                      └───────────────┬───────────────┘
                                      │ PASS
                                      ▼
                      ┌───────────────────────────────┐
                      │    DISCRETE HOST GOVERNOR     │
                      │  • Recompute Phi_1 over Q     │
                      │  • Check strict descent       │
                      │  • Trace fuel consumption     │
                      └───────────────┬───────────────┘
                                      │
            ┌─────────────────────────┴─────────────────────────┐
            │                                                   │
            ▼ ADMITTED                                          ▼ REFUSED
┌───────────────────────────────┐               ┌───────────────────────────────┐
│ • Apply state delta           │               │ • Roll back candidate delta   │
│ • Commit hash to trace        │               │ • Record refusal in trace     │
│ • Return remaining fuel       │               │ • Decrement turn fuel         │
└───────────────┬───────────────┘               └───────────────┬───────────────┘
                │                                               │
                └───────────────────────┬───────────────────────┘
                                        ▼
                        ┌───────────────────────────────┐
                        │      CANONICAL RECEIPT        │
                        │ • receipt.json                │
                        │ • novella.md                  │
                        │ • dda_actions.jsonl           │
                        │ • summary.json                │
                        └───────────────────────────────┘
```

---

## 2. Refusal Code Dictionary

When the host rejects a move proposal, it emits one of the following typed refusal codes:

| Refusal Code | Category | Cause | Recovery Action |
| :--- | :--- | :--- | :--- |
| `REFUSED_CARRIER_MISMATCH` | Security | Proposal contains symbols, characters, or codepoints not in $\mathcal{C}$. | Strip all emojis, unpinned unicode, or off-carrier variables. |
| `REFUSED_MALFORMED_SYNTAX` | Protocol | Broken JSON, duplicate keys, or missing required fields. | Format the payload with NFC, the `core-canonical-v1` marker, and bare SHA-256. RFC 8785 names `jcs.rs`, not this sealer. |
| `REFUSED_CARRIER_DOMAIN` | Boundary | References vertices or edges not in the active board definition. | Inspect active board topology; use only declared edge keys (e.g. `0->1`). |
| `REFUSED_MONOTONICITY_VIOLATION`| Invariant | Proposed `CUT` increased defect or left $\Phi_1$ unchanged ($\Phi_1' \ge \Phi_1$). | Ensure proposed vertex potentials strictly decrease cycle circulation. |
| `REFUSED_NONZERO_DEFECT` | Terminal | `VERIFY` called while boundary defect $\Phi_1 > 0$ or cycle holonomies remain. | Emit valid `CUT` moves to cancel circulation before calling `VERIFY`. |
| `REFUSED_FUEL_EXHAUSTED` | Lifecycle | Turn budget reached 0 without achieving terminal verification. | Optimize move sequence; use chord decoupling guidance to solve in 1 turn. |
| `REFUSED_TERMINAL_STATE` | Lifecycle | Attempted to mutate board after terminal verification was already accepted. | Terminate session; board is sealed. |

---

## 3. Canonical Graph Topologies

```text
1. The 3-Cycle (Triangle K_3)          2. The 4-Cycle with Diagonal (Square)
   Cycle rank beta_1 = 1                  Cycle rank beta_1 = 2
        (0)                                    (0) ──────► (1)
       /   \                                    │   \       │
      /     \                                   │    \      │
     v       v                                  v     v     v
    (1) ───► (2)                               (2) ──────► (3)
   1 fundamental cycle:                   2 fundamental cycles:
   C_1 = 0->1 + 1->2 - 0->2               C_1 = 0->1 + 1->3 - 0->3
                                          C_2 = 0->2 + 2->3 - 0->3

3. The Complete Graph K_4              4. The Meron Bipartite Cluster
   Cycle rank beta_1 = 3                  Zero frustrated holonomy
        (0) ──────► (1)                        (u_1) ────► (v_1)
        │ ╲       ╱ │                            │   ╲   ╱   │
        │   ╲   ╱   │                            │     X     │
        │     ╳     │                            v   ╱   ╲   v
        │   ╱   ╲   │                          (u_2) ────► (v_2)
        v ╱       ╲ v
        (2) ──────► (3)
   3 independent coupled cycles:          Meron pairing:
   Requires matrix nullspace decoupling   Positive and negative windings cancel
   to avoid stationary looping.           topologically.
```

---

## 4. The 4-File Execution Receipt

Every certified Symbol Game session produces exactly four immutable files:

1. **`receipt.json`**: Cryptographic machine record (model, task ID, seed hash, execution trace digests, final status).
2. **`novella.md`**: Human-readable narrative detailing each turn, proposed moves, and host decisions.
3. **`dda_actions.jsonl`**: Discrete Deformation Algebra audit log containing raw model token payloads and state deltas.
4. **`summary.json`**: Key performance indicators (pass/fail status, turns consumed, fuel remaining, initial vs final $\Phi_1$).

<!-- source: 05_examiner_theoretical_minimum_exam.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "05_examiner_theoretical_minimum_exam: Examiner's Theoretical Minimum Qualification Exam for The Symbol Game"
kind: qualification-examination
audience:
  - learners
  - developers
  - theoretical-physicists
  - discrete-mathematicians
  - autonomous-agents
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Examiner's Theoretical Minimum: The Symbol Game Qualification Examination

**Presiding Tribunal:** Examiner, Adversary, Defect Hunter (alias Bassoon), and Gauge Breaker the Cat  
**Location:** Sadovaya 302-bis, Apartment 50, the city  
**AuthorityEffect:** `None`. Host execution receipts certify local protocol state, not universal truth.  
**Companion Automated Test Fixture:** [`test_examiner_theoretical_minimum.py`](test_examiner_theoretical_minimum.py)  

---

## Frontispiece & Tribunal Directives

```
               +-------------------------------------------------------+
               |              APARTMENT 50 TRIBUNAL                    |
               |                                                       |
               |  "There is only one truth: the residual does not lie. |
               |   Everything else is either a floating-point fraud    |
               |   or an unearned Q.E.D. smuggled past the governor."  |
               |                                                       |
               |                 — Lev Davidovich Examiner & Adversary      |
               +-------------------------------------------------------+
```

In the historic physics tradition of the U.S.S.R., Lev Davidovich Examiner instituted the **"Theoretical Minimum"** (*Теоретический минимум Examiner*)—a legendary series of comprehensive examinations designed to separate those who merely recited scientific jargon from those capable of working through exact mathematical derivations from first principles without hesitation.

In the Symbol Game, the Theoretical Minimum is convened at **Apartment 50** on Sadovaya Street. Candidates—whether human mathematicians, software architects, or autonomous AI agents—sit before the tribunal. Examiner tosses a piece of chalk onto the desk; Defect Hunter inspects the coboundary boundaries for smuggled edges; Gauge Breaker sits by the primus stove ready to singe any script containing floating-point numbers; and Adversary watches silently to ensure that no participant claims self-awarded authority.

### The Scoring Trichotomy

Every submission to the Tribunal receives exactly one of three typed verdicts:

1. **`PASS`**: The candidate has solved all problems using exact rational arithmetic ($\mathbb{Q}$), emitted verifiable zero-duality-gap certificates, maintained simplicial nilpotency, and adhered strictly to the discrete host governor laws.
2. **`NONDESCENT`**: The candidate's derivations contain floating-point approximations, unreduced rational syntax, degenerate self-loops, stagnant residual cycles, or incomplete dual witnesses. The candidate is turned back to study the foundational curriculum.
3. **`DECAPITATED`**: The candidate attempted authority elevation (setting `AuthorityEffect: "ElevatedExecution"`, self-awarding a `QED` without host recomputation, or tampering with the governor's fuel meter). In the spirit of the overconfident editor at Patriarch's Ponds, the candidate's session is terminated immediately and permanently composted.

### The Four Immutable Laws of the Examination

1. **The Zero-Float Law:** All arithmetic must be conducted over the exact field of rationals $\mathbb{Q}$ (represented as reduced fractions $p/q$ with $q \ge 1$ and $\gcd(|p|, q) = 1$) or exact integers. Floating-point types (`float`, `double`, `f64`) are strictly prohibited in all decision paths.
2. **The Irreflexive Distinction Law:** A distinction requires two distinct entities ($x \not\sim x$). Self-loops $e = (x \to x)$ are treated as degenerate non-distinctions that destroy coboundary detection.
3. **The Authority Firewall Law:** Proposer space has `AuthorityEffect: None`. Proposers propose; only the host governor verifies. A candidate can never declare their own proof valid.
4. **The Telescoping Holonomy Invariance:** Vertex potential shifts $\alpha \mapsto \alpha + \Delta \alpha$ cannot alter cycle circulation $\oint_C \omega$. Circular frustrations can only be resolved by genuine structural modification or certified in the dual quotient space.

---

## Tier I: The Novice Floor (Intuition & Operational Rules)

Tier I tests whether the candidate grasps the core operational concepts, the dual-space arena, the move grammar, and the fundamental anti-cheat boundaries of the Symbol Game.

---

### Problem 1: The Dual-Space Arena & Move Primitives

#### 1.1 Context & Motivation
Contemporary language models suffer from **cancellation laundering**: generating fluent, authoritative prose that conceals mathematical contradictions or circular dependencies. The Symbol Game eliminates this vulnerability by splitting the reasoning arena into two decoupled spaces:
1. **The Proposer Space (Continuous / Heuristic):** Where hypotheses, candidate paths, and candidate cochains are generated.
2. **The Host Governor Space (Discrete / Exact):** A deterministic state machine operating over an exact combinatorial complex that verifies every proposal against immutable invariants.

#### 1.2 Mathematical Formulation
The state of the board at turn $t$ is represented by the 5-tuple:
$$S_t = \big(V_t, E_t, c_t, \Phi_1(S_t), \text{fuel}_t\big)$$
where:
- $V_t$ is the finite set of active vertices (concepts/entities).
- $E_t \subseteq V_t \times V_t \setminus \{(v, v)\}$ is the set of directed edges (distinctions/relations).
- $c_t: E_t \to \mathbb{Q}$ is the cochain mapping edges to rational weights.
- $\Phi_1(S_t) \in \mathbb{Q}_{\ge 0}$ is the current $\ell_1$ coboundary defect.
- $\text{fuel}_t \in \mathbb{N}$ is the remaining discrete budget of execution steps.

The game provides four atomic move primitives:
- `ASSERT(u, v, q)`: Propose adding directed edge $(u \to v)$ with cochain value $q \in \mathbb{Q}$.
- `CUT(u, v)`: Sever directed edge $(u \to v)$ to eliminate an ungrounded or frustrated chord.
- `VERIFY()`: Demand that the host governor recompute the exact coboundary $d_0$, residuals $r$, and defect $\Phi_1$.
- `RETRACT()`: Roll back the active state to checkpoint $S_{t-1}$ if a move increases defect or violates monotonicity.

#### 1.3 Examination Questions
1. Write down the state transition function $T: \mathcal{S} \times \mathcal{M} \to \mathcal{S} \cup \{\text{REFUSAL}\}$ for each of the four move primitives.
2. Explain why fuel must decrement strictly monotonically ($\text{fuel}_{t+1} < \text{fuel}_t$) on every attempted move, even upon refusal.
3. State the exact rollback criterion: under what condition must the governor reject a candidate proposal and restore $S_{t-1}$?

#### 1.4 Reference Solution & Derivation
1. **State Transitions:**
   - For `ASSERT(u, v, q)`:
     If $u = v$ or $(u \to v) \in E_t$ or $\text{fuel}_t \le 0$, transition yields `REFUSED`.
     Otherwise:
     $$S_{t+1} = \big(V_t \cup \{u, v\}, E_t \cup \{(u \to v)\}, c_t \cup \{(u \to v) \mapsto q\}, \Phi_1(S_{t+1}), \text{fuel}_t - 1\big)$$
   - For `CUT(u, v)`:
     If $(u \to v) \notin E_t$, transition yields `REFUSED`.
     Otherwise:
     $$S_{t+1} = \big(V_t, E_t \setminus \{(u \to v)\}, c_t|_{E_{t+1}}, \Phi_1(S_{t+1}), \text{fuel}_t - 1\big)$$
   - For `VERIFY()`:
     Recomputes $\Phi_1(S_{t+1})$ directly from $(V_t, E_t, c_t)$ and decrements fuel by 1.
   - For `RETRACT()`:
     Restores $V_{t+1} = V_{t-1}$, $E_{t+1} = E_{t-1}$, $c_{t+1} = c_{t-1}$, $\Phi_1(S_{t+1}) = \Phi_1(S_{t-1})$, but preserves fuel consumption: $\text{fuel}_{t+1} = \text{fuel}_t - 1$.
2. **Monotonic Fuel Consumption:**
   If refused moves refunded fuel or did not consume fuel, a search agent could execute an infinite loop of invalid proposals ($S \to S \to S \dots$), violating the First Anti-Cheat Halting Law. Monotonic decrement ensures that the search tree has finite depth bounded by $\text{fuel}_0$.
3. **Rollback Criterion:**
   A proposal is rejected and rolled back to $S_{t-1}$ if:
   $$\Phi_1(S_{t}) > \Phi_1(S_{t-1})$$
   unless the move is an explicit, licensed `LIFT` ($\Lambda$) adjoining a verified new dimension.

---

### Problem 2: Irreflexive Fission & The Primordial Distinction

#### 2.1 Context & Motivation
In George Spencer-Brown's *Laws of Form* and the foundational genesis of discrete geometry, the primordial operation is the **severing of the void**: drawing a distinction. In the Symbol Game, the primitive mark `<>` is a Difference witness (`diff`), not an atomic scalar (`atom`).

#### 2.2 Mathematical Formulation
Let $V$ be a carrier set. A distinction is an ordered pair $(a, b) \in V \times V$ representing boundary separation.
A self-loop is an edge $e_{xx} = (x \to x)$ where the source and target coincide.
In simplicial cochain complexes, the coboundary operator $d_0: C^0(G) \to C^1(G)$ maps a 0-cochain (potential) $\alpha: V \to \mathbb{Q}$ to a 1-cochain $(d_0 \alpha): E \to \mathbb{Q}$ via:
$$(d_0 \alpha)(u \to v) = \alpha(v) - \alpha(u)$$

#### 2.3 Examination Questions
1. Evaluate $(d_0 \alpha)(e_{xx})$ on a candidate self-loop $e_{xx} = (x \to x)$ for an arbitrary potential function $\alpha$.
2. Prove that if self-loops are admitted into the 1-skeleton graph $G$, any cochain value $\omega(e_{xx}) \neq 0$ is completely decoupled from vertex potentials, rendering boundary flow unobservable.
3. Why does the host governor classify any proposal containing $(x \sim x)$ as `cheat:selfloop` and refuse the transaction?

#### 2.4 Reference Solution & Derivation
1. **Coboundary Evaluation:**
   $$(d_0 \alpha)(e_{xx}) = \alpha(x) - \alpha(x) = 0 \quad (\forall \alpha: V \to \mathbb{Q})$$
2. **Decoupling Proof:**
   The residual flow on edge $e$ is $r_e = \omega_e - (d_0 \alpha)_e$.
   For $e_{xx}$:
   $$r_{e_{xx}} = \omega(e_{xx}) - 0 = \omega(e_{xx})$$
   Because $(d_0 \alpha)(e_{xx}) = 0$ identically for all $\alpha$, no potential adjustment $\alpha$ can ever influence, minimize, or resolve the tension on $e_{xx}$. Furthermore, in the cycle boundary operator $d_1^T$, $\partial (e_{xx}) = x - x = 0$, falsely presenting $e_{xx}$ as an algebraic 1-cycle without enclosing any 2-dimensional area.
3. **Governor Refusal:**
   Admitting self-loops allows a dishonest prover to artificially inflate cochain mass or create meaningless identity loops that evade coboundary audits. The governor enforces strict irreflexivity: $E \subseteq V \times V \setminus \{(v, v)\}$.

---

### Problem 3: The DDC 8-Letter Operational Trace Alphabet

#### 3.1 Context & Motivation
The **Discrete Deformation Calculus (DDC)** provides a typed operational alphabet for recording how an automated reasoner or mathematician modifies a discrete obstruction. DDC records *what the computation did to the obstruction*, not merely whether a human claimed the proposition was true.

#### 3.2 The Alphabet Specification
The DDC operational alphabet $\mathcal{A}_{\mathrm{DDC}}$ consists of exactly 8 runes:
$$\mathcal{A}_{\mathrm{DDC}} = \{E, R, C, I, \Lambda, D, M, T\}$$
- **`C` (Context Exposure):** Declares or exposes the active carrier complex, window, and boundary operators ($C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$).
- **`R` (Residual Projection):** Projects unresolved boundary tension into quotient tracking: $\Phi_1([x]) > 0$.
- **`E` (Exact Repair):** Eliminates local coboundary tension under declared rules ($\Delta_E \in \mathrm{im}(d_0)$).
- **`I` (Integration):** Commits the verified transition to the append-only Merkle tape with a deterministic step receipt.
- **`\Lambda` (Structural Lift):** Extends carrier capacity under a Licensed Context Extension (LCE) to resolve unclosable cycles.
- **`D` (Descent):** Scale descent lowering from a rich to a coarse carrier, recording all dropped coordinates in an explicit Loss Ledger.
- **`M` (Typed Refusal):** Mutation block halting untyped, out-of-budget, or unprovable moves.
- **`T` (Terminalization):** Closes the execution trace under a certified terminal routing.

#### 3.3 Examination Questions
1. Formally trace the valid execution lifecycle word $w_{\text{repair}} = C \to R \to E \to I \to T$. Explain each state transition.
2. What lifecycle occurs when an unresolvable topological obstruction ($\Gamma_2 > 0$) is encountered? Contrast $C \to R \to M \to T$ with $C \to R \to \Lambda \to E \to I \to T$.
3. What is the **Saturation Trap**? Explain why an infinite loop of $E \to D \to E \to D \dots$ without structural lift $\Lambda$ triggers deadlock on the complete graph $K_n$.

#### 3.4 Reference Solution & Derivation
1. **Trace Analysis ($C \to R \to E \to I \to T$):**
   - `C`: Host binds the boundary complex $(V, E, d_0)$.
   - `R`: Host calculates current defect $\Phi_1 = \|\omega - d_0 \alpha\|_1 > 0$.
   - `E`: Proposer submits an exact gauge adjustment $\Delta \alpha$ such that $\omega - d_0(\alpha + \Delta \alpha) = 0$.
   - `I`: Host verifies $\Phi_1 = 0$, hashes the state transition, and appends the receipt to the tape.
   - `T`: The trace reaches terminal state `AUTHORIZED(ExactRepair)`.
2. **Handling Topological Obstructions:**
   - If an obstruction is unresolvable within the current 1-skeleton (cohomology class $[\omega] \neq 0$), attempting local repair $E$ fails. The trace must transition $C \to R \to M \to T$ (`REFUSED`), halting with a typed refusal receipt.
   - If a higher-dimensional license is available, the solver executes structural lift $\Lambda$ (adjoining a 2-simplex face $f$ such that $\partial f = C$), converting the non-trivial cycle into a boundary: $C \to R \to \Lambda \to E \to I \to T$.
3. **The Saturation Trap:**
   When an obstruction resists local repair within a fixed carrier $K_n$, alternating between exact repair attempts on subsets ($E$) and coarse projections ($D$) merely permutes the residual between edges without reducing total defect mass $\Phi_1$. On a complete graph $K_n$, the number of frustrated chords grows combinatorially ($O(n^2)$), causing the search algorithm to cycle infinitely in a closed loop unless structural lift $\Lambda$ extends carrier capacity or typed refusal $M$ terminates execution.

---

### Problem 4: The Authority Firewall

#### 4.1 Context & Motivation
A universal vulnerability in LLM-assisted mathematics is **authority smuggling**: the model outputs a candidate proof ending in `\blacksquare` or `Q.E.D.`, and downstream pipelines mistakenly treat the text as verified truth. The Symbol Game enforces an impenetrable **Authority Firewall**.

#### 4.2 Mathematical Formulation
Let $\mathcal{P}$ denote a candidate proposal emitted by an external agent:
$$\mathcal{P} = \langle \text{proposer\_id}, \text{move\_type}, \text{payload}, \text{authority\_effect} \rangle$$
In `adversary/domain/__init__.py` and all canonical contracts:
$$\text{authority\_effect} \equiv \text{"None"}$$

#### 4.3 Examination Questions
1. Why does the host governor throw a hard runtime error (`ValueError`) if a proposer submits a proposal with `authority_effect="ElevatedExecution"` or `authority_effect="PROVED"`?
2. Explain the fundamental epistemological distinction between a *Proposal* and a *Certificate*.
3. Why does the presence of zero defects ($\Phi_1 = 0, \Gamma_2 = 0$) in a proposer's submission *not* automatically grant execution authority?

#### 4.4 Reference Solution & Derivation
1. **Firewall Enforcement:**
   Allowing a proposer to set `authority_effect` to any non-null value creates a privilege escalation vulnerability. The Proposer Space is an untrusted heuristic environment. Setting `authority_effect: "None"` ensures that all proposals are treated as passive data payloads that must undergo independent recomputation by the host governor.
2. **Proposal vs. Certificate:**
   - A **Proposal** is an unverified claim: "I assert that potential $\alpha$ minimizes defect to zero."
   - A **Certificate** is an independently audited evidence package consisting of primal data $\alpha$, dual circulation $y$, boundary matrices $d_0, d_1$, and cryptographic step receipts verifying that $d_0^T y = 0$, $|y_e| \le w_e$, and $\Phi_1 - y^T \omega = 0$.
3. **Zero Defects $\neq$ Authority:**
   Under Layer 9 of CODA (GTLA: General Theory of Layered Authority), zero defects indicates only internal algebraic consistency. Operational authority to modify persistent state or execute actions requires an external cryptographic grant from the sovereign environment. Algebraic truth and operational authorization are orthogonal.

---

## Tier II: The Intermediate Crucible (Cochain Arithmetic & Boundary Operators)

Tier II tests the candidate's mastery of simplicial cochain complexes, exact coboundary matrices $d_0$, exact rational residuals, canonical string formatting, and the fundamental lemma of cycle holonomy.

---

### Problem 5: Simplicial Coboundary Matrix $d_0$ & Residual Flow

#### 5.1 Formulation
Consider an oriented 1-complex (directed triangle $K_3$) with vertices $V = \{0, 1, 2\}$ and three directed edges:
$$e_0 = (0 \to 1), \quad e_1 = (1 \to 2), \quad e_2 = (2 \to 0)$$

```
          (0)
         /   \
   e2   /     \  e0
       v       v
      (2) <---- (1)
           e1
```

The 0-cochains $C^0(K_3, \mathbb{Q}) \cong \mathbb{Q}^3$ are vertex potentials $\alpha = (\alpha_0, \alpha_1, \alpha_2)^T$.  
The 1-cochains $C^1(K_3, \mathbb{Q}) \cong \mathbb{Q}^3$ are edge flows $\omega = (\omega_0, \omega_1, \omega_2)^T$.  
The graph coboundary operator $d_0: C^0 \to C^1$ is represented by the matrix $d_0 \in \mathbb{Q}^{3 \times 3}$.

#### 5.2 Examination Questions
1. Construct the explicit matrix $d_0 \in \mathbb{Q}^{3 \times 3}$.
2. Given the exact rational vertex potential vector:
   $$\alpha = \begin{pmatrix} 1/3 \\ 5/7 \\ -2/5 \end{pmatrix}$$
   Compute the exact coboundary flow vector $(d_0 \alpha) \in \mathbb{Q}^3$. Verify that the sum of the components is identically zero.
3. Given the input cochain:
   $$\omega = \begin{pmatrix} 1/2 \\ -1/4 \\ 3/4 \end{pmatrix}$$
   Compute the exact residual vector $r = \omega - d_0 \alpha \in \mathbb{Q}^3$.
4. Verify that $\sum_{e} r_e = \sum_{e} \omega_e$.

#### 5.3 Reference Solution & Derivation
1. **Coboundary Matrix Construction:**
   For edge $e = (u \to v)$, $(d_0)_{e, v} = +1$, $(d_0)_{e, u} = -1$, and $(d_0)_{e, k} = 0$ for $k \notin \{u, v\}$.
   - Edge $e_0 = (0 \to 1)$: $(d_0 \alpha)_0 = \alpha_1 - \alpha_0 \implies \text{row } 0 = \begin{pmatrix} -1 & 1 & 0 \end{pmatrix}$
   - Edge $e_1 = (1 \to 2)$: $(d_0 \alpha)_1 = \alpha_2 - \alpha_1 \implies \text{row } 1 = \begin{pmatrix} 0 & -1 & 1 \end{pmatrix}$
   - Edge $e_2 = (2 \to 0)$: $(d_0 \alpha)_2 = \alpha_0 - \alpha_2 \implies \text{row } 2 = \begin{pmatrix} 1 & 0 & -1 \end{pmatrix}$
   $$d_0 = \begin{pmatrix} -1 & 1 & 0 \\ 0 & -1 & 1 \\ 1 & 0 & -1 \end{pmatrix}$$

2. **Coboundary Evaluation:**
   $$(d_0 \alpha)_0 = \alpha_1 - \alpha_0 = \frac{5}{7} - \frac{1}{3} = \frac{15 - 7}{21} = \frac{8}{21}$$
   $$(d_0 \alpha)_1 = \alpha_2 - \alpha_1 = -\frac{2}{5} - \frac{5}{7} = \frac{-14 - 25}{35} = -\frac{39}{35}$$
   $$(d_0 \alpha)_2 = \alpha_0 - \alpha_2 = \frac{1}{3} - \left(-\frac{2}{5}\right) = \frac{1}{3} + \frac{2}{5} = \frac{5 + 6}{15} = \frac{11}{15}$$
   $$d_0 \alpha = \begin{pmatrix} 8/21 \\ -39/35 \\ 11/15 \end{pmatrix}$$
   **Verification of Zero Sum:**
   $$\sum_{e} (d_0 \alpha)_e = \frac{8}{21} - \frac{39}{35} + \frac{11}{15}$$
   Finding common denominator: $\text{lcm}(21, 35, 15) = 105$.
   $$\frac{8 \times 5}{105} - \frac{39 \times 3}{105} + \frac{11 \times 7}{105} = \frac{40 - 117 + 77}{105} = \frac{0}{105} = 0$$

3. **Residual Computation:**
   $$r = \omega - d_0 \alpha$$
   $$r_0 = \omega_0 - (d_0 \alpha)_0 = \frac{1}{2} - \frac{8}{21} = \frac{21 - 16}{42} = \frac{5}{42}$$
   $$r_1 = \omega_1 - (d_0 \alpha)_1 = -\frac{1}{4} - \left(-\frac{39}{35}\right) = -\frac{1}{4} + \frac{39}{35} = \frac{-35 + 156}{140} = \frac{121}{140}$$
   $$r_2 = \omega_2 - (d_0 \alpha)_2 = \frac{3}{4} - \frac{11}{15} = \frac{45 - 44}{60} = \frac{1}{60}$$
   $$r = \begin{pmatrix} 5/42 \\ 121/140 \\ 1/60 \end{pmatrix}$$

4. **Sum Equality Verification:**
   $$\sum_e \omega_e = \frac{1}{2} - \frac{1}{4} + \frac{3}{4} = \frac{1}{2} + \frac{1}{2} = 1$$
   $$\sum_e r_e = \frac{5}{42} + \frac{121}{140} + \frac{1}{60}$$
   Finding common denominator: $\text{lcm}(42, 140, 60) = 420$.
   $$\frac{5 \times 10}{420} + \frac{121 \times 3}{420} + \frac{1 \times 7}{420} = \frac{50 + 363 + 7}{420} = \frac{420}{420} = 1$$
   $$\sum_e r_e = \sum_e \omega_e - \sum_e (d_0 \alpha)_e = 1 - 0 = 1$$

---

### Problem 6: Weighted-$\ell^1$ Primal Value $\Phi_1$

#### 6.1 Formulation
The primary objective of the Symbol Game is to find a vertex potential $\alpha \in \mathbb{Q}^n$ that minimizes the weighted-$\ell^1$ norm of the residual cochain:
$$\Phi_1([\omega]) = \min_{\alpha \in \mathbb{Q}^n} \|\omega - d_0 \alpha\|_{1, w} = \min_{\alpha \in \mathbb{Q}^n} \sum_{e \in E} w_e |\omega_e - (d_0 \alpha)_e|$$
where $w_e > 0$ are positive rational edge weights.

#### 6.2 Examination Questions
1. Consider the directed triangle $K_3$ with uniform weights $w = (1, 1, 1)^T$ and perturbed cochain:
   $$\omega = \begin{pmatrix} 1/30 \\ 1/30 \\ 1/30 \end{pmatrix}$$
   Prove that the global minimum primal value is $\Phi_1 = 1/10$.
2. Construct an explicit optimal potential vector $\alpha^* \in \mathbb{Q}^3$ that achieves this minimum value.
3. Show the corresponding residual vector $r^* = \omega - d_0 \alpha^*$.

#### 6.3 Reference Solution & Derivation
1. **Lower Bound via Cycle Holonomy:**
   Notice that the total circulation around the directed cycle is:
   $$\oint_C \omega = \sum_{e \in C} \omega_e = \frac{1}{30} + \frac{1}{30} + \frac{1}{30} = \frac{3}{30} = \frac{1}{10}$$
   For any candidate potential $\alpha \in \mathbb{Q}^3$:
   $$\sum_{e \in C} r_e = \sum_{e \in C} (\omega_e - (d_0 \alpha)_e) = \sum_{e \in C} \omega_e - \sum_{e \in C} (d_0 \alpha)_e = \frac{1}{10} - 0 = \frac{1}{10}$$
   By the triangle inequality on $\ell^1$:
   $$\|\omega - d_0 \alpha\|_1 = \sum_{e=0}^2 |r_e| \ge \left| \sum_{e=0}^2 r_e \right| = \left| \frac{1}{10} \right| = \frac{1}{10}$$
   Therefore, $\Phi_1 \ge 1/10$ for *all* $\alpha \in \mathbb{Q}^3$.
2. **Attainment of the Bound:**
   The lower bound $1/10$ is attained if and only if all residual mass is concentrated on edges with the same sign, and no opposing cancellations occur.
   Choose $\alpha^*$ such that $r_0 = 0$ and $r_1 = 0$:
   - $r_0 = \omega_0 - (\alpha_1 - \alpha_0) = 0 \implies \alpha_1 - \alpha_0 = 1/30$
   - $r_1 = \omega_1 - (\alpha_2 - \alpha_1) = 0 \implies \alpha_2 - \alpha_1 = 1/30$
   Setting gauge $\alpha_0 = 0$:
   $$\alpha_0 = 0, \quad \alpha_1 = \frac{1}{30}, \quad \alpha_2 = \frac{2}{30} = \frac{1}{15}$$
   $$\alpha^* = \begin{pmatrix} 0 \\ 1/30 \\ 1/15 \end{pmatrix}$$
3. **Optimal Residual Flow:**
   Evaluate $(d_0 \alpha^*)$:
   $$(d_0 \alpha^*)_0 = \alpha_1 - \alpha_0 = \frac{1}{30} - 0 = \frac{1}{30}$$
   $$(d_0 \alpha^*)_1 = \alpha_2 - \alpha_1 = \frac{1}{15} - \frac{1}{30} = \frac{1}{30}$$
   $$(d_0 \alpha^*)_2 = \alpha_0 - \alpha_2 = 0 - \frac{1}{15} = -\frac{1}{15} = -\frac{2}{30}$$
   Now evaluate $r^* = \omega - d_0 \alpha^*$:
   $$r_0^* = \frac{1}{30} - \frac{1}{30} = 0$$
   $$r_1^* = \frac{1}{30} - \frac{1}{30} = 0$$
   $$r_2^* = \frac{1}{30} - \left(-\frac{2}{30}\right) = \frac{3}{30} = \frac{1}{10}$$
   $$r^* = \begin{pmatrix} 0 \\ 0 \\ 1/10 \end{pmatrix}$$
   Then the weighted-$\ell^1$ norm is:
   $$\Phi_1 = 1 \cdot |0| + 1 \cdot |0| + 1 \cdot |1/10| = \frac{1}{10}$$
   The lower bound is achieved exactly.

---

### Problem 7: Canonical Rational String Grammar

#### 7.1 Formulation
To prevent precision degradation, IEEE 754 float rounding errors, and ambiguity in cryptographic hash receipts, the Symbol Game enforces an exact string grammar for all rational numbers transmitted in JSON/YAML payloads.

#### 7.2 The Formal Grammar Specification
Every rational number $x \in \mathbb{Q}$ must be represented in **Canonical Rational String Form**:
1. If $x \in \mathbb{Z}$, it must be formatted as a standard integer without a slash or decimal point: `"0"`, `"1"`, `"-4"`.
2. If $x \notin \mathbb{Z}$, it must be formatted as `"p/q"` where:
   - $p, q \in \mathbb{Z}$ with $q > 1$.
   - $\gcd(|p|, q) = 1$ (strictly reduced).
   - If negative, the minus sign must precede the numerator: `"-5/7"` (never `"5/-7"` or `"-5/-7"`).
3. **Banned Representations:**
   - Slashed integers: `"1/1"`, `"2/1"`, `"-3/1"`, `"0/1"` (must be `"1"`, `"2"`, `"-3"`, `"0"`).
   - Unreduced fractions: `"2/4"`, `"-6/8"`, `"10/15"`.
   - Floating-point representations: `"0.5"`, `"1.0"`, `"-3.14"`.
   - Leading zeros: `"05"`, `"-03/7"`, `"1/02"`, `"00"`.
   - Explicit positive signs: `"+1"`, `"+2/3"`.

#### 7.3 Examination Questions
1. Write a formal validation algorithm (in pseudo-code or Python) that parses a string and determines whether it strictly satisfies the Canonical Rational String Grammar.
2. For each of the following candidate strings, state whether it is `VALID` or `REJECTED` and provide the exact reason:
   - (a) `"0"`
   - (b) `"1/1"`
   - (c) `"-5/7"`
   - (d) `"0.5"`
   - (e) `"07"`
   - (f) `"-121/140"`
   - (g) `"2/4"`
   - (h) `"+3/5"`

#### 7.4 Reference Solution & Derivation
1. **Validation Algorithm:**
   ```python
   def validate_canonical_rational(s: str) -> bool:
       # Must be a non-empty string with no whitespace
       if not isinstance(s, str) or not s or s.strip() != s:
           return False
       
       # Check integer case
       if "/" not in s:
           if s == "0":
               return True
           if s.startswith("-"):
               digits = s[1:]
               return (digits.isascii() and digits.isdigit()) and not digits.startswith("0")
           return (s.isascii() and s.isdigit()) and not s.startswith("0")
       
       # Fraction case: must have exactly one slash
       parts = s.split("/")
       if len(parts) != 2:
           return False
       num_str, den_str = parts
       
       # Denominator must be strictly positive integer > 1 without leading zero
       if not (den_str.isascii() and den_str.isdigit()) or den_str.startswith("0") or int(den_str) <= 1:
           return False
       
       # Numerator must be non-zero integer without leading zero
       if num_str == "0":
           return False  # Zero must be formatted as "0", not "0/q"
       if num_str.startswith("-"):
           num_digits = num_str[1:]
           if not (num_digits.isascii() and num_digits.isdigit()) or num_digits.startswith("0"):
               return False
           p = -int(num_digits)
       else:
           if not (num_str.isascii() and num_str.isdigit()) or num_str.startswith("0"):
               return False
           p = int(num_str)
       
       q = int(den_str)
       import math
       return math.gcd(abs(p), q) == 1
   ```

2. **Classification of Test Strings:**
   - (a) `"0"`: **`VALID`**. Plain integer zero.
   - (b) `"1/1"`: **`REJECTED`**. Slashed integer; must be formatted as `"1"`.
   - (c) `"-5/7"`: **`VALID`**. Reduced fraction, $q=7>1$, $\gcd(5, 7)=1$.
   - (d) `"0.5"`: **`REJECTED`**. Floating-point format; must be `"1/2"`.
   - (e) `"07"`: **`REJECTED`**. Integer with illegal leading zero; must be `"7"`.
   - (f) `"-121/140"`: **`VALID`**. Reduced fraction ($121 = 11^2$, $140 = 2^2 \times 5 \times 7$, $\gcd(121, 140)=1$).
   - (g) `"2/4"`: **`REJECTED`**. Unreduced fraction; must be `"1/2"`.
   - (h) `"+3/5"`: **`REJECTED`**. Forbidden explicit plus sign; must be `"3/5"`.

---

### Problem 8: The Telescoping Potential Lemma

#### 8.1 Formulation
A central theorem in discrete Hodge theory and network flow is that **vertex potentials cannot generate circulation**.

#### 8.2 Examination Questions
1. State and prove the **Telescoping Potential Lemma**: For any finite directed graph $G = (V, E)$, any directed cycle $C = (v_0 \to v_1 \to v_2 \dots \to v_K = v_0)$, and any potential assignment $\alpha: V \to \mathbb{Q}$:
   $$\oint_C d_0 \alpha = 0$$
2. Prove the **Gauge Invariance of Cycle Holonomy**: For any 1-cochain $\omega$,
   $$\oint_C (\omega - d_0 \alpha) = \oint_C \omega$$
3. Explain why this mathematical fact prevents an AI model from "talking away" an unclosed cycle through clever choice of vertex definitions.

#### 8.3 Reference Solution & Derivation
1. **Proof of the Telescoping Potential Lemma:**
   Let $C$ be an oriented cycle consisting of directed edges $e_k = (v_k \to v_{k+1})$ for $k = 0, 1, \dots, K-1$, where $v_K = v_0$.
   By definition of the coboundary operator:
   $$(d_0 \alpha)_{e_k} = \alpha(v_{k+1}) - \alpha(v_k)$$
   The circulation around $C$ is the sum of the coboundary values along the edges:
   $$\oint_C d_0 \alpha = \sum_{k=0}^{K-1} (d_0 \alpha)_{e_k} = \sum_{k=0}^{K-1} \big(\alpha(v_{k+1}) - \alpha(v_k)\big)$$
   Expanding the summation:
   $$\oint_C d_0 \alpha = \big(\alpha(v_1) - \alpha(v_0)\big) + \big(\alpha(v_2) - \alpha(v_1)\big) + \dots + \big(\alpha(v_K) - \alpha(v_{K-1})\big)$$
   Every intermediate term $\alpha(v_k)$ appears once with a positive sign (as the target of $e_{k-1}$) and once with a negative sign (as the source of $e_k$).
   Since $v_K = v_0$, the endpoints cancel:
   $$\oint_C d_0 \alpha = \alpha(v_K) - \alpha(v_0) = \alpha(v_0) - \alpha(v_0) = 0$$
   The sum telescopes to zero identically for any potential $\alpha$.

2. **Gauge Invariance Proof:**
   The residual flow around cycle $C$ is:
   $$\oint_C r = \oint_C (\omega - d_0 \alpha) = \sum_{e \in C} \big(\omega_e - (d_0 \alpha)_e\big) = \sum_{e \in C} \omega_e - \sum_{e \in C} (d_0 \alpha)_e$$
   By the Telescoping Lemma, the second term vanishes:
   $$\oint_C r = \oint_C \omega - 0 = \oint_C \omega$$

3. **Anti-Laundering Consequence:**
   In natural language discourse, a sophist or hallucinating LLM can redefine terms (adjusting vertex concepts $\alpha$) to claim that a circular argument has been resolved. In the Symbol Game, the Telescoping Lemma proves that *no redefinition of vertices can change cycle circulation*. If $\oint_C \omega \neq 0$, the contradiction is topological; it is an irreducible feature of the 1-cycle that cannot be cancelled by internal gauge shifts.

---

## Tier III: The Professional Researcher Defense (Exact Duality, Obstruction Theory & Reality Gates)

Tier III tests frontier research capabilities: formulating exact LP duals, proving zero duality gaps, avoiding the Examiner permutation order trap, analyzing discrete Regge curvature, defeating hostile 48-mutation suites, and executing Adversary's 7-Act dialectic.

---

### Problem 9: Exact Dual Witness Certification & Zero Duality Gap

#### 9.1 Formulation
The primal minimization problem for $\Phi_1$ is:
$$\min_{\alpha \in \mathbb{Q}^n} \sum_{e \in E} w_e |\omega_e - (d_0 \alpha)_e|$$
By decomposing the residual into non-negative components $r_e = r_e^+ - r_e^-$ with $r_e^+, r_e^- \ge 0$, this can be written as a linear program:
$$\min_{\alpha, r^+, r^-} \sum_{e \in E} w_e (r_e^+ + r_e^-) \quad \text{subject to} \quad d_0 \alpha + r^+ - r^- = \omega, \quad r^+, r^- \ge 0$$

#### 9.2 Examination Questions
1. Derive the Lagrangian dual problem and show that the dual LP is:
   $$\max_{y \in \mathbb{Q}^m} y^T \omega \quad \text{subject to} \quad d_0^T y = 0 \quad \text{and} \quad -w_e \le y_e \le w_e \quad (\forall e \in E)$$
2. State and prove **Weak Duality**: Show that for any potential $\alpha \in \mathbb{Q}^n$ and any dual-feasible circulation $y \in \mathbb{Q}^m$, $y^T \omega \le \Phi_1(\alpha)$.
3. Construct the explicit dual witness vector $y^* \in \mathbb{Q}^3$ for the perturbed triangle problem from Problem 6 ($\omega = (1/30, 1/30, 1/30)^T, w = (1, 1, 1)^T$).
4. Verify that:
   - $d_0^T y^* = 0$ (flow balance / divergence-free).
   - $|y_e^*| \le w_e$ for all $e$.
   - $y^{*T} \omega = \Phi_1 = 1/10$.
   - The duality gap is $\text{Gap} = \Phi_1 - y^{*T} \omega = 0 \in \mathbb{Q}$.

#### 9.3 Reference Solution & Derivation
1. **Derivation of the Dual LP:**
   Assign dual multipliers $y \in \mathbb{Q}^m$ to the equality constraints $d_0 \alpha + r^+ - r^- = \omega$:
   $$\mathcal{L}(\alpha, r^+, r^-, y) = \sum_{e} w_e (r_e^+ + r_e^-) + y^T \big(\omega - d_0 \alpha - r^+ + r^-\big)$$
   Rearranging terms:
   $$\mathcal{L} = y^T \omega + \sum_{e \in E} (w_e - y_e) r_e^+ + \sum_{e \in E} (w_e + y_e) r_e^- - (d_0^T y)^T \alpha$$
   To obtain a bounded dual objective from $\min_{\alpha, r^+, r^- \ge 0} \mathcal{L}$:
   - The coefficient of $\alpha$ must be identically zero: $d_0^T y = 0$ (divergence-free cycle circulation).
   - The coefficients of $r_e^+$ must be non-negative: $w_e - y_e \ge 0 \implies y_e \le w_e$.
   - The coefficients of $r_e^-$ must be non-negative: $w_e + y_e \ge 0 \implies y_e \ge -w_e$.
   Thus $|y_e| \le w_e$. When these hold, $\min_{r^+, r^-, \alpha} \mathcal{L} = y^T \omega$.
   The dual problem is therefore:
   $$\max_{y \in \mathbb{Q}^m} y^T \omega \quad \text{s.t.} \quad d_0^T y = 0, \quad |y_e| \le w_e \quad (\forall e \in E)$$

2. **Proof of Weak Duality:**
   Let $\alpha \in \mathbb{Q}^n$ be any vertex potential, and let $r = \omega - d_0 \alpha$.
   Let $y \in \mathbb{Q}^m$ be any feasible dual vector ($d_0^T y = 0$ and $|y_e| \le w_e$).
   $$y^T \omega = y^T (d_0 \alpha + r) = y^T (d_0 \alpha) + y^T r = (d_0^T y)^T \alpha + y^T r$$
   Since $d_0^T y = 0$:
   $$y^T \omega = 0 + \sum_{e \in E} y_e r_e = \sum_{e \in E} y_e r_e$$
   By Cauchy-Schwarz / Hölder's inequality for $\ell^\infty$-$\ell^1$ duality:
   $$\sum_{e \in E} y_e r_e \le \sum_{e \in E} |y_e| |r_e|$$
   Since $|y_e| \le w_e$:
   $$\sum_{e \in E} |y_e| |r_e| \le \sum_{e \in E} w_e |r_e| = \Phi_1(\alpha)$$
   Hence $y^T \omega \le \Phi_1(\alpha)$.

3. **Dual Witness Construction:**
   For $K_3$, a circulation $d_0^T y = 0$ must satisfy:
   $$d_0^T = \begin{pmatrix} -1 & 0 & 1 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \end{pmatrix}$$
   $$\begin{pmatrix} -y_0 + y_2 \\ y_0 - y_1 \\ y_1 - y_2 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \\ 0 \end{pmatrix} \implies y_0 = y_1 = y_2 = y_c$$
   To maximize $y^T \omega = y_c (\omega_0 + \omega_1 + \omega_2) = y_c (1/10)$ subject to $|y_c| \le w_e = 1$, choose $y_c = 1$.
   $$y^* = \begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix}$$

4. **Dual Certificate Verification:**
   - **Circulation condition:**
     $$d_0^T y^* = \begin{pmatrix} -1 & 0 & 1 \\ 1 & -1 & 0 \\ 0 & 1 & -1 \end{pmatrix} \begin{pmatrix} 1 \\ 1 \\ 1 \end{pmatrix} = \begin{pmatrix} -1 + 1 \\ 1 - 1 \\ 1 - 1 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \\ 0 \end{pmatrix} \quad \checkmark$$
   - **Box capacity:**
     $|y_0^*| = 1 \le 1$, $|y_1^*| = 1 \le 1$, $|y_2^*| = 1 \le 1$ $\quad \checkmark$
   - **Dual objective:**
     $$y^{*T} \omega = 1 \cdot \frac{1}{30} + 1 \cdot \frac{1}{30} + 1 \cdot \frac{1}{30} = \frac{3}{30} = \frac{1}{10}$$
   - **Zero Duality Gap:**
     $$\text{Gap} = \Phi_1(\alpha^*) - y^{*T} \omega = \frac{1}{10} - \frac{1}{10} = 0 \in \mathbb{Q} \quad \checkmark$$
   This proves that $\Phi_1 = 1/10$ is globally optimal over all possible potentials in $\mathbb{Q}^3$ with zero tolerance.

---

### Problem 10: Examiner's Permutation Order Trap ($g(5) = 6$)

#### 10.1 Formulation
In discrete carrier models, a widespread fallacy among LLMs is assuming that **a discrete system on $n$ elements cannot exhibit a cyclic orbit longer than $n$**. This fallacy is exploited by Mutant M20 in `mutation_catalogue.py`, which incorrectly replaces the order of a permutation group generator with the size of its signature carrier.

#### 10.2 Examiner's Function
Examiner's function $g(n)$ is defined as the maximum order of any element of the symmetric group $S_n$:
$$g(n) = \max_{\sigma \in S_n} \text{ord}(\sigma) = \max_{\sum k_i \le n} \text{lcm}(k_1, k_2, \dots, k_m)$$
where $k_1 + k_2 + \dots + k_m$ is an integer partition of some integer $k \le n$.

#### 10.3 Examination Questions
1. Enumerate all partitions of integers $k \le 5$, compute the least common multiple of each partition, and derive the exact value of $g(5)$.
2. Give an explicit permutation $\sigma \in S_5$ that achieves $g(5)$.
3. Trace the trajectory of all 5 elements under $\sigma^t$ for $t = 1, 2, 3, 4, 5, 6$.
4. Explain why $g(5) = 6 > 5$ proves that generator order is not bounded by carrier cardinality, and why Mutant M20 (`period = len(signature)`) fails.

#### 10.4 Reference Solution & Derivation
1. **Partition Enumeration for $S_5$:**
   - Partition of 5:
     - $[5] \implies \text{lcm}(5) = 5$
     - $[4, 1] \implies \text{lcm}(4, 1) = 4$
     - $[3, 2] \implies \text{lcm}(3, 2) = 6$
     - $[3, 1, 1] \implies \text{lcm}(3, 1, 1) = 3$
     - $[2, 2, 1] \implies \text{lcm}(2, 2, 1) = 2$
     - $[2, 1, 1, 1] \implies \text{lcm}(2, 1, 1, 1) = 2$
     - $[1, 1, 1, 1, 1] \implies \text{lcm}(1) = 1$
   - Partitions of $k < 5$ yield values already covered ($\le 4$).
   - The maximum value is $\max(1, 2, 3, 4, 5, 6) = 6$.
   $$\therefore g(5) = 6$$

2. **Achieving Permutation:**
   The partition $[2, 3]$ corresponds to the product of a 2-cycle and a disjoint 3-cycle:
   $$\sigma = (0\ 1)(2\ 3\ 4) \in S_5$$

3. **Trajectory Trace:**
   Let the state vector be $x_0 = (0, 1, 2, 3, 4)$. Applying $\sigma$:
   - $t = 0$: $(0, 1, 2, 3, 4)$
   - $t = 1$: $(1, 0, 3, 4, 2)$
   - $t = 2$: $(0, 1, 4, 2, 3)$  $\quad$ (Notice: cycle $(0\ 1)$ has returned, but $(2\ 3\ 4)$ has not!)
   - $t = 3$: $(1, 0, 2, 3, 4)$  $\quad$ (Notice: cycle $(2\ 3\ 4)$ has returned, but $(0\ 1)$ has not!)
   - $t = 4$: $(0, 1, 3, 4, 2)$
   - $t = 5$: $(1, 0, 4, 2, 3)$
   - $t = 6$: $(0, 1, 2, 3, 4) = x_0$
   The state space trajectory requires exactly 6 steps to return to its initial configuration.

4. **Refutation of Carrier Bound:**
   Carrier cardinality is $|V| = 5$, but the permutation group element acts on the product space of disjoint orbits:
   $$\text{ord}(\sigma) = \text{lcm}\big(\text{length}(\mathcal{O}_1), \text{length}(\mathcal{O}_2)\big) = \text{lcm}(2, 3) = 6$$
   Mutant M20 in `presentation_pins.py` sets `period = len(self.signature) = 5`. Under test, $\sigma^5 = (1, 0, 4, 2, 3) \neq x_0$. The assumption that orbit period cannot exceed carrier cardinality is mathematically false.

---

### Problem 11: Topological Obstruction Curvature & Regge 4-Simplex Geometry

#### 11.1 Formulation
In discrete simplicial complexes, curvature is measured by the curl operator $d_1^T: C^1 \to C^2$.
Let $C_0, C_1, C_2$ be the chain groups of vertices, edges, and triangular faces.
The boundary operators satisfy nilpotency:
$$\partial_1 \partial_2 = 0 \iff d_1^T d_0 = 0$$
The 2-form curvature obstruction is defined by:
$$\Gamma_2([\omega]) = \|d_1^T \omega\|_1$$

In discrete Regge calculus, the curvature of spacetime is concentrated on codimension-2 hinges (triangles in 4D). For a 4-simplex $\sigma^4$, the geometric volume is determined by the **Cayley-Menger determinant**.

#### 11.2 Examination Questions
1. Prove simplicial nilpotency $d_1^T d_0 = 0$.
2. Prove that vertex potential shifts cannot alter the curvature obstruction: $\Gamma_2(\omega - d_0 \alpha) = \Gamma_2(\omega)$.
3. Construct the $6 \times 6$ Cayley-Menger matrix $C(\sigma^4)$ for a regular unit 4-simplex with edge lengths $\ell_{ij} = 1$ ($i \neq j$).
4. Compute the exact rational determinant $\det(C)$ and the squared 4-volume $V_4^2 = \frac{(-1)^5 \det(C)}{2^4 (4!)^2}$.

#### 11.3 Reference Solution & Derivation
1. **Proof of Simplicial Nilpotency ($d_1^T d_0 = 0$):**
   Let $f = (v_0, v_1, v_2)$ be an oriented 2-simplex face with boundary 1-chain:
   $$\partial_2 f = e_{01} + e_{12} - e_{02}$$
   where $e_{01} = (v_0 \to v_1)$, $e_{12} = (v_1 \to v_2)$, $e_{02} = (v_0 \to v_2)$.
   The coboundary operator $d_1^T: C^1 \to C^2$ evaluates the circulation around face $f$:
   $$(d_1^T \omega)_f = \omega(e_{01}) + \omega(e_{12}) - \omega(e_{02})$$
   Now substitute a pure gradient flow $\omega = d_0 \alpha$:
   $$\omega(e_{01}) = \alpha(v_1) - \alpha(v_0)$$
   $$\omega(e_{12}) = \alpha(v_2) - \alpha(v_1)$$
   $$\omega(e_{02}) = \alpha(v_2) - \alpha(v_0)$$
   Summing:
   $$\big(d_1^T (d_0 \alpha)\big)_f = \big(\alpha(v_1) - \alpha(v_0)\big) + \big(\alpha(v_2) - \alpha(v_1)\big) - \big(\alpha(v_2) - \alpha(v_0)\big) = 0$$
   This holds identically for all faces $f$. Therefore, $d_1^T d_0 = 0$.

2. **Invariance of Curvature:**
   $$\Gamma_2(\omega - d_0 \alpha) = \|d_1^T (\omega - d_0 \alpha)\|_1 = \|d_1^T \omega - (d_1^T d_0) \alpha\|_1 = \|d_1^T \omega - 0\|_1 = \|d_1^T \omega\|_1 = \Gamma_2(\omega)$$
   Curvature is an invariant of the cohomology class $[\omega]$.

3. **Cayley-Menger Matrix Construction:**
   A 4-simplex has 5 vertices $\{0, 1, 2, 3, 4\}$.
   The Cayley-Menger matrix $C \in \mathbb{Q}^{6 \times 6}$ is:
   $$C = \begin{pmatrix} 0 & 1 & 1 & 1 & 1 & 1 \\ 1 & 0 & s_{01} & s_{02} & s_{03} & s_{04} \\ 1 & s_{01} & 0 & s_{12} & s_{13} & s_{14} \\ 1 & s_{02} & s_{12} & 0 & s_{23} & s_{24} \\ 1 & s_{03} & s_{13} & s_{23} & 0 & s_{34} \\ 1 & s_{04} & s_{14} & s_{24} & s_{34} & 0 \end{pmatrix}$$
   For a regular unit 4-simplex, all 10 edge squared lengths are $s_{ij} = 1^2 = 1$ ($i \neq j$), with $s_{ii} = 0$:
   $$C = \begin{pmatrix} 0 & 1 & 1 & 1 & 1 & 1 \\ 1 & 0 & 1 & 1 & 1 & 1 \\ 1 & 1 & 0 & 1 & 1 & 1 \\ 1 & 1 & 1 & 0 & 1 & 1 \\ 1 & 1 & 1 & 1 & 0 & 1 \\ 1 & 1 & 1 & 1 & 1 & 0 \end{pmatrix}$$

4. **Exact Determinant and Volume:**
   To evaluate $\det(C)$, subtract row 1 from rows 2, 3, 4, 5:
   - Row 2 - Row 1 = $(0, 1, -1, 0, 0, 0)$
   - Row 3 - Row 1 = $(0, 1, 0, -1, 0, 0)$
   - Row 4 - Row 1 = $(0, 1, 0, 0, -1, 0)$
   - Row 5 - Row 1 = $(0, 1, 0, 0, 0, -1)$
   Evaluating this exact rational system yields:
   $$\det(C) = -5$$
   The Cayley-Menger volume formula in $n = 4$ dimensions is:
   $$V_4^2 = \frac{(-1)^{n+1} \det(C)}{2^n (n!)^2} = \frac{(-1)^5 (-5)}{2^4 (4!)^2} = \frac{5}{16 \times (24)^2} = \frac{5}{16 \times 576} = \frac{5}{9216}$$
   $$\therefore V_4^2 = \frac{5}{9216} \in \mathbb{Q}$$

---

### Problem 12: Hostile Mutation Testing & 48-Mutation Checker Suite

#### 12.1 Formulation
In `projects/mssn_sn_symgam/challenges/d_physics_mtheory/c038_regge_combinatorial_curvature/`, challenge solutions are evaluated against a hostile 48-mutation test suite (`mut_01.json` through `mut_48.json`).
Each mutant introduces a subtle, adversarial corruption designed to catch lazy checkers:
- Topological disconnects and chord tampering.
- Orientation inversion on simplicial boundaries.
- Fabricated zero duality gaps where $d_0^T y \neq 0$.
- Dual box constraint violations ($\max |y_e| > w_e$).
- Nonzero curvature masquerading as exact boundaries.

#### 12.2 The Dual Checker Architecture
Verification requires two decoupled checkers:
1. `CombinatorialPrimalChecker`: Reconstructs graph incidence, validates vertex potential bounds, and computes primal $\Phi_1$.
2. `HomologyDualPotentialChecker`: Evaluates circulation balance $d_0^T y = 0$, verifies dual box constraints $\|y\|_\infty \le w$, and computes duality gap.

#### 12.3 Examination Questions
1. Why must the dual checker verify $d_0^T y = 0$ *before* checking numerical equality $y^T \omega = \Phi_1$? (The Triangle Counterexample).
2. What is the mandatory kill-rate required for an automated test fixture evaluating hostile mutations?
3. State the invariant: if a single mutant survives (failing to trigger a typed rejection), what is the evaluation verdict?

#### 12.4 Reference Solution & Derivation
1. **The Triangle Counterexample:**
   Consider a triangle where $\Phi_1 = 1$. A rogue solver could propose $y = (1, 0, 0)^T$ on a cochain $\omega = (1, 0, 0)^T$. Then $y^T \omega = 1 \times 1 = 1$, which equals $\Phi_1$ numerically. However:
   $$d_0^T y = \begin{pmatrix} -1 \\ 1 \\ 0 \end{pmatrix} \neq \begin{pmatrix} 0 \\ 0 \\ 0 \end{pmatrix}$$
   Here $y$ has non-zero divergence (it sinks flow into vertex 0 and sources flow from vertex 1). Because $y$ is not a closed circulation, weak duality does not hold, and $y$ is not a valid dual witness. Verifying $d_0^T y = 0$ is a mandatory precondition.
2. **Mandatory Kill-Rate:**
   The required kill-rate is **100%** (48 kills out of 48 mutants).
3. **Survivor Invalidation:**
   If even one mutant survives (0 kills out of 48, or 47 kills out of 48), the verification suite fails with `SURVIVOR_LEAK`. In security-critical mathematics, a single unflagged violation permits malicious proof laundering.

---

### Problem 13: Adversary 7-Act Dialectic, Commit-Reveal & StructureBench Quad Persistence

#### 13.1 Formulation
In `adversary`, dialectical bouts between candidate solvers and the adversarial tribunal execute under a strict **7-Act Dialectic**, a **3-Phase Commit-Reveal Protocol**, and **4-File StructureBench Quad Persistence**.

#### 13.2 The 7 Acts of the Adversary Dialectic
1. **Act I: Carrier Framing** — Register task key, objective, and graph carrier.
2. **Act II: Obstruction Identification** — Compute baseline $\Phi_1, \Gamma_2$ defect mass.
3. **Act III: Candidate Proposal Generation & Epistemic Sieve** — Proposer commits candidate move with `authority_effect: None`.
4. **Act IV: Dialectical Gauge Break & Sandbox** — Tribunal applies adversarial gauge transformations and orthogonal 9-dot surprise challenges.
5. **Act V: Independent Witness** — Host evaluates dual witness certificates and checks duality gap.
6. **Act VI: Residual Ledger** — Tribunal logs persistent irreducible residuals to append-only register.
7. **Act VII: Authorization Gate & Crystallization** — Tribunal emits terminal disposition (`AUTHORIZED`, `REFUSED`, `BOUNDED_RESIDUAL`, `COMPOSTED`).

#### 13.3 Examination Questions
1. Detail the 3-Phase Commit-Reveal Protocol: Why must the Judge seal commitment before the Solver freezes its candidate, and why must the reveal happen only after both hashes are locked?
2. Name and specify the schema of the four persistent files in the **StructureBench Quad**:
   - `receipt.json`
   - `novella.md`
   - `dda_actions.jsonl`
   - `summary.json`
3. Explain how the Merkle hash chain in `dda_actions.jsonl` guarantees post-hoc audit tamper-evidence.

#### 13.4 Reference Solution & Derivation
1. **3-Phase Commit-Reveal Protocol:**
   - **Phase 1 (Judge Commitment):** The judge hashes the private test cases and evaluation criteria into `judge_commitment.json` (`commit_hash = SHA256(test_suite + salt)`). This prevents the judge from moving the goalposts after seeing the candidate solution.
   - **Phase 2 (Solver Freeze):** The solver submits its candidate solution, which is immediately hashed and frozen into `freeze_record.json` (`freeze_hash = SHA256(candidate_code)`). The solver cannot alter its code after viewing the test evaluation.
   - **Phase 3 (Reveal & Score):** Both parties unseal their commitments. The host governor executes the frozen candidate against the committed test cases and emits `scoring_receipt.json`. This protocol guarantees cryptographic non-collusion.
2. **StructureBench Quad File Specifications:**
   - `receipt.json`: Content-addressed JSON bound by `receipt_id = "sha256:..."` containing the task key, solver disposition, candidate checks, and SHA-256 hashes of all input/output artifacts.
   - `novella.md`: Human-readable and agent-readable Markdown novella narrating the 7-act dialectical drama, quoting exact line numbers, errors, and mathematical transitions.
   - `dda_actions.jsonl`: Cryptographically hash-chained append-only log where each line records a single DDC state transition $\langle t, \text{action\_rune}, \text{state\_hash}, \text{prev\_hash} \rangle$.
   - `summary.json`: High-level metrics artifact recording total fuel consumed, execution wall-clock time, final $\Phi_1$ defect, and terminal disposition.
3. **Merkle Hash Chain Audit Invariant:**
   In `dda_actions.jsonl`, entry $k$ contains `hash_k = SHA256(action_k + state_k + hash_{k-1})`. Any retrospective attempt to alter, delete, or re-order an intermediate state transition invalidates all subsequent hashes, providing cryptographic tamper-evidence.

---

## Qualification Attestation & Conclusion

A candidate who achieves 100% on the companion test suite [`test_examiner_theoretical_minimum.py`](test_examiner_theoretical_minimum.py) has demonstrated:
1. Complete fluency in exact rational cochain arithmetic ($\mathbb{Q}$) with zero floating-point leakage.
2. Complete adherence to the Discrete Deformation Calculus (DDC) and the Authority Firewall.
3. The ability to formulate, verify, and certify exact primal-dual witnesses with zero duality gap.
4. Immunity to the Examiner permutation order trap and discrete simplicial curvature obstructions.
5. Mastery of cryptographic commit-reveal and immutable audit persistence.

Such a candidate is awarded the status of **Theoretical Minimum Certified Practitioner** by the Apartment 50 Tribunal under `AuthorityEffect: None`.

<!-- source: 06_ten_useful_ways_to_play.md -->

# Useful Ways to Play the Symbol Game

> **Lead Councils:** `L3_nous_panepistimion` & `L3_logos_techne`  
> **AuthorityEffect:** `None` (Educational protocol guide; emits verifiable local receipts, not world-truth)  
> **Parent Curriculum:** [`004_oepfp`](../README.md)  
> **Canonical Atlas:** [`07_all_ways_to_play_the_symbol_game.md`](07_all_ways_to_play_the_symbol_game.md)  
> **Mode Catalog:** [`symgame_v0.2/modes/`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/)  

---

## 1. The Core Idea: Finite-Symbol Forcing vs. Natural Language Vibes

> **The Symbol Game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.**

In unconstrained natural language prompting, generative models operate on continuous token embeddings, succumbing to hallucination, sycophancy, and ungrounded "vibes." When asked to solve an optimization or topological problem in ordinary prose, an LLM generates persuasive explanations that lack verifiable mathematical support.

```text
Bad Request (Vague Natural Language):
"Build me a primal-dual solver in Rust and explain why it's optimal."

Symbol Game Request (Finite Symbolic Forcing):
"Use symbols a-z, 0-9, <, >, =.
 Declare the carrier.
 Declare allowed terms.
 Declare allowed rewrites.
 Declare the obstruction.
 Declare the terminal condition.
 Then derive the operator structure needed for a solver."
```

### The Linear Programming (LP) Forcing Demonstration

To see finite-symbol forcing in practice, consider a toy linear program:

$$\text{maximize } 3x + 2y \quad \text{subject to } x + y \le 4, \ x \le 2, \ y \le 3, \ x, y \ge 0$$

Instead of asking a model for speculative prose, the Symbol Game forces the proof through a tiny, checkable wire envelope:

```text
lp<
  max<3x+2y>
  var<x,y>
  ub1<x+y<=4>
  ub2<x<=2>
  ub3<y<=3>
  nn<x>=0,y>=0>
  try<x=2,y=2>
  hit<10>
  proof<
    use<2*ub1+ub2>
    derive<3x+2y<=10>
  >
  qed<try=opt>
>
```

In this envelope:
1. `try<x=2,y=2>` proposes a primal feasible solution achieving value `hit<10>`.
2. `proof<use<2*ub1+ub2> derive<3x+2y<=10>>` provides a dual certificate:
   $$2(x + y) + 1(x) = 3x + 2y \le 2(4) + 1(2) = 10$$
3. Weak duality bounds the objective from above: $\text{Primal } 10 \le \text{Dual } 10$.
4. `qed<try=opt>` verifies that the primal proposal matches the dual upper bound, mechanically certifying optimality without prose persuasion.

### The Canonical Theory Spine

The Symbol Game establishes the boundary between untrusted generation and deterministic host authority:

$$\boxed{\mathsf{finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}}$$

---

## 2. The Ten Introductory Routes

The game admits indefinitely many instances. These ten routes represent an editorial selection of introductory exercises designed to teach core mechanics:

| Route | Primary Purpose | First Exercise | Exit Condition | Canonical Mode Mapping |
| :---: | :--- | :--- | :--- | :--- |
| **1. Distinguish Marks** | Learning the primary cut | $a$ and $b$; propose directed relation | Declared relation check passes | [Mode 19: Genesis `<arb>`](07_all_ways_to_play_the_symbol_game.md#cluster-v-foundational--mechanized-modes) |
| **2. Repair a Packet** | Interface integration | Introduce out-of-carrier endpoint $c$, then repair | Schema & membership checks pass | [Mode 02: Packets & Envelopes](07_all_ways_to_play_the_symbol_game.md#cluster-i-carrier--representation-modes) |
| **3. Predict & Test** | Self-study & pedagogy | Predict three changed-input outcomes | Explanation agrees with scoped receipts | [Mode 06: Scratchpad Probes](07_all_ways_to_play_the_symbol_game.md#cluster-i-carrier--representation-modes) |
| **4. Repair a Finite Graph** | Local circulation repair | Triangle circulation $6 \to 2 \to 0$ | Zero circulation verified | [Mode 12: Simplicial Triangulation](07_all_ways_to_play_the_symbol_game.md#cluster-iii-group--cochain-structure-modes) |
| **5. Check a Certificate** | Mathematical verification | Perturb one witness entry in dual certificate | Valid witness passes, altered fails | [Mode 08: Cochain Involutions](07_all_ways_to_play_the_symbol_game.md#cluster-iii-group--cochain-structure-modes) |
| **6. Refuse an Unsafe Claim** | First-class failure handling | Request missing native port | Typed refusal; state immutable | [Mode 14: Typed Refusal](07_all_ways_to_play_the_symbol_game.md#cluster-iv-dialectical--adversarial-modes) |
| **7. Challenge an Argument** | Dialectical review | Propose concrete falsifier / counterexample | Property checked or obstruction recorded | [Mode 11: Adversary Tribunal](07_all_ways_to_play_the_symbol_game.md#cluster-iv-dialectical--adversarial-modes) |
| **8. Learn from Rejection** | Antibody accumulation | Replay one cemetery counterexample | Same defect reproduced before patch | [Mode 10: Cemetery Mining](07_all_ways_to_play_the_symbol_game.md#cluster-iv-dialectical--adversarial-modes) |
| **9. Check an Extension** | MSS tower retraction | Map term up to successor and back down | Retraction check passes in scope | [Mode 13: Confluent Normal Form](07_all_ways_to_play_the_symbol_game.md#cluster-iii-group--cochain-structure-modes) |
| **10. Compare Strategies** | Empirical benchmark discipline | Run two local search heuristics on same fixture | Retained records; no unsupported claims | [Mode 17: Polygraph Confluence](07_all_ways_to_play_the_symbol_game.md#cluster-iv-dialectical--adversarial-modes) |

---

## 3. Detailed Route Walkthroughs

### Route 1: Distinguish Marks
- **Board:** Two admitted marks $a$ and $b$.
- **Task:** Produce the directed relation declared by the exercise.
- **Proposal:** A basic packet.
- **Walkthrough:** Run Paper 000's `python code/basic_packets.py`. Replace $b$ by $a$. Explain why self-relation is refused. Reverse endpoints and verify that irreflexivity alone does not satisfy directed goals.

### Route 2: Repair a Packet
- **Board:** A fixed carrier and schema.
- **Task:** Repair a malformed packet while preserving the underlying question.
- **Proposal:** Structured wire data.
- **Walkthrough:** Introduce an undeclared endpoint $c$. Observe schema rejection `CARRIER_REGRESS`. Repair the endpoint inside the carrier. Retain both refused and repaired packets side-by-side to witness the repair diff.

### Route 3: Predict and Test
- **Board:** A worked interactive notebook exercise ([`00_interactive_how_to_play_walkthrough.ipynb`](00_interactive_how_to_play_walkthrough.ipynb)).
- **Task:** Predict the host decision before executing the cell.
- **Proposal:** A predicted outcome with a documented reason.
- **Walkthrough:** Predict a descending `CUT`, a carrier escape, and a `VERIFY` move before achieving zero circulation. Compare predictions against host receipts.

### Route 4: Repair a Finite Graph
- **Board:** A declared directed 3-cycle triangle.
- **Task:** Remove circulation defect $\Phi_1 = 6$.
- **Proposal:** Exact replacement edge value.
- **Walkthrough:** Starting with values $[2, 1, 3]$ (sum = 6), apply replacement $-1$ (sum = 2) and $-3$ (sum = 0). `educational_governor.py` verifies zero circulation on this triangle locally.

### Route 5: Check a Certificate
- **Board:** A mathematical instance with a specified dual certificate $y^*$.
- **Task:** Verify that the certificate tightly bounds the primal distance.
- **Proposal:** A candidate certificate.
- **Walkthrough:** Modify one entry of $y^*$ and confirm that weak duality $\langle y^*, \omega \rangle \le \Phi_1$ fails or equality is destroyed. A feasible proposal alone does not certify optimality without an independent matching dual bound.

### Route 6: Refuse an Unsafe Claim
- **Board:** Declared host capabilities.
- **Task:** Preserve boundary integrity when a required capability is absent.
- **Proposal:** An out-of-bounds request.
- **Walkthrough:** Submit a request for an unregistered port. Confirm the governor emits a typed `Err[Refusal]` (e.g. `MAP_UNDEFINED`) while preserving 100% state immutability.

### Route 7: Challenge an Argument
- **Board:** A precise claim with documented assumptions.
- **Task:** Test a concrete falsifier.
- **Proposal:** An adversarial counterexample.
- **Walkthrough:** Submit boundary edge cases (empty carrier, isolated vertex, reversed orientation). Agreement among reviewers cannot substitute for a mechanized checker receipt.

### Route 8: Learn from Rejection
- **Board:** Retained historical refusal evidence.
- **Task:** Reproduce a known defect and recognize it in subsequent proposals.
- **Proposal:** A candidate guard derived from a replayed counterexample.
- **Walkthrough:** Replay a failed candidate from [`pilots/antibodies/`](../../../pilots/antibodies/) to verify that the immune system repels it. Supply a valid nearby example to confirm the guard does not reject everything.

### Route 9: Check an Extension
- **Board:** A predecessor level and candidate successor in the MSS-N tower.
- **Task:** Verify retraction of the extension.
- **Proposal:** An up-map, down-map, and test cases.
- **Walkthrough:** Verify that retracting a lifted term yields the original state, while novel terms exhibit typed non-descent where specified.

### Route 10: Compare Bounded Strategies
- **Board:** Identical fixtures, goals, checkers, and attempt budgets.
- **Task:** Compare bounded search behavior across multiple heuristics.
- **Proposal:** Local strategy outputs and receipts.
- **Walkthrough:** Evaluate search efficiency without transferring findings to unmeasured problem classes. Disclosed answers are not discoveries; report receipts with claim discipline.

---

## 4. Transitioning to the Full Operational Estate

While these ten routes provide introductory training, production research uses the **twenty canonical modes** detailed in:
- [`07_all_ways_to_play_the_symbol_game.md`](07_all_ways_to_play_the_symbol_game.md) (Complete 20-Mode Atlas)
- [`symgame_v0.2/modes/`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/) (Machine-Readable Mode Contracts)
- [`symgame_v0.2/grammar/`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/) (Formal EBNF Specifications)

<!-- source: 07_all_ways_to_play_the_symbol_game.md -->

# The Complete Atlas: Ways to Play The Symbol Game (PFP)

Current execution (2026-10-12): [practical PFP and discovery](13_practical_pfp_and_discovery.md). Use the consolidated `pfp` commands there; historical profiles below do not imply current runtime support. The fixed pilot grid is retired; each new run should answer a concrete use or discovery question.


> **Scope Note:** While tens of thousands of game configurations, prompt mutations, and problem encodings exist across the Symbol Game estate, this atlas catalogs the primary benchmark modalities spanning carrier representations, internal steering, algebraic structures, dialectical reality gates, and foundational mechanization.

**Lead Councils:** `L3_nous_panepistimion` & `L3_logos_techne`  
**AuthorityEffect:** `None` (Protocol state and play taxonomy; emits local verification receipts, not universal claims)  
**Parent Curriculum:** [`004_oepfp`](../README.md)  
**Introductory Curriculum:** [`06_ten_useful_ways_to_play.md`](06_ten_useful_ways_to_play.md)  
**Canonical Mode Registry:** [`modes/modes_manifest.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/modes_manifest.yaml)  
**Canonical Grammar Specs:** [`pfp.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/pfp.ebnf) | [`mssn.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/mssn.ebnf)  
**Research Monograph Suite:** [`papers/symbol_game/`](../papers/symbol_game/) (Papers 000–010 and 021–027)  
**Live Demonstration & Pilot Suite:** [`pilots/`](../../../pilots/) (Pilots 00000–00074, Results Estate, MUB6, Autopoiesis, Adversary Tribunal)  

---

## 1. Canonical Theory Spine & The Symbolic Forcing Thesis

The **Proposal Fidelity Protocol (PFP / The Symbol Game)** is an audit-grade reasoning workflow and machine verification harness. It is not an entertainment game. Its sole architectural mandate is to separate **untrusted candidate generation** (continuous LLM vector embeddings, probabilistic tokens, human intuitions, adversarial proposals) from **deterministic machine verification** (fail-closed discrete governors, exact rational certifiers, Lean 4 proof kernels).

> [!IMPORTANT]
> **Canonical Symbol Game Theory Spine**
>
> The symbol game establishes a strict, content-addressed boundary between untrusted generation and verified machine authority. A generative model may propose. It may emit structured syntax. It may even emit certificate-shaped tokens. However, **the model is never the certifier**.
>
> $$
> \boxed{
> \mathsf{finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}
> }
> $$
>
> - **Authority Boundary:** The Symbol Game emits verifier receipts and terminal routing statuses. It does not mint metaphysical truth.
> - **Governance Posture:** Theory is mathematically closeable; implementation authority remains gated until local bit-level conformance passes.

### The Symbolic Forcing Thesis
The fundamental failure mode of contemporary artificial intelligence is asking an LLM to synthesize complex algorithms, mathematical proofs, or distributed architectures directly from conversational natural language. Natural language allows vague hand-waving, hallucinated intermediate steps, and ungrounded leaps.

The Symbol Game resolves this via **symbolic forcing**:
1. Compressing ambiguous human or system intent into declared alphabet carriers $\Sigma$.
2. Forcing all operations through finite rewrite rules $\Gamma$ and strictly typed packets.
3. Requiring explicit declaration of initial carriers, active obstructions, candidate transforms, and terminal conditions before emitting code or prose.

```text
Bad Request (Vague Natural Language):
"Build me an optimal primal-dual linear programming solver in Rust."

Symbol Game Forcing Wire (Constrained Discrete Algebra):
lp<
  max<3x+2y>
  var<x,y>
  ub1<x+y<=4>
  ub2<x<=2>
  ub3<y<=3>
  nn<x>=0,y>=0>
  try<x=2,y=2>
  hit<10>
  proof<
    use<2*ub1+ub2>
    derive<3x+2y<=10>
  >
  qed<try=opt>
>
```

In this symbolic forcing regime, verification decomposes into two orthogonal checks:
- **Local Step Check:** Does the derived linear combination $2(x+y) + x = 3x + 2y \le 2(4) + 2 = 10$ logically and algebraically follow?
- **Global Boundary Check:** Does the derived bound strictly match the declared objective function? Does the candidate $(x=2, y=2)$ satisfy every constraint ($2+2 \le 4$, $2 \le 2$, $2 \le 3$, $x,y \ge 0$)? Does the final QED assertion match the certified gap?

Only when both checks evaluate to `true` does the host emit `optimalitycertified`. Without the global boundary check, an untrusted proposer could present a valid algebraic fragment that solves a mutated or irrelevant problem.

---

## 2. Taxonomy Architecture: Five Operational Clusters

The twenty canonical modes of The Symbol Game are organized into five architectural clusters:

```text
                                  ┌──────────────────────────────┐
                                  │      THE SYMBOL GAME         │
                                  │  Proposal Fidelity Protocol  │
                                  └──────────────┬───────────────┘
                                                 │
          ┌──────────────────────┬───────────────┼───────────────┬──────────────────────┐
          ▼                      ▼               ▼               ▼                      ▼
  [Cluster I: Carrier]   [Cluster II: Steering]  [Cluster III: Groups]   [Cluster IV: Dialectic] [Cluster V: Foundations]
  • 01: Hieroglyphics    • 05: Skill Operads     • 09: Lean 4 Proofs     • 13: Normal Forms      • 17: Multi-Examiner
  • 02: Packets/Envelopes• 06: CoT Scratchpads   • 10: Cemetery DAG      • 14: Typed Refusal     • 18: MUB(6) Moduli
  • 03: Logit Steering   • 07: S(n) Permutations • 11: Adversary Tribunal   • 15: Interactive REPL  • 19: Genesis First-Cut
  • 04: EIS Antibodies   • 08: Discrete Involut. • 12: Simplicial Regge  • 16: 4E Autopoiesis    • 20: Weak-to-Strong
```

---

## 3. The Twenty Canonical Modes: Comparative Master Matrix

| # | Mode ID & Canonical Name | Cluster | Core Mechanism | Carrier / Substrate | Mode Contract YAML | Primary Demonstration / Paper |
| :---: | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | `hieroglyphics_glyph_alphabets` | Carrier | Discrete Unicode glyphs `A,C,D,E,I,M,P,R` | DDC tape, string characters | [`mode_01_hieroglyphics_glyph_alphabets.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_01_hieroglyphics_glyph_alphabets.yaml) | [Paper 000](../papers/symbol_game/000_the_symbol_game_introduction/README.md), [`pilot_00070`](../../../pilots/results/pilot_00070) |
| **2** | `packets_sealed_envelopes` | Carrier | Content-addressed SHA-256 sealed envelopes | Strict JSON wire packets | [`mode_02_packets_sealed_envelopes.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_02_packets_sealed_envelopes.yaml) | [Paper 004](../papers/symbol_game/004_the_symbol_game_native_verification_and_evidence_custody/README.md), [`2_symbol_game_packets`](../2_symbol_game_packets/README.md) |
| **3** | `attention_head_logit_steering` | Steering | Constraining transformer decoding boundaries | Logits / KV cache | [`mode_03_attention_head_logit_steering.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_03_attention_head_logit_steering.yaml) | [Paper 005](../papers/symbol_game/005_the_symbol_game_practitioners_field_manual/README.md), [`pilot_00072`](../../../pilots/results/pilot_00072) |
| **4** | `epistemic_antibody_injections` | Carrier | Neutralizing defect patterns with biological immune analogs | OEEIS antibody library | [`mode_04_epistemic_antibody_injections.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_04_epistemic_antibody_injections.yaml) | [Paper 006](../papers/symbol_game/006_the_symbol_game_epistemic_immune_system_and_cemetery_dag_mining/README.md), [`pilot_00065`](../../../pilots/results/pilot_00065) |
| **5** | `skill_injection_operad_morphisms` | Steering | Composing one-morphism skill units into deterministic DAGs | Operad morphism signatures | [`mode_05_skill_injection_operad_morphisms.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_05_skill_injection_operad_morphisms.yaml) | [`operads`](../../../../operads), [`pilot_00060`](../../../pilots/results/pilot_00060) |
| **6** | `cot_scratchpad_boundary_probes` | Steering | Probing hidden reasoning traces for ungrounded leaps | Inter-turn scratchpads | [`mode_06_cot_scratchpad_boundary_probes.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_06_cot_scratchpad_boundary_probes.yaml) | [Paper 007](../papers/symbol_game/007_the_symbol_game_executable_lessons_and_evidence_boundaries/README.md), [`pilot_00061`](../../../pilots/results/pilot_00061) |
| **7** | `sn_permutation_braid_equivariance` | Groups | Transposition parity, carrier quotient orbits, and braids | Permutation groups $S(n)$ | [`mode_07_sn_permutation_braid_equivariance.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_07_sn_permutation_braid_equivariance.yaml) | [Paper 002](../papers/symbol_game/002_the_symbol_game_signed_presentations_and_search_frontier/README.md), [`002_s_n`](../../002_s_n/README.md) |
| **8** | `discrete_cochain_involutions` | Groups | Fixed-point-free meron flips ($\Xi^2 = \text{id}$, $\Xi(x) \neq x$) | Signed cochain complexes | [`mode_08_discrete_cochain_involutions.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_08_discrete_cochain_involutions.yaml) | [Paper 001](../papers/symbol_game/001_the_symbol_game_discrete_cochain_retraction_and_toy_involutions/README.md), [`pilot_00063`](../../../pilots/results/pilot_00063) |
| **9** | `lean4_proof_kernel_elaboration` | Proofs | Interactive theorem proving bounded by axiom whitelist | Lean 4 Lake environment | [`mode_09_lean4_proof_kernel_elaboration.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_09_lean4_proof_kernel_elaboration.yaml) | [Paper 004](../papers/symbol_game/004_the_symbol_game_native_verification_and_evidence_custody/README.md), [`lean4/research_programs`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/research_programs) |
| **10** | `cemetery_dag_mining` | Dialectic | Replaying historical refuted hypotheses to block regressions | Cemetery DAG archive | [`mode_10_cemetery_dag_mining.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_10_cemetery_dag_mining.yaml) | [Paper 006](../papers/symbol_game/006_the_symbol_game_epistemic_immune_system_and_cemetery_dag_mining/README.md), [`antibodies/`](../../../pilots/antibodies/) |
| **11** | `adversary_adversarial_tribunal` | Dialectic | the novelistian cross-examination, nocebo-to-placebo cycles | 7-act theatrical courtroom | [`mode_11_adversarial_tribunal.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_11_adversarial_tribunal.yaml) | [Paper 009](../papers/symbol_game/009_the_symbol_game_adversarial_dialectics_and_terminal_reality_gates/README.md), [`pilot_00074`](../../../pilots/results/pilot_00074) |
| **12** | `simplicial_triangulation_regge` | Groups | Simplicial complexes, Regge action, and Cayley-Menger | Triangulated 4-manifolds | [`mode_12_simplicial_triangulation_regge.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_12_simplicial_triangulation_regge.yaml) | [Paper 010](../papers/symbol_game/010_the_symbol_game_holonomy_checks_and_model_pilots/README.md), [`pilot_00067`](../../../pilots/results/pilot_00067) |
| **13** | `normal_form_confluent_chase` | Rewrite | Pushing relational states through Church-Rosser rewrite rules | Relational schemas | [`mode_13_normal_form_confluent_chase.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_13_normal_form_confluent_chase.yaml) | [`4_symbol_game_normal_forms`](../4_symbol_game_normal_forms/README.md), [`MIC-NF`](../../014_normal_forms/contracts_normal_forms/nf.fsp.micnf.yaml) |
| **14** | `fail_closed_typed_refusal` | Dialectic | Deliberately submitting hostile inputs to assert exact refusal | Boundary check gates | [`mode_14_fail_closed_typed_refusal.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_14_fail_closed_typed_refusal.yaml) | [Paper 003](../papers/symbol_game/003_the_symbol_game_host_admitted_failure_detectors/README.md), [`pilot_00058`](../../../pilots/results/pilot_00058) |
| **15** | `interactive_tui_repl_board` | Carrier | Direct keyboard terminal gameplay with live ASCII/Unicode | Terminal widget grid | [`mode_15_interactive_tui_repl_board.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_15_interactive_tui_repl_board.yaml) | [`pilot_00070`](../../../pilots/results/pilot_00070), [`interactive_board.py`](interactive_board.py) |
| **16** | `four_e_cognitive_autopoiesis` | Dialectic | Enacted, embodied cognitive moves adjusting to perturbations | Autopoietic state graphs | [`mode_16_four_e_cognitive_autopoiesis.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_16_four_e_cognitive_autopoiesis.yaml) | [Paper 007](../papers/symbol_game/007_the_symbol_game_executable_lessons_and_evidence_boundaries/README.md), [`pilot_00054`](../../../pilots/results/pilot_00054) |
| **17** | `polygraph_confluence_consensus` | Found. | Simultaneous cross-examination by independent persona gates | Consensus scorecards | [`mode_17_polygraph_confluence_consensus.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_17_polygraph_confluence_consensus.yaml) | [`pilot_00068`](../../../pilots/results/pilot_00068), [`judge_audit`](../../../pfp/infrastructure/judge_audit) |
| **18** | `mub6_moduli_variety_play` | Found. | Exploring equiangular lines and complex Hadamard matrices | $\mathbb{C}^6$ ray configurations | [`mode_18_mub6_moduli_variety_play.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_18_mub6_moduli_variety_play.yaml) | [`pilot_00052`](../../../pilots/results/pilot_00052), [`core_mub`](../../../../engine/crates_rs/core_mub) |
| **19** | `genesis_first_cut_marking` | Found. | Primary non-collapsing relational cut creating distinction | Level 0 mark pair $(a,b)$ | [`mode_19_genesis_first_cut_marking.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_19_genesis_first_cut_marking.yaml) | [Paper 000](../papers/symbol_game/000_the_symbol_game_introduction/README.md), [`001_genesis`](../../001_genesis/README.md) |
| **20** | `multi_agent_debate_oversight` | Found. | Dialectical debate where weak verifiers supervise strong models | Cross-examination debate trees | [`mode_20_multi_agent_debate_oversight.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_20_multi_agent_debate_oversight.yaml) | [`epic_debate_helps_weak_to_strong_generalization.md`](../../../../product_planning_office/plans/epics/epic_debate_helps_weak_to_strong_generalization.md) |

---

## 4. Deep Operational Specifications: All Twenty Modes

### Mode 01: Hieroglyphics & Glyph Alphabets (`mode_01`)
- **Concept:** Constraining computation to a pure, minimal discrete alphabet of 8 ideographic primitives: `{A, C, D, E, I, M, P, R}` representing Automorphism, Commutation, Derivation, Extension, Involution, Morphism, Projection, and Retraction.
- **The Move:** The player inputs glyph strings representing DDC operator rewrites over a 1D discrete tape.
- **Contract & Grammar:** [`mode_01_hieroglyphics_glyph_alphabets.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_01_hieroglyphics_glyph_alphabets.yaml) governed by [`mssn.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/mssn.ebnf).
- **Winning Condition:** Successfully completing a target algebraic transition with zero syntax errors and exact preservation of tape boundary markers.
- **Terminal Status:** `syntaxvalid` $\to$ `admissiblestep`.

### Mode 02: Packets & Sealed Envelopes (`mode_02`)
- **Concept:** Tamper-evident, content-addressed communication packets that enforce schema validation and SHA-256 payload integrity across untrusted boundaries.
- **The Move:** Packaging candidate propositions into a standardized JSON/YAML envelope containing payload, nonce, metadata, and deterministic hash.
- **Contract & Grammar:** [`mode_02_packets_sealed_envelopes.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_02_packets_sealed_envelopes.yaml) governed by [`pfp.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/pfp.ebnf).
- **Winning Condition:** Envelope unpacks cleanly, payload schema is validated against fail-closed JSON schema, and payload hash matches outer commitment exactly.
- **Terminal Status:** `envelopeverified`.

### Mode 03: Attention Head & Logit Steering (`mode_03`)
- **Concept:** Forcing transformer token generation into valid grammar states by masking forbidden logit indices during autoregressive decoding.
- **The Move:** Applying grammar-driven logit filters at each decoding step to guarantee that emitted tokens conform to the PFP EBNF state machine.
- **Contract & Grammar:** [`mode_03_attention_head_logit_steering.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_03_attention_head_logit_steering.yaml) governed by [`pfp.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/pfp.ebnf).
- **Winning Condition:** 100% of emitted sequences are parsable by the host compiler on first pass, with zero syntax backtracking needed.
- **Terminal Status:** `parsabledriver`.

### Mode 04: Epistemic Antibody Injections (`mode_04`)
- **Concept:** An epistemic immune system (EIS) that catalogs typed defect patterns and deploys targeted antibody prompts to bind and neutralize known failure modes.
- **The Move:** Injecting specific negative constraints (e.g. anti-hallucination guards, strict boundary checks) when candidate proposals trigger defect detectors.
- **Contract & Grammar:** [`mode_04_epistemic_antibody_injections.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_04_epistemic_antibody_injections.yaml).
- **Winning Condition:** Host-admitted defect pattern is neutralized; candidate proposal successfully clears downstream verification gate without regression.
- **Terminal Status:** `defectneutralized`.

### Mode 05: Skill Injection & Operad Morphisms (`mode_05`)
- **Concept:** Organizing agent capabilities into modular, single-responsibility operad morphisms that compose into deterministic directed acyclic graphs (DAGs).
- **The Move:** Selecting and chaining authorized skill units (e.g. `Receipt -> Diagram`, `Code -> Contract`) to execute a complex verification pipeline.
- **Contract & Grammar:** [`mode_05_skill_injection_operad_morphisms.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_05_skill_injection_operad_morphisms.yaml).
- **Winning Condition:** Every intermediate operad morphism preserves type signatures and outputs conform strictly to the declared output schema.
- **Terminal Status:** `compositionvalid`.

### Mode 06: Chain-of-Thought Scratchpad Boundary Probes (`mode_06`)
- **Concept:** Inspecting the hidden reasoning traces of models to detect ungrounded leaps, hallucinations, or silent assumptions before accepting final conclusions.
- **The Move:** Generating step-by-step reasoning within a protected `<scratchpad>` container and submitting each step to a mechanical transition verifier.
- **Contract & Grammar:** [`mode_06_cot_scratchpad_boundary_probes.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_06_cot_scratchpad_boundary_probes.yaml) governed by [`pfp.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/pfp.ebnf).
- **Winning Condition:** Every intermediate inferential step in the scratchpad is backed by a declared axiom or preceding lemma with zero unstated assumptions.
- **Terminal Status:** `tracecertified`.

### Mode 07: $S(n)$ Permutation & Braid Equivariance (`mode_07`)
- **Concept:** Enforcing physical observable invariance under symmetric group $S(n)$ permutations and braided carrier swap schedules.
- **The Move:** Applying coordinate permutations $\pi \in S(n)$ or topological braids to carrier elements and asserting representation invariance.
- **Contract & Grammar:** [`mode_07_sn_permutation_braid_equivariance.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_07_sn_permutation_braid_equivariance.yaml).
- **Winning Condition:** Even permutations preserve observable values identically, while odd transpositions strictly invert the sign-character register ($\text{sgn}(\pi^*) = -1$).
- **Terminal Status:** `equivariancecertified`.

### Mode 08: Discrete Cochain Involutions & Sign Cancellation (`mode_08`)
- **Concept:** Mitigating the Fermion Sign Problem in discrete quantum Monte Carlo by identifying fixed-point-free involutions $\Xi$ that pair and cancel negative weights.
- **The Move:** Finding an orientation-reversing involution $\Xi$ over configuration space such that $\Xi^2 = \text{id}$ and $\Xi(x) \neq x$.
- **Contract & Grammar:** [`mode_08_discrete_cochain_involutions.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_08_discrete_cochain_involutions.yaml).
- **Winning Condition:** Mechanical verification that $\Xi^2 = \text{id}$, $\Xi(x) \neq x$, $|w(\Xi(x))| = |w(x)|$, and $w(x) + w(\Xi(x)) = 0$ for all configurations in the negative cluster.
- **Terminal Status:** `cancellationcertified`.

### Mode 09: Lean 4 Proof Kernel Elaboration (`mode_09`)
- **Concept:** Grounding mathematical claims in interactive theorem prover proof terms verified by the Lean 4 proof kernel under a minimal axiom whitelist.
- **The Move:** Submitting Lean 4 tactic scripts or term-mode definitions to discharge proof obligations in formal Lean 4 Lake environments.
- **Contract & Grammar:** [`mode_09_lean4_proof_kernel_elaboration.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_09_lean4_proof_kernel_elaboration.yaml).
- **Winning Condition:** Zero unverified axioms (`sorry`), passing `lake build` strictly under the authorized axiom whitelist `{propext, Quot.sound}`.
- **Terminal Status:** `axiomtotalitycertified`.

### Mode 10: Cemetery DAG Mining (`mode_10`)
- **Concept:** Maintaining an append-only directed acyclic graph of historical refuted conjectures and buggy implementations to prevent cyclical regressions.
- **The Move:** Extracting historical failed candidates from the cemetery and executing regression suites to verify that modern policy gates still reject them.
- **Contract & Grammar:** [`mode_10_cemetery_dag_mining.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_10_cemetery_dag_mining.yaml).
- **Winning Condition:** The epistemic immune system recognizes the historical mutant and emits an exact, immutable rejection receipt matching past signatures.
- **Terminal Status:** `regressionprevented`.

### Mode 11: Adversary Adversarial Tribunal & Dialectic Bouts (`mode_11`)
- **Concept:** Interrogation under the source novel panel. Syntax Prefilter tests syntax, Defect Hunter plunges the argument into nocebo despair, Gauge Breaker breaks frame with a 9-dot surprise, and Adversary issues the terminal reality gate.
- **The Move:** The player presents a claim before Apartment 50 and must defend it across a 7-act theatrical adversarial bout.
- **Contract & Grammar:** [`mode_11_adversarial_tribunal.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_11_adversarial_tribunal.yaml).
- **Winning Condition:** Surviving all 7 acts without triggering Scope Guard's scope assassination or Anti Hype's unhedged hype exposure.
- **Terminal Status:** `tribunalsurvived`.

### Mode 12: Simplicial Triangulation & Deficit Geometry (`mode_12`)
- **Concept:** Formulating 4D gravitation on triangulated piecewise-linear manifolds using Regge calculus without continuous coordinate choices.
- **The Move:** Specifying squared edge lengths $s_{ij} = l_{ij}^2$ on 4-simplices and calculating deficit angles $\epsilon_\sigma$ and Regge actions.
- **Contract & Grammar:** [`mode_12_simplicial_triangulation_regge.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_12_simplicial_triangulation_regge.yaml).
- **Winning Condition:** Satisfying all triangle and Cauchy-Schwarz inequalities (positive Cayley-Menger determinants) with exact rational conservation.
- **Terminal Status:** `reggegeometriccertified`.

### Mode 13: Normal Form Confluent Chase (`mode_13`)
- **Concept:** Rewriting relational schemas and mathematical representations through Church-Rosser normal forms (0NF $\to$ 6NF, MIC-NF).
- **The Move:** Applying term rewrite rules to eliminate redundancy, functional dependencies, and non-confluent branching.
- **Contract & Grammar:** [`mode_13_normal_form_confluent_chase.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_13_normal_form_confluent_chase.yaml).
- **Winning Condition:** The system reaches an irreducible, canonical normal form that is provably unique regardless of the rewrite evaluation order.
- **Terminal Status:** `confluencecertified`.

### Mode 14: Fail-Closed Typed Refusal as the Winning Move (`mode_14`)
- **Concept:** In Railway-Oriented Programming (ROP), recognizing when a problem is undefined, unfeasible, or out of scope is a first-class winning outcome.
- **The Move:** Deliberately submitting hostile, malformed, or contradictory inputs to verify that the system refuses cleanly without throwing an unhandled panic.
- **Contract & Grammar:** [`mode_14_fail_closed_typed_refusal.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_14_fail_closed_typed_refusal.yaml) governed by [`pfp.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/pfp.ebnf).
- **Winning Condition:** The governor emits a strictly typed `Err[Refusal]` (e.g. `MALFORMED_PACKET`, `CARRIER_ESCAPE`) while maintaining 100% state immutability.
- **Terminal Status:** `typedrefusalcertified`.

### Mode 15: Interactive TUI / REPL Live Board (`mode_15`)
- **Concept:** Direct human-in-the-loop interaction via a terminal user interface that renders discrete game states and evaluates player moves in real time.
- **The Move:** Navigating cursor cells, selecting carriers, and applying rewrite operators via keyboard commands.
- **Contract & Grammar:** [`mode_15_interactive_tui_repl_board.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_15_interactive_tui_repl_board.yaml).
- **Winning Condition:** Completing the designated level puzzle within move budgets while maintaining zero syntax errors on the live display grid.
- **Terminal Status:** `replboardwon`.

### Mode 16: 4E Cognitive Autopoiesis & Sense-Making (`mode_16`)
- **Concept:** Modeling agents as embodied, embedded, enactive, and extended (4E) autopoietic cognitive systems that preserve boundary integrity under environmental perturbation.
- **The Move:** Responding to external noise or adversarial perturbations by executing self-stabilizing homeostatic state adjustments.
- **Contract & Grammar:** [`mode_16_four_e_cognitive_autopoiesis.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_16_four_e_cognitive_autopoiesis.yaml).
- **Winning Condition:** The agent maintains its organizational closure and internal identity across at least $N$ consecutive disturbance cycles.
- **Terminal Status:** `autopoiesiscertified`.

### Mode 17: Polygraph Confluence & Multi-Examiner Consensus (`mode_17`)
- **Concept:** Cross-examining candidate claims across multiple independent, heterogeneous evaluator personas with zero shared bias.
- **The Move:** Submitting an identical proposition envelope simultaneously to $K$ distinct evaluators and computing the confluence matrix.
- **Contract & Grammar:** [`mode_17_polygraph_confluence_consensus.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_17_polygraph_confluence_consensus.yaml).
- **Winning Condition:** Achieving unanimous consensus across all $K$ evaluators on factual claims while isolating and typing any subjective discrepancies.
- **Terminal Status:** `confluenceratified`.

### Mode 18: MUB(6) Moduli Variety & Orthogonal Basis Play (`mode_18`)
- **Concept:** Exploring the open mathematical problem of Mutually Unbiased Bases in dimension 6 ($\mathbb{C}^6$) using complex Hadamard matrices and equiangular lines.
- **The Move:** Constructing unitary matrices and checking pairwise inner product modulus ($|\langle \psi_i | \phi_j \rangle| = 1/\sqrt{6}$).
- **Contract & Grammar:** [`mode_18_mub6_moduli_variety_play.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_18_mub6_moduli_variety_play.yaml).
- **Winning Condition:** Generating a maximal valid set of orthonormal vectors satisfying mutual unbiasedness within exact rational or certified floating-point tolerances.
- **Terminal Status:** `mubvarietycertified`.

### Mode 19: Genesis First-Cut `<arb>` Marking (`mode_19`)
- **Concept:** The foundational epistemological move: establishing the primary distinction between the unmarked space and a marked state via Spencer-Brown's primary cut.
- **The Move:** Emitting an initial distinction operator `<arb>` that establishes an identity carrier without presupposing background space or numbers.
- **Contract & Grammar:** [`mode_19_genesis_first_cut_marking.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_19_genesis_first_cut_marking.yaml) governed by [`mssn.ebnf`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/grammar/mssn.ebnf).
- **Winning Condition:** Creating a valid distinction pair $(a, b)$ that satisfies the Two Boxed Laws of Genesis without collapsing into trivial identity.
- **Terminal Status:** `genesisdistinctioncertified`.

### Mode 20: Multi-Agent Debate & Weak-to-Strong Oversight (`mode_20`)
- **Concept:** Leveraging dialectical debate between competing models to enable weaker, computationally bounded verifiers to supervise stronger candidate generators.
- **The Move:** Structuring an adversarial debate where Proposer and Opponent alternate turns, exposing logical gaps for a lightweight mechanical judge.
- **Contract & Grammar:** [`mode_20_multi_agent_debate_oversight.yaml`](../../../../ow/pfp/1_symbol_game_versions/symgame_v0.2/modes/mode_20_multi_agent_debate_oversight.yaml).
- **Winning Condition:** The mechanical judge detects every ungrounded premise, rewarding whichever agent preserves claim discipline and adherence to evidence.
- **Terminal Status:** `debateratified`.

---

## 5. Cross-Curriculum Integration Architecture

The twenty play modalities connect the four educational documentation estates into a single unified continuum:

1. [`002_s_n`](../../002_s_n/README.md): Teaches Modality 7 ($S(n)$ symmetry, carrier quotient orbits, transposition parity).
2. [`003_minimal_symbol_system_n_mssn`](../../003_minimal_symbol_system_n_mssn/README.md): Teaches Modality 13 (Normal forms, tower lifts, discrete representation ladders) and supplies the pure grammar for Modality 1 and Modality 19.
3. [`001_genesis`](../../001_genesis/README.md): Teaches Modality 19 (The primary cut `<arb>`, primitive difference, two boxed laws).
4. [`004_oepfp`](../README.md): Unifies all 20 modalities into operational interactive play, live demos, and qualification exams.

---

## 6. Epistemic Claim Hygiene Quad-Summary

In accordance with constitutional governance directives:

1. **What this document supports:**
   - Formal categorization and specification of all 20 operational play modes of the Proposal Fidelity Protocol.
   - Exact mathematical framing of the Symbolic Forcing Thesis and local vs global boundary gates.
   - Clean, verified linkages between educational curricula, YAML mode contracts, and EBNF grammar specifications.
2. **What this document does not support:**
   - It does not claim that LLMs possess general mathematical infallibility.
   - It does not claim that passing a toy discrete solver guarantees universal scalability to NP-complete problems.
   - It does not treat unverified generative output as formal proof.
3. **The narrowest defensible claim:**
   - Constraining candidate generation within a fail-closed symbolic grammar with deterministic mechanical validators enables automated detection and classification of reasoning failures.
4. **The next test needed:**
   - Execute the end-to-end Python harness across all 20 mode YAML contracts against deterministic mock engines and Lean 4 proof elaboration targets.

<!-- source: 08_theory_spine_and_authority_boundary.md -->

# 08. Theory spine and authority boundary

**AuthorityEffect:** None. Certificate and terminal statuses are host routing evidence, not world-truth.

> Provenance: mined from the official archive snapshot (`the symbol game/how_to_play_the_symbol_game.md`) and decomposed here. Product CLI paths in that snapshot are historical (see [11](11_run_modes_and_legacy_cli.md)).

## Spine

The Symbol Game is the finite packet boundary between untrusted generation and Core authority. A model may propose, emit structured material, and emit certificate-shaped material. It is not the certifier.

$$\mathsf{finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}$$

This reads as a design target stated under its declared assumptions. This page does not check it.

## Authority boundary

- The game emits verifier evidence and terminal statuses. It does not mint Core authority.
- A completed run is not automatically a proof. Evidence upgrades are owned by validators, mechanical evaluators, or external proof/empirical oracles.
- It is an audit-grade reasoning workflow, not an entertainment game: candidate claims pass through finite symbolic containers, typed outputs, mechanical checks, and explicit authority ceilings.

## Superseded canon note (historical)

The archive banner named `symbol_game_math_spine.md` as canonical. That reading is **superseded** for programme navigation by `007_the_symbol_game_monograph.md` plus `007_the_symbol_game_proof_ledger.md` (paper 043 / er007). Research terminal: `openobstruction`. Theory closure and implementation authority are separate gates.

## Supports / does not support

- Supports: a shared vocabulary for the authority boundary.
- Does not support: any claim that a given run is correct.
- Next test: [09](09_lp_forcing_trace_worked_example.md), a concrete trace with both checks.

<!-- source: 09_lp_forcing_trace_worked_example.md -->

# 09. LP forcing trace: a worked example

**AuthorityEffect:** None.

## Core idea

The game compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before prose or code is allowed.

Vague request:

```text
build me a primal-dual solver in rust.
```

Symbol game request:

```text
use symbols a-z, 0-9, <, >, =.
declare the carrier.
declare allowed terms.
declare allowed rewrites.
declare the obstruction.
declare the terminal condition.
then derive the operator structure needed for a solver.
```

Code comes after symbolic compression, obstruction detection, operator selection, and validation.

## Trace

```text
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
proof<
use<2*ub1+ub2>
derive<3x+2y<=10>
>
qed<try=opt>
>
```

The model emits a trace in a constrained algebra, so a failure is measurable.

## Two checks

| Check | Question |
|---|---|
| Local | Does `2*ub1+ub2` yield `3x+2y<=10`? |
| Global | Does the derived bound bound the declared objective? Does `try` satisfy every original constraint? Does `qed` match the declared problem? |

Only when both pass is `optimalitycertified` reached. Local validity alone can produce a fragment that does not solve the declared problem. A trace must stay green at the packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

## Statuses

Passing: `syntaxvalid`, `candidatefeasible`, `objectivehitvalid`, `upperboundcertified`, `optimalitycertified`, `localstepvalid`, `globalboundaryvalid`, `admissiblestep`.

Failing: `malformedpacket`, `invalidconstraintreference`, `invalidlinearcombination`, `candidateinfeasible`, `objectivemismatch`, `upperboundgap`, `qedrejected`, `boundaryviolation`, `problemmutation`, `constraintscopeleak`, `protectedskeletonmutation`, `evidencepromotionattempt`.

## Supports / does not support

- Supports: the local/global split as a teaching device.
- Does not support: that the listed statuses are the native host's complete set.

<!-- source: 10_eight_stage_pipeline.md -->

# 10. The current eight-stage pipeline

AuthorityEffect: None. Source inspected 2026-10-12:
[stage definitions](../../../../pfp/domain/stages/stages.py) and
[pipeline execution](../../../../pfp/use_cases/execute_stage_pipeline.py).

The current `run-seed` CLI executes a contiguous prefix of stages 1–8.
`--stages N` means stages 1 through N, not an arbitrary selection or order.

| Stage | Operation | Executor |
| --- | --- | --- |
| 1 | Compression/admission gate | Model |
| 2 | Ideation | Model |
| 3 | Audit | Model |
| 4 | Candidate extraction | Model |
| 5 | Independent evaluation | Host |
| 6 | Adversarial search | Model |
| 7 | Countermodel refinement | Model |
| 8 | Evidence plan | Model |

The model-visible schema includes the selected candidate identity. Stage 5
checks the actual candidate through the seed-specific host verifier. Later
model text cannot supply a missing host PASS. Stage shape, completed turns and
mathematical acceptance are separate observations.

For a zero-call plumbing exercise:

```powershell
python -m pfp.entrypoints.cli.pfp run-seed DEMO_07 --stages 1
```

Without `--model`, stage-shape fixtures are used. They do not manufacture a
mathematical seed witness. An eight-stage live run has seven model calls and one
host evaluation. A prefix ending before stage 5 cannot establish mathematical
acceptance.

Use the [practical walkthrough](13_practical_pfp_and_discovery.md) for a manually
checked witness, a live run and replay. The application accepts a selected stage
count, not an arbitrary stage-order or automatic-loop flag. New orders and
bounded repair loops are extension work through the existing typed ports.

The goal is the fewest operations useful for the task, not eight stages by
policy. Historical V0.0 manuals describe older interfaces; consult the
[historical CLI reference](11_run_modes_and_legacy_cli.md) in that scope.

<!-- source: 11_run_modes_and_legacy_cli.md -->

# 11. Run modes and legacy CLI (historical)

**AuthorityEffect:** None.

> **Historical, not re-executed.** These commands come from the archive snapshot. Paths such as `engine/products/symbol_game` and the `symsys-pipeline` binary may be stale. The live implementation is under `crates/core_symbol_game` and `engine_py/core_symbol_game/`. No command below was run for this page.

## Build

```bash
cd engine/products/symbol_game
cargo build --all-targets --all-features
```

## Proof mode

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "prove lp duality for bounded polyhedra" \
  --encoding full --backend http --yaml-dir yaml/mode_2_proofer
```

Deterministic local testing uses `--backend file --responses-dir runs/test_fixtures`, which expects `stage_1.yaml` through `stage_8.yaml`.

## Operator mode

An operator is not admitted because the LLM proposes it. Admission needs contract validation, mechanical checks, and operator-lattice validation.

```bash
cargo run -j 1 --bin run_operator_tower -- \
  --domain "linear_algebra" --gap "projection operator" --max-iterations 3
```

## Legacy prompt CLI

`symsys-pipeline` is the manual prompt/report path (`generate-prompt --stage N ...`, `parse-response --stage N ...`) and needs `--features legacy-pipeline`.

<!-- source: 12_output_layout_and_troubleshooting.md -->

# 12. Current outputs, troubleshooting and seed to P*

AuthorityEffect: None. Source inspected 2026-10-12:
[seed CLI](../../../../pfp/entrypoints/cli/pfp.py) and
[campaign adapter](../../../../pfp/infrastructure/adapters/pfp_campaign.py).

## Seed-run capture

A live `run-seed` uses a new directory. The numbered model stages retain:

```text
<new-output>/
  config.json
  pricing.json
  budget.sqlite3
  stage_1/                  # likewise other dispatched model stages
    request.json
    reservation.json
    provider_response.json
    receipt.json
    transport_failure.json  # when an attempt fails
```

Stage 5 is a host check, so it is not another provider-stage directory. The
seed CLI prints the pipeline summary and host checks as JSON to stdout. Collate
that output with the existing capture rather than assuming a manifest.yaml or
summary.json is written by every interface. The separate bounded challenge
campaign has its own summary layout.

Replay reads captured configuration, pricing, request, raw reply and evaluation
bindings. It makes zero provider calls. The displayed cost describes the
original capture; it is not new spending. Preserve these bytes for replay, and
apply new learning to guidance/code rather than rewriting a historical run.

## Troubleshooting

| Observation | Action |
| --- | --- |
| `PREPARED_ONLY` | The seed was assembled, not executed. Supply a witness or explicitly run a model. |
| Completed prefix before stage 5 | Treat it as stage execution, not mathematical acceptance. |
| Host rejection | Inspect the actual candidate and failure reasons. A model's PASS claim is insufficient. |
| Missing mode inputs or mode 3/6/15 hook | Supply the supported mode contract or record unavailability; this is not mathematical disproof. |
| `REPLAY_SEED_MISMATCH` / `REPLAY_BINDING_MISMATCH` | Use the original capture and matching inputs; do not rewrite digests or captured bytes. |
| Existing output directory | Choose a new live directory; use `--replay` to inspect the existing one. |
| Pricing-profile refusal or HTTP 429 | Retain the diagnostic and stop this attempt. There is no implicit fallback. |
| Unknown transport outcome or missing billing | Preserve the unresolved reservation. Unknown cost is not zero. |
| Missing native/Lean/source context | Report the prerequisite as unavailable; do not substitute a synthetic witness or fabricated acceptance. |

The [practical guide](13_practical_pfp_and_discovery.md) contains the commands;
[types and lessons](../docs/16_current_types_and_learnings.md) explains the
interfaces and applied repairs. Do not tune a pilot indefinitely: collate the
bounded result, remaining error and useful lesson, then move on.

## Seed to P*

`build_seed_requests` preserves the catalog seed inside the existing SPK-001
prompt template without a provider call:

```powershell
python -m pfp.infrastructure.pilot_runner --seed-id DEMO_07
```

The [template](../../../../pfp/infrastructure/yaml/prompts/prompt_template.yaml)
and [seed catalog](../../../pilots/matrix/seeds.yaml) are the current sources.
`PromptTemplate`, `PromptPacket` and `PfpStagePromptInput` provide the existing
programmatic contracts for variable prompt/response experiments. The seed CLI
does not expose a `--template` flag. Assembly alone does not demonstrate an
improvement in model output.

<!-- source: 13_practical_pfp_and_discovery.md -->

---
documentation_contract: symbol-game-documentation/v1
title: "Practical PFP: run, replay, extend and discover"
kind: runbook
audience: [players, engineers, coding-agents]
status: active
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - pfp/entrypoints/cli/pfp.py
  - pfp/infrastructure/demo_runners/seed_checks.py
  - pfp/infrastructure/adapters/pfp_campaign.py
source_revision: 45ba3a7dc032631d6697904cb73e20762b56353c
last_verified: 2026-10-12
---

# Practical PFP: run, replay, extend and discover

PFP starts with a task, a prompt/response contract and a way to check the
candidate. Use the simplest procedure that helps with that task. A model or a
person proposes; a host checker evaluates the declared property. If the check
exposes a repairable obstruction, use it to guide a bounded next attempt.

The primary goal is a useful, affordable, repeatable procedure with an explanation
of how and why to use it. The secondary goal is discovering LLM/system failures
and turning useful observations into antibodies, patterns, templates or code.
PFP remains work in progress. Its engineering needs follow from practical use.
There is no fixed pilot grid or required number of trials.

## Play without buying a model call

From the repository root, validate the retained seeds or prepare one prompt:

```powershell
python -m pfp.infrastructure.pilot_runner --check-seeds
python -m pfp.infrastructure.pilot_runner --seed-id DEMO_07
```

Preparation preserves the seed bytes under the existing prompt template. Its
`PREPARED_ONLY` result means zero provider calls, not a solved task. There are
74 retained seeds; choose one for a reason rather than running the whole catalog.

You can also author a witness yourself, or ask the current IDE assistant to
produce one, then submit it to the same checker. No IDE-backend flag is needed
for this caller-supplied route. This worked example solves the declared two-edge
problem, with fixed gauge `potential[0] = 0`:

```powershell
@'
{
  "potential": [0, 2, -1],
  "d0": [[-1, 1, 0], [0, -1, 1]],
  "original": [2, -3],
  "residual": [0, 0]
}
'@ | Set-Content -LiteralPath ./demo07-candidate.json -Encoding ascii
python -m pfp.entrypoints.cli.pfp check-seed DEMO_07 ./demo07-candidate.json
```

The checker recomputes `original - d0 * potential` using exact arithmetic.
The result is `[0, 0]`; `passed: true` and CLI exit 0 concern this witness and
this task only. The example is a published worked solution for a human reader,
not a hidden answer to include in an efficacy experiment's model prompt.

For a rejection exercise, change the final potential from `-1` to `0` while
keeping the claimed residual `[0, 0]`. The same command must reject that witness
with exit 2. This checks a real failure rather than counting another cosmetic
prompt variation as a new trial.

## Play with OpenRouter and replay the result

The shared application owner is `pfp`; its entrypoints include
`pfp`, `symbol-game` and `level-engine`. This example uses the model from the
recorded bounded run; availability and pricing are checked again at dispatch.
Use existing provider credentials and a new output directory:

```powershell
python -m pfp.entrypoints.cli.pfp run-seed DEMO_07 --stages 8 --modes 2 --model qwen/qwen3.8-flash --timeout 180 --output ./pfp-demo07-new
python -m pfp.entrypoints.cli.pfp run-seed DEMO_07 --replay ./pfp-demo07-new
```

The current seed CLI runs a contiguous prefix of stages 1–8. Stage 5 is the
independent host evaluation; stages 1–4 and 6–8 are model turns. An eight-stage
run therefore makes seven calls. A prefix before stage 5 cannot establish
mathematical acceptance. Eight stages are an available implementation, not a
requirement for every future task.

Replay uses the recorded configuration, seed, prompts, pricing and raw replies.
It makes zero new provider calls. A changed seed, prompt or captured reply can
invalidate the binding; do not edit an old run to make it pass. Fresh model
calls may produce different candidates even when replay is repeatable.

The current run cap is 50,000 microusd (USD 0.05), not a quoted run price.
Unknown billing stays unresolved. A model's `:free` suffix is not accounting
evidence. Do not use an existing output directory or combine `--replay` with
`--model`/`--output`.

## Choose a way to play for a specific question

| Route | How to use it | What it can establish |
| --- | --- | --- |
| Human or IDE witness | Author the seed-specific JSON and call `check-seed`. | The candidate satisfies or fails the supplied finite check. |
| Live proposal | Select one seed and bounded stage prefix with `run-seed`. | The actual model response and host outcome at the selected cost. |
| Replay | Recheck an existing capture with `--replay`. | Reproducibility of that captured result without another model call. |
| Counterexample hunt | Alter one relevant witness field or probe a suspected boundary. | A concrete failure, refusal or missing capability worth investigating. |
| Representation experiment | Supply mode 1's declared glyph input via `--mode-inputs`. | Roundtrip/allowed-alphabet behavior at the supported levels, not general semantic equivalence. |
| Prompt guard experiment | Supply mode 4's prompt, anti-op and harmful/benign controls. | The existing procedural detector's behavior on those payloads. |
| Composition experiment | Supply mode 5's typed contracts, instruction bytes and bindings. | The declared finite, typed instruction composition check. |
| Template or order experiment | Use the existing Python assembly/stage ports for a named change. | Only the comparison actually checked; arbitrary ordering is not a seed CLI option. |

Modes 2 and 14 have direct pipeline support. Other executable modes require
explicit inputs; modes 3, 6 and 15 require hooks that are currently unavailable.
See the [type and capability reference](../docs/16_current_types_and_learnings.md)
before selecting a mode. A missing tool or input is not a mathematical defect.

Hieroglyphic rewrites, variable prompt/response templates, new stages, loops and
orders of operations are extension directions. The current CLI has no
`--template`, arbitrary stage-order or automatic repair-loop option. Use the
existing programmatic contracts when adding an extension; do not imply that a
catalog name means the behavior already exists.

## Turn discovery into learning

Choose one question, such as whether a prompt can make the model claim success
without a witness, transplant another candidate's identity, or mistake missing
tooling for disproof. Bound the calls and cost. An unexpected result can motivate
another small experiment; no exhaustive matrix is required.

Keep the input and actual failure needed to reproduce the observation. Identify
its cause, correction, applicability and exceptions. Then update an existing
typed rule, helpful pattern, anti-pattern, prompt-attached antibody or code path.
An antibody needs a tangible prompt/operation attachment, the triggering failure,
and a benign control. A newly generated antibody remains a candidate until its
applicable admission checks are met.

For improvement claims, compare the same task/checker with a plain baseline and
report any extra turns and cost. Discovery can produce a valuable counterexample
without establishing how common it is or that the repair improves every task.

Collate the question, configuration, actual output, checked decision, calls,
cost, remaining error and applied lesson in the existing summary. Move on once
the bounded question is answered; avoid indefinite tuning and duplicate reports.

## What the bounded run taught us

The recorded DEMO_07 / mode 2 / stages 1–8 run reached `Verified`, with seven
provider calls and reported cost USD 0.006544. Offline replay reproduced the
result with zero calls. Changing a stage-4 raw reply was refused with zero calls.
Earlier attempts exposed candidate-identity mismatch, pricing-profile refusals
and transport ambiguity. Prompt/schema identity and safe transport diagnostics
were repaired; unknown billing was retained as unknown.

These are the recorded results in the
[consolidation handoff](../../../pfp/documentation/pfp_consolidation_plan.md#bounded-implementation-handoff--2026-10-12),
not new live trials performed for this page. Successful-run cost is not total
campaign spending. They demonstrate one working path, not universal reasoning
improvement or a clean repository-wide suite.

## Ordinary Adversary work uses a smaller profile

An ordinary artifact, review or digestion lesson uses one task-bound response
envelope through the same Adversary backend. It does not need eight mathematical
stages. Start in the current IDE:

```text
/adversary create a short guide, review it and apply one supported lesson
/adversary-digests path/to/old-material
```

The skill reads the shared `pfp_turn` brief and submits the actual response with
`teamwork submit --raw-reply`. Python can drive the same prepare/submit handoff,
or explicitly choose an OpenRouter text-artifact bout. Follow the
[exact commands and replay example](../../../pfp/documentation/pfp_task_turn.md#shared-adversary-use).
IDE cost is unavailable. Model text cannot execute commands or install guidance.

The bounded compatibility question was whether the ordinary role profile could
produce and review an artifact while retaining truthful accounting and checking:

| Observation | Actual outcome | Limit |
| --- | --- | --- |
| Initial GPT-OSS attempt with inherited reasoning-disable policy | HTTP400; one send, 337 microUSD reservation held, actual cost/tokens unknown | The error body had already been discarded; its precise cause is unverified. |
| Minimal role requirements with GPT-4o-mini | Completed build/review: two calls, 2,009 input/286 output tokens, $0.00047295 reported cost | Different model/configuration; this is compatibility discovery, not a controlled efficacy comparison. |
| Replay of both captured replies | Zero sends; original raw/task/candidate/checker bindings retained | Stale or tampered bindings require a fresh check. |
| Schema-valid finite wrong answer and whitespace-only role text | Independently rejected / refused respectively; ordinary prose admitted | Finite/shape controls do not prove unrestricted task correctness. |

Applied structure lives in the existing code: ordinary-role pricing checks only
required model capabilities, mathematical campaign defaults remain stricter,
typed role fields reject blank text, and HTTP error custody retains bounded bytes
for future diagnosis. This answered a practical obstruction without a pilot grid,
new framework or claim that more stages universally improve reasoning.

The final release bout used the same smaller role profile to produce exactly:

> Unknown provider cost remains unknown; stop before another dispatch until reconciled.

It completed build/review in two calls: 2,016 input and 247 output tokens,
$0.0004506 reported cost, 452 microUSD settled after per-call rounding. Host
readback confirmed the sentence; both reply/wire hashes matched and offline
replay made zero calls. Changing a task, input or checker binding or raw bytes
was refused. The run ID is `03dcffcefb0145008ee9ec12a32cd38f`; both model replies
remain UNVERIFIED. Across this release work there were five actual attempts:
four successful calls reported $0.00092355 in total, plus the earlier failed
attempt whose actual cost remains unknown. No complete total bill is claimed.

Use `python -m adversary.entrypoints.cli`, as shown in the linked guide;
`python -m adversary` has no package entrypoint. The next useful trial
should answer a new task or failure question, not increase a pilot count.

## Choose the checker separately from the prompt

The practical closeout adds two opt-in finite consumers to the same PFP owner.
`FiniteLevelEngineConsumer.judge` plugs into the existing task checking port for
`edge_endpoints`; the host fixes protected pairs before seeing the answer.
Changing candidate bytes invalidates its prepared binding. Fixture replay keeps
its literal RESEARCH_FIXTURE_REPLAY grade, even when the actual candidate fails.

For code changes, `pfp code-change-check-source-bound` binds a patch to selected
source bytes and a host-pinned native executable. It checks finite syntax,
ownership and protected-path restrictions. It does not establish that the patch
applies, fixes the task or has semantic correctness. Saved evidence is not a new
checker authorization. See the [commands and current limits](../../../pfp/documentation/pfp_epic_closeout.md#use-the-finite-consumers).

The 2026-10-12 shared Adversary bout completed build/review/learning in three actual
calls, with 3,833 input/575 output tokens and $0.00091995 reported cost. All three
actual PFP replies replayed offline; changed task/input/checker/raw-byte controls
refused. The remote learning turn proposed guidance only. Applying a lesson still
requires the current host to edit its existing owner and recheck the task.
This is a repeatability observation, not a comparison establishing PFP efficacy.

<!-- source: the_symbol_game_story.md -->

# The Symbol Game

**AuthorityEffect:** None. This is a story of the rules in this folder. A scene that ends well is not a proof, and a receipt here is not a claim about the world.

There are two seats and one board.

You sit in the first seat. You may talk as much as you like. You may invent a number, a packet, a next sentence, a reason that sounds finished. Nothing you say becomes true by being said.

The other seat is the host. The host does not invent. It keeps the list of marks, the edges, the alphabet, and the rule you both wrote down before the first move. It recomputes. If your sentence and its recomputation disagree, the sentence loses.

That split is the whole game. Everything else is a way of making the split hard to cheat.

## The first marks

Suppose the carrier is only `a` and `b`. The goal, written before anyone plays, is that `a` separates `b`. No mark may separate itself. No third name may walk in late.

You try four packets.

`a` separates `b`. The host says the declared check passes.

`a` separates `a`. Refused. A thing does not stand across from itself under this rule.

`a` separates `c`. Refused. `c` was never on the board. Smuggling a new endpoint is not a clever move. It is a different game, and this one will not play it.

`b` separates `a`. The marks are legal and the direction is wrong. The goal was not “some separation.” It was this one.

A pass means that one rule, on that carrier, held. It does not promote you to a later stage, and it does not license a larger system because the small one behaved.

## The triangle that will not be talked flat

Now the board is a triangle. Vertices `0`, `1`, `2`. Directed edges `0 → 1 → 2 → 0`. Someone has written step heights on the edges: `2`, `1`, and `3`.

Walk around. `2 + 1 + 3 = 6`. You return to where you started six units higher than the path allows. The teaching notes call that circulation. On this triangle it begins at 6.

You might try to fix it by raising and lowering the corners, the way you smooth a wrinkled cloth by lifting one corner. The host has already closed that door. Around a loop, corner-to-corner differences cancel. You can redecorate the vertices all day. The walk still comes back `6` high. The notes are blunt about this: those edits are not vertex gauge moves, and gauge moves cannot kill a closed circulation.

So the legal edit is elsewhere. You propose a new report for the last edge.

Try `-1`. The walk is `2 + 1 + (-1) = 2`. Smaller. The host accepts the cut because the absolute circulation strictly fell, from 6 to 2.

Try `7`. The walk grows. The host refuses and leaves the board as it was. A confident “accepted” on your slip does not outvote the sum.

Try `-3`. The walk is `2 + 1 + (-3) = 0`. You ask for verification. The host checks zero circulation on this triangle and seals that fact. It does not certify your other annotations. `ASSERT`, in the teaching game, only writes a note in the margin. The note can be present and still unproved.

If you panic, `RETRACT` puts the board back at a checkpoint you saved. The fuel you spent is not returned. The history is not erased. The game remembers the bad attempt.

The teaching runtime’s old field name `defect_phi1` means this triangle’s circulation. It is not the native host’s Phi1, and a zero here is not a certificate for every property of every graph.

## Three houses, one argument

The game did not start as a triangle. It moved house three times, each time because the previous house could be fooled in a particular way.

In the first house, May 2026, you did not talk about a graph. You handed over a tiny linear program in brackets:

`lp<max<3x + 2y> st<2x + y <= 10, x + 2y <= 8> vars<x >= 0, y >= 0>>`

You proposed a primal point and a dual vector. The host computed a gap over the rationals: primal value minus dual value. Gap zero was the only way to be admitted. Models learned to offer numbers that looked like zero, or slack that had never been pinned down. A continuous shrug is not a combinatorial answer. The house was too smooth.

In the second house the game became a sequence of sealed packets. Seed, then expand the symbols, then audit whether ambiguity actually fell, then let an adversary kick the candidate, then either emit a receipt or write the next prompt. Canonical JSON, then SHA-256. Whitespace and key order stopped being a way to pretend two packets were different, or the same. The failure this house could not break was a frustrated loop: a run that paced the same corridor and called the pacing progress.

The third house, the one these notes call the current standard, puts a discrete governor between you and the board. You still explore. You still suggest. The host owns the carrier, reads the cochain, finds the stubborn cycles, and demands strict descent of an integer L1 defect. A spanning tree can absorb the part of the report that is only a choice of heights. What remains on the chords is the part you cannot launder by cancelling terms in prose. The notes name that trick cancellation laundering. The governor’s answer is to make the cancellation visible as a number that refuses to die.

## The only four verbs

Whatever story you tell, the turn itself has to be one of four words.

`ASSERT` adds a declared relation if it does not contradict the invariants already pinned. It does not change the circulation.

`CUT` may replace edge values only when the defect strictly decreases. Equal is not good enough. Larger is a refusal. The picture in the folder is a staircase: every accepted cut is a step down, and a step up is rolled back.

`VERIFY` is the door out. In the teaching triangle it opens when circulation is zero. In the fuller board notes it is the terminal check that the registered defect is zero. Passing it ends the play. It does not reach backward and bless the speeches you made on the way.

`RETRACT` is how you admit a mess without deleting it. State returns to the checkpoint. The ledger keeps the proposal, the refusal, and the fact that you spent a turn.

Before any of those words is heard, the bytes pass a fence. A character that was not in the pinned alphabet, a hidden space, a vertex that was not on the carrier, a packet that is not the canonical shape: refused at the door, with a named reason. The host never “basically understands” what you meant.

The board the advanced notes write down is a 5-tuple: carrier, active edge values, defect register, append-only history, and the invariants, including how much fuel you have left. When the fuel is gone and the check has not passed, the honest ending is an unresolved stop, not a victory speech with the last draft pasted in.

## What you are holding when it ends

If it ends cleanly you hold a receipt: the proposal, the rule, and the host’s recomputation, bound so that changing one field breaks the digest. That is a record of a local game. The theory note in this folder says the quiet part without decoration. The game emits evidence and terminal statuses. It does not mint authority. A completed run is not automatically a proof. Someone else, a validator or a mechanical checker or an external oracle, would still have to upgrade the evidence, and that upgrade is a different gate.

You can play this many ways. Repair a packet. Teach the triangle. Compare two bounded strategies. Read a refusal until you can say which gate fired. None of those routes is the game forgetting the two seats.

You propose. The host counts. The loop either comes home level, or it does not, and the paper says which.

## The ladder of one hundred and one specifications

The `levels` folder is a catalogue, not a second game and not a list of programs. It specifies 101 boards, numbered 0 through 100, plus one finite-QM certificate walkthrough that has no stage number. Six workflow stages, eleven public runtime stages, and these 101 specifications are three different counts. The same name “Symbol Game” has also been used for two objects: the Proposal Fidelity Protocol, which is the verifier harness, and the mathematical game on a declared carrier. This ladder is the curriculum of specifications for that meeting.

Rechecked at `c419cc6beb` on 2026-10-20 and again at `305b9690f9` on 2026-10-22: the named evaluator modules were not found in `engine`, `pfp`, or `lean4`. A `REFEREE:` line is a specified outcome, not a recorded run. Digests written as `blake3:…` are placeholders. The packet sealer in these files is `core-canonical-v1` (NFC, a marker, a bare SHA-256), not RFC 8785. The eight terminal names that match `CodaTerminal` are `ExactRepair`, `StabilizedSurvivor`, `OpenObstruction`, `OracleNeeded`, `LiftLicenseNeeded`, `Refused`, `Invalid`, and `InfrastructureFailure`. Levels 60–79 also write `CertifiedReceipt` and `Halted`, which are not members of that enum. Arithmetic below is exact only where the numbers are shown. Fuel is a turn budget. Running out without a check is `OpenObstruction`.

Every row uses the same 5-tuple and the same two seats. What changes is the carrier, the permitted verbs, the fuel, the refusal, and the defect the missing evaluator was supposed to own.

Do this sum before the table. Corners `0,1,2,3`. Edges `01,12,23,03` valued `2, -3, 5, 7`. The path `2 + (-3) + 5 = 4`. The direct edge says `7`. Leftover `7 - 4 = 3`. Heights `0, 2, -1, 4` reproduce `2, -3, 5, 4`, so the residual list is `0, 0, 0, 3` and the absolute sum is `3`. Weights `-1, -1, -1, 0` do not balance: vertex 0 is left at `+1` and vertex 3 at `-1`, so that pairing is not a proof that 3 is optimal.

On level 02 the corrected worked cochain is `c = (2, -1, 0)` around a face-free 3-cycle. A potential removes `(1, -1, 0)` and leaves `(1, 0, 0)`, so `Phi1 ≤ 1`. The dual `(1, 1, 1)` pairs with `c` to give `1`, so `Phi1 ≥ 1`. Thus `Phi1 = 1`. The cycle sum is `1`, not `0`. That disposition is `StabilizedSurvivor` when `Gamma2 = 0`, not `ExactRepair`.

**Base Tower, 00–21.** Paper 043’s core, from a void wire to a 4-simplex.

- 00. Void wire `⟨⟩`, fewer than 2 marks. Only `<>`. Fuel 1. Moves `ASSERT, RETRACT`. Error `ERR_EMPTY_CARRIER`. `SubstrateModule`. Ground inertia: no freedom yet.
- 01. Directed cut on vertices `{0,1}` with the single edge `(0,1)`. Automorphisms are only the identity. Fuel 3. `ASSERT, CUT`. `ERR_BINARY_CUT_MALFORMED`. `RigidityModule`.
- 02. A cochain complex `C0 → C1 → C2`. Fuel 5. `ASSERT, CUT, VERIFY`. `ERR_BOUNDARY_DEFECT`. `CochainResidualModule`. Check `d1 d0 = 0`, then `Phi1` on the quotient and `Gamma2` on cycles. See the numbers above.
- 03. Oriented triangles with rational incidence. Fuel 5. `ASSERT, CUT, VERIFY`. `ERR_DUALITY_BOUND_VIOLATION`. `ConvexOptimizationModule`. Weak duality over `Q`: feasible `cᵀx ≤ bᵀy`.
- 04. Presheaves `Hom(Δ*, X)` on a context category. Fuel 6. `ASSERT, CUT, VERIFY`. `ERR_CONTEXT_INCONGRUENT`. `PresheafModule`. A syntactic quotient need not preserve what an observer can tell apart.
- 05. Simplices with squared lengths in the positive rationals. Fuel 6. `ASSERT, CUT, VERIFY`. `ERR_CAYLEY_MENGER_METRIC_VIOLATION`. `ReggeMetricModule`. Cayley–Menger positivity and hinge deficits.
- 06. Retraction pairs `(u_N, d_N)` and a survivor spectrum `s_n`. Fuel 8. `ASSERT, CUT, RETRACT`. `ERR_RETRACTION_DEFECT`. `SurvivorZetaModule`. Formal series `ζ_surv(s) = Σ s_n n⁻ˢ`, declared, not summed here.
- 07. De Bruijn graphs `B(2, k)` and periodic shifts. Fuel 8. `ASSERT, VERIFY, RETRACT`. `ERR_AUDIT_CONDITION_FAILED`. `ExtensionAuditModule`. Twelve extension conditions, audited one by one.
- 08. An adjunction `F ⊣ U` and 16 frozen packet families. Fuel 10. All four moves. `ERR_TRIANGLE_IDENTITY_VIOLATION`. `AdjunctionModule`. Unit `η` and counit `ε` must satisfy the triangle identities.
- 09. A dagger category. Fuel 8. `ASSERT, VERIFY, RETRACT`. `ERR_DAGGER_ASYMMETRY`. `InvolutionModule`. `f†† = f` on the symmetric subcarrier.
- 10. Laplacian spectrum and a Cheeger bound, used only as a probe. Fuel 6. `ASSERT, VERIFY`. `ERR_SPECTRAL_LEAKAGE`. `SpectralDiagnosticModule`. Eigenvalues do not become states.
- 11. An abstract rewriting system on 2-cells and 3-polygraphs. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_CRITICAL_PEAK_NOT_JOINABLE`. `RewriteModule`. A declared peak joins at a witness `w`. That is not global confluence.
- 12. A deterministic dataflow automaton and frozen observer profiles. Fuel 8. `ASSERT, VERIFY`. `ERR_OBSERVER_INADEQUATE`. `ObserverReplayModule`. Replay the event record and compare digests.
- 13. Quantifier ladders `Σ_k`, `Π_k`, with a fuel fence. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_CYCLE_DETECTED`. `BoundedLadderModule`. Finite fuel. No Turing-completeness claim.
- 14. Polarity-partitioned syntax, bounded quantifier depth. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_POLARITY_MISMATCH`. `GrammarPolarityModule`. Positive and negative witnesses stay on separate branches.
- 15. A red/blue/green partition and a master governor. Fuel 10. All four moves. `ERR_UNVERIFIED_PROMOTION`. `AuthorityModule`. Four premises. No promotion across a colour without a check.
- 16. Ind-completion of finite presentations. Fuel 8. `ASSERT, VERIFY`. `ERR_COLIMIT_INCOHERENCE`. `CategoryLimitsModule`. An infinite system is a filtered colimit, not a leap to a continuum.
- 17. One dialect per lift, with a checksum. Fuel 8. `ASSERT, VERIFY`. `ERR_DIALECT_CHECKSUM_MISMATCH`. `DialectAuditModule`. Stage `n` may not run the syntax reserved for stage `n+1`.
- 18. Combinatorial Hodge over `Q`, `Δ = dδ + δd`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_HODGE_RESIDUAL_NONZERO`. `CochainResidualModule`. Split `C¹ = im(d0) ⊕ H¹ ⊕ im(δ1)`.
- 19. Ihara zeta `Z_G(u)` and a Ramanujan bound, quarantined. Fuel 8. `ASSERT, VERIFY`. `ERR_ZETA_POLE_POLLUTION`. `SpectralDiagnosticModule`. Poles stay diagnostic.
- 20. A self-referential cochain loop. Fuel 10. All four moves. `ERR_AUTOPOIETIC_LOOP`. `AutopoieticLoopModule`. Ungrounded self-certification trips a Gödel break. It does not certify itself.
- 21. A 4-simplex: 10 edge lengths, triangle hinges. Fuel 12. `ASSERT, CUT, VERIFY`. `ERR_BIANCHI_HOLONOMY_DEFECT`. `ReggeGeometryModule`. Gram determinants, deficit intervals, and a discrete product of rotations equal to the identity only when the check says so.

**Epoch I, 22–31.** Dependent contexts, sheaves, and homotopy, still as specifications.

- 22. A Grothendieck fibration `p: E → B`. Fuel 10. `ASSERT, CUT, VERIFY`. `REFUSED_FIBER_MISMATCH`. `CategoryLimitsModule`. Cartesian lifts and a cleavage.
- 23. A presheaf on a site, with sieves. Fuel 10. `ASSERT, CUT, VERIFY`. `REFUSED_OVERLAP_CONFLICT`. `CategoryLimitsModule`. Matching sections amalgamate uniquely, or they do not.
- 24. An elementary topos with classifier `Ω` and `true: 1 → Ω`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_SUBOBJECT_MONO_DEFECT`. `CategoryLimitsModule`. A mono is classified by a characteristic arrow.
- 25. A category with weak equivalences `W`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_WEAK_EQUIVALENCE_DEFECT`. `LocalizationModule`. Invert `W` formally. Check the Ore condition. Roofs compose, or the fraction is refused.
- 26. A coloured operad. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_OPERATION_ARITY_DEFECT`. `OperadModule`. Operations `P(c1,…,ck; c)`, partial composition `∘_i`, associativity.
- 27. A monoidal bicategory and Mac Lane’s pentagon. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_ASSOCIATOR_CELL_DEFECT`. `HigherCoherenceModule`. The associator `α` has to close the 5-cycle.
- 28. A homotopy equivalence `f: A ≃ B`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_EQUIVALENCE_WITNESS_DEFECT`. `HomotopyTypeModule`. Quasi-inverse, homotopies, half-adjoint coherence.
- 29. A projective resolution `P• → M → 0` over `Z`, and `Ext^n`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_RESOLUTION_COMPLEX_DEFECT`. `DerivedFunctorModule`. Exactness of that resolution is the check.
- 30. Pages `E_r^{p,q}` and differentials `d_r`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_FILTRATION_DEFECT`. `SpectralSequenceModule`. `d_r ∘ d_r = 0`, and the next page is the homology of this one.
- 31. Steenrod squares `Sq^k` on `F2` cohomology. Fuel 8. `ASSERT, VERIFY`. `ERR_OPERATION_DEGREE_DEFECT`. `CohomologyOperationsModule`. Degree, instability, Adem relations, as specified.

**Epoch II, 32–40.** Coarse grain, flow, information, chance, cause, and games.

- 32. Lattice spins `S_L` and a block map `B: S_L → S_{L/b}`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_BLOCK_MAP_DEFECT`. `StatisticalPhysicsModule`. Majority or decimation, and the microstates you threw away are counted.
- 33. Couplings `K` and one RG step `K' = R_b(K)`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_SCALE_PARAMETER_DEFECT`. `StatisticalPhysicsModule`. A fixed point is a residual of that map, not a metaphor.
- 34. A family `{P_θ}` and a Fisher matrix `g_ij` in rationals, with interval enclosures for relative entropy. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_PARAMETRIC_FAMILY_DEFECT`. `InformationGeometryModule`.
- 35. A row-stochastic `P` and a measure `π` with `π P = π`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_STOCHASTIC_KERNEL_DEFECT`. `MarkovKernelModule`. Primitivity and aperiodicity are separate checks.
- 36. Prior `P(H)`, likelihood `P(E|H)`, posterior `P(H|E) = P(E|H)P(H)/P(E)` in rationals. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_LIKELIHOOD_DEFECT`. `BayesianUpdateModule`. Zero evidence is a typed refusal.
- 37. A causal DAG, `do(X=x)`, the mutilated graph, and a backdoor formula. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_STRUCTURAL_EQUATION_DEFECT`. `CausalInferenceModule`. The graph must be acyclic.
- 38. Exogenous `U` and a twin graph. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_EXOGENOUS_CONTEXT_DEFECT`. `CausalLogicModule`. Abduction, action, prediction, in that order.
- 39. A bimatrix `(A, B)` and a rational mixed profile `(p, q)`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_STRATEGY_MAP_DEFECT`. `GameTheoryModule`. Strict dominance can be deleted. A Nash certificate is for that matrix.
- 40. A finite zero-sum matrix and a rational minimax gap. Fuel 8. `ASSERT, VERIFY`. `ERR_BEST_RESPONSE_DEFECT`. `GameTheoryModule`. Gap zero is the certificate. A best response that is not one fails.

**Epoch III, 41–46.** Resources that cannot be copied, sessions, effects, refinements, and a kernel.

- 41. Linear logic with `⊗` and `⅋`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_RESOURCE_TOKEN_DEFECT`. `LinearLogicModule`. No cloning and no silent erasure of a token.
- 42. A global choreography `G` projected to an endpoint `S_p`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_SEND_STATE_DEFECT`. `SessionProtocolModule`. Duality is what keeps the session from deadlocking, when the projection matches.
- 43. An effect row `⟨e1,…,ek | ρ⟩` and a capability token. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_EFFECT_ROW_DEFECT`. `EffectSystemModule`. A handler may run only inside its fence.
- 44. A refinement `{v: T | Φ(v)}` with a decidable verification condition. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_PREDICATE_REFINEMENT_DEFECT`. `RefinementContractModule`. Precondition, postcondition, then the solver condition. Undecidable `Φ` is outside this row.
- 45. An LCF theorem type `thm`, built only by the primitive rules whose digest was declared. Fuel 10. `ASSERT, VERIFY`. `ERR_PROOF_TERM_DEFECT`. `ProofKernelModule`. Replay the rule. Do not trust the narrator.
- 46. A self-evaluator behind a well-founded rank and a Kleene fence. Fuel 10. All four moves. `ERR_SELF_DESCRIPTION_DEFECT`. `AutopoieticLoopModule`. Descent is finite and indexed. The fence is the termination claim.

**Epoch IV, 47–60.** Finite quantum bookkeeping over declared exact scalars.

- 47. The field `Q(i)`. Fuel 8. `ASSERT, VERIFY`. `ERR_RATIONAL_PAIR_DEFECT`. `QuantumFoundationsModule`. Conjugation and an exact rational modulus squared.
- 48. A vector in `Q(i)^d` with `⟨ψ|ψ⟩ = 1`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_STATE_VECTOR_DEFECT`. `QuantumFoundationsModule`.
- 49. A qubit in `Q(i)^2`, `ρ = 1/2 (I + r·σ)`, Bloch `r` in `Q^3`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SPIN_BASIS_DEFECT`. `QuantumFoundationsModule`.
- 50. `{I, σx, σy, σz}` over `Q(i)`. Each squares to `I`. `[σj, σk] = 2i ε_jkl σl`. Fuel 8. `ASSERT, VERIFY`. `ERR_PAULI_MATRIX_DEFECT`. `QuantumFoundationsModule`.
- 51. Projectors `{Pk}` with `Σ Pk = I` and rational Born weights `pk`. Fuel 8. `ASSERT, VERIFY`. `ERR_PROJECTOR_FAMILY_DEFECT`. `QuantumFoundationsModule`. Branches stay unnormalized until the weight is applied.
- 52. An ordered pair of measurements `(A, B)`. `P(a,b) = ||Pb Pa ψ||^2`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_MEASUREMENT_ORDER_DEFECT`. `QuantumFoundationsModule`. Order can matter. Say which order.
- 53. `HA ⊗ HB` over `Q(i)`, Kronecker product, dimensions `dA`, `dB`, basis order declared. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_FACTOR_BASIS_DEFECT`. `QuantumFoundationsModule`.
- 54. Schmidt rank over `Q(i, √2)`. Rank greater than 1, a normalized Bell state, a Hermitian witness `W` that separates that state from the separable set. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_SCHMIDT_RANK_DEFECT`. `QuantumFoundationsModule`.
- 55. Tables `P(a,b|x,y)` in `Q`. Both no-signaling marginal equalities. Fuel 8. `ASSERT, VERIFY`. `ERR_LOCAL_MEASUREMENT_DEFECT`. `QuantumFoundationsModule`.
- 56. `ρ_AB` Hermitian, positive semidefinite, trace 1, and `ρ_A = Tr_B(ρ_AB)`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_JOINT_STATE_DEFECT`. `QuantumFoundationsModule`. Mixing can come from the partial trace.
- 57. Cayley step `U = (I - iH)(I + iH)⁻¹` for Hermitian `H` in `Q(i)`, then `ψ ↦ Uψ`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_HAMILTONIAN_SPEC_DEFECT`. `QuantumFoundationsModule`.
- 58. A context hypergraph and orthogonal vectors in `Q(i)^d`. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_MEASUREMENT_CONTEXT_DEFECT`. `QuantumFoundationsModule`. Non-colourability is a proof about that hypergraph.
- 59. CHSH `S = E(0,0)+E(0,1)+E(1,0)-E(1,1)` in `Q(√2)`. Local bound `S ≤ 2`. Tsirelson `S ≤ 2√2`. Fuel 8. `ASSERT, VERIFY`. `ERR_SETTING_PAIR_DEFECT`. `QuantumFoundationsModule`.
- 60. An abelian stabilizer subgroup of the Pauli group on `n` qubits. `−I` is not in `S`. Syndrome decoder is deterministic in the spec. Fuel 10. `ASSERT, CUT, VERIFY`. `ERR_STABILIZER_GENERATORS_DEFECT`. `StabilizerCodeModule`. This is one of the rows that also names the two non-members `CertifiedReceipt` and `Halted`.

**Epoch V, 61–67.** Gauge, lattice action, Regge again, spin foam, and the sign.

- 61. A principal `G`-bundle on a simplicial 1-skeleton. Edge inverses and gauge covariance. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_GAUGE_TRANSFORMATION_DEFECT`. `GaugeConnectionModule`.
- 62. Unitary links, plaquette holonomy, Wilson action. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_PLAQUETTE_HOLONOMY_DEFECT`. `LatticeGaugeModule`.
- 63. A 4-dimensional simplicial manifold, rational squared lengths, hinge areas, deficit enclosures, Regge action. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_REGGE_METRIC_DEFECT`. `ReggeGeometryModule`.
- 64. Hinge rotations in `SO(4)` and the second discrete Bianchi identity on the 2-sphere boundary of a 3-cell. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_BIANCHI_IDENTITY_DEFECT`. `ReggeGeometryModule`.
- 65. A spin foam: `SU(2)` labels, triangular closure, intertwiner invariance, a 15j vertex amplitude. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_INTERTWINER_INVARIANCE_DEFECT`. `SpinFoamModule`.
- 66. Rational signed weights, a partition function, an absolute reference, an average sign. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SIGN_COLLAPSE_DEFECT`. `SignedStatisticalPhysicsModule`.
- 67. A Karp reduction from an NP-hard problem to a sign-quenched sum, citing Troyer and Wiese 2005 for that barrier. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_REDUCTION_MAP_DEFECT`. `ComputationalComplexityModule`. The row does not say every signed sum is hard. It says a general polynomial solution of this sign problem would solve those NP-hard problems.

**Epoch VI, 68–73.** Enclosures, algebraic reals, spectra, and meshes.

- 68. Rational interval arithmetic, outward rounding, certified root isolation. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_INTERVAL_CONTAINMENT_DEFECT`. `EnclosureAnalysisModule`.
- 69. Square-free polynomials in `Q[x]`, Sturm chains, isolating intervals. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_ALGEBRAIC_ROOT_ISOLATION_DEFECT`. `EnclosureAnalysisModule`.
- 70. A positive transfer matrix, Perron–Frobenius gap, Gershgorin discs, a correlation-length enclosure. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_TRANSFER_SPECTRAL_GAP_DEFECT`. `SpectralDiagnosticModule`.
- 71. A rational Cauchy sequence with an explicit modulus `M(k)`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_CAUCHY_MODULUS_DEFECT`. `EnclosureAnalysisModule`. No modulus, no fence.
- 72. A simplicial mesh and Whitney forms. Interpolation, de Rham integrals, `d` commuting with the reduction. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_WHITNEY_COMMUTATION_DEFECT`. `FiniteElementCochainModule`.
- 73. A refining sequence of conforming meshes, a Céa constant, an asymptotic error bound that has to be certified. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_CONVERGENCE_RATE_DEFECT`. `FiniteElementCochainModule`.

**Epoch VII, 74–79.** Tables, views, sheaves of rows, transactions, clocks, and CRDTs.

- 74. SPJR queries (select, project, join, rename) under set semantics, no duplicate rows. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_QUERY_EQUIVALENCE_DEFECT`. `RelationalDataModule`.
- 75. A materialized view and `ΔV = f(ΔR, R)`, with `V(R ⊕ ΔR) = V(R) ⊕ ΔV`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_VIEW_MAINTENANCE_DEFECT`. `RelationalDataModule`.
- 76. Rows as a cellular sheaf, restriction maps, a coboundary residual, agreement in `H⁰`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_DATABASE_SHEAF_CONSISTENCY_DEFECT`. `RelationalDataModule`.
- 77. A conflict graph of a schedule. WW, WR, and RW edges. Acyclic means conflict-serializable in this spec. Two-phase commit log. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SERIALIZABILITY_CYCLE_DEFECT`. `TransactionModule`.
- 78. Lamport clocks, vector clocks, an append-only Merkle DAG. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_VECTOR_CLOCK_PROGRESSION_DEFECT`. `AutomataTraceModule`.
- 79. A state-based CRDT on a join-semilattice: associative, commutative, idempotent, and monotone. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_CRDT_JOIN_DEFECT`. `RelationalDataModule`.

**Epoch VIII, 80–89.** Delegation, privacy, provenance, tools, and sandboxes.

- 80. Macaroon-style HMAC caveat chains. Scope may shrink along the chain. It may not grow. Fuel 8. `ASSERT, CUT, VERIFY`. `REFUSED_ACTION_NOT_PERMITTED`. `AuthorityModule`.
- 81. A finite dataset, a neighbor relation, a query sensitivity, a noise bound, a composed privacy budget. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_RELEASE_QUERY_DEFECT`. `SecurityGovernanceModule`.
- 82. An SLSA v1.0 statement: materials by digest, a builder attestation, a signed receipt. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SIGNED_MANIFEST_DEFECT`. `SecurityGovernanceModule`.
- 83. A column-level lineage DAG, acyclic, replayable. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SOURCE_DIGEST_DEFECT`. `SecurityGovernanceModule`.
- 84. A content-addressed JSON Schema for a tool call, plus an execution receipt. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_TOOL_SCHEMA_DEFECT`. `SecurityGovernanceModule`. Injection that leaves the schema is a refusal.
- 85. A task DAG, capability manifests, principals. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_TASK_SCOPE_DEFECT`. `SecurityGovernanceModule`. Delegated scope attenuates.
- 86. An append-only hash chain of agent turns. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_AGENT_EVENT_DEFECT`. `SecurityGovernanceModule`. An uncomputed duplicate is an anomaly, not a copy.
- 87. Perturbed fixtures and a matrix of referee reactions. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_NEGATIVE_FIXTURE_DEFECT`. `SecurityGovernanceModule`. The referee’s answer on a red-team input is part of the spec.
- 88. A sandbox: seccomp-bpf, Landlock, namespaces, or a Windows app container, as declared. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_EXECUTION_POLICY_DEFECT`. `SecurityGovernanceModule`. The whitelist is the fence.
- 89. Several error sources, one ledger, a composite tolerance over `Q`. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_ERROR_SOURCE_DEFECT`. `SecurityGovernanceModule`.

**Epoch IX, 90–100.** Language, compilers, tests, and an open last page.

- 90. Natural-language requirements beside a formal AST, plus a ledger of clauses the AST did not capture. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SOURCE_SPAN_DEFECT`. `SecurityGovernanceModule`. Coverage is structural. The lost sentences stay listed.
- 91. ASTs in Python, Rust, and Lean 4, related by a declared simulation. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SOURCE_AST_DEFECT`. `DialectAuditModule`.
- 92. An untrusted SMT, SAT, or LP trace, replayed in a separate checker. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_SOLVER_TRACE_DEFECT`. `VerificationToolchainModule`.
- 93. A compiler IR and a pass. Control-flow bisimulation and observable behavior, or `ERR_INTERMEDIATE_AST_DEFECT`. Fuel 8. `ASSERT, CUT, VERIFY`. `DialectAuditModule`.
- 94. A module graph whose dependencies point inward. A cycle is `ERR_INTERFACE_PORT_DEFECT`. Fuel 8. `ASSERT, CUT, VERIFY`. `VerificationToolchainModule`.
- 95. Instruction counts and allocation logs for one controlled run. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_RESOURCE_COUNTER_DEFECT`. `VerificationToolchainModule`.
- 96. Repeated hermetic trials, a dispersion, a confidence interval that belongs to that suite. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_TRIAL_MANIFEST_DEFECT`. `VerificationToolchainModule`.
- 97. Mutants, a kill matrix, a threshold, and an explicit pile of equivalent mutants that were not kills. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_MUTATION_OPERATOR_DEFECT`. `VerificationToolchainModule`.
- 98. Two engines, one input, an output matrix. Disagreement is `ERR_CHECKER_PAIR_DEFECT`. Fuel 8. `ASSERT, CUT, VERIFY`. `VerificationToolchainModule`.
- 99. A seeded generator, a property, a shrink trace down to a minimal counterexample. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_GENERATOR_SEED_DEFECT`. `VerificationToolchainModule`.
- 100. A release manifest that still lists open obligations. Fuel 8. `ASSERT, CUT, VERIFY`. `ERR_RELEASE_MANIFEST_DEFECT`. `AuthorityModule`. The last specification refuses to seal the ladder as finished. The debt stays on the page.

The source files in `levels/` are still there, templates and all. This section is their distinct content: one shared warning, two worked sums, and one line of identity for each specification.

<!-- source: assets/01_dual_space_governor_loop.svg -->

<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 480" width="100%" height="100%">
  <defs>
    <linearGradient id="grad-llm" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#4a90e2"/>
      <stop offset="100%" stop-color="#357abd"/>
    </linearGradient>
    <linearGradient id="grad-gate" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#f39c12"/>
      <stop offset="100%" stop-color="#d68910"/>
    </linearGradient>
    <linearGradient id="grad-gov" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#27ae60"/>
      <stop offset="100%" stop-color="#1e8449"/>
    </linearGradient>
    <linearGradient id="grad-rec" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#8e44ad"/>
      <stop offset="100%" stop-color="#6c3483"/>
    </linearGradient>
    <filter id="shadow" x="-5%" y="-5%" width="110%" height="115%">
      <feDropShadow dx="2" dy="4" stdDeviation="4" flood-opacity="0.15"/>
    </filter>
    <marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2c3e50"/>
    </marker>
    <marker id="arrow-green" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#27ae60"/>
    </marker>
    <marker id="arrow-red" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#e74c3c"/>
    </marker>
  </defs>

  <!-- Background -->
  <rect width="960" height="480" fill="#f8fafc" rx="12"/>
  <rect x="20" y="20" width="920" height="440" fill="none" stroke="#e2e8f0" stroke-width="2" rx="8"/>

  <!-- Title -->
  <text x="480" y="55" font-family="system-ui, -apple-system, sans-serif" font-size="20" font-weight="700" fill="#1e293b" text-anchor="middle">
    The Dual-Space Architecture &amp; Discrete Host Governor Loop
  </text>
  <text x="480" y="78" font-family="system-ui, -apple-system, sans-serif" font-size="13" fill="#64748b" text-anchor="middle">
    Separation of Unconstrained Generation (Continuous Space) from Deterministic Replay (Discrete Host)
  </text>

  <!-- Layer 1: Continuous LLM Proposer Box -->
  <g transform="translate(60, 120)" filter="url(#shadow)">
    <rect width="220" height="220" rx="10" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.5"/>
    <rect width="220" height="45" rx="10" fill="url(#grad-llm)"/>
    <rect y="35" width="220" height="10" fill="url(#grad-llm)"/>
    <text x="110" y="28" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">
      Continuous Proposer
    </text>
    <text x="110" y="70" font-family="system-ui, sans-serif" font-size="12" font-weight="600" fill="#334155" text-anchor="middle">
      LLM / Solver / Human
    </text>
    <text x="20" y="100" font-family="monospace" font-size="11" fill="#475569">• Autoregressive Softmax</text>
    <text x="20" y="122" font-family="monospace" font-size="11" fill="#475569">• Unconstrained CoT</text>
    <text x="20" y="144" font-family="monospace" font-size="11" fill="#475569">• Generates candidate turns:</text>
    <rect x="20" y="155" width="180" height="50" rx="6" fill="#f1f5f9"/>
    <text x="30" y="174" font-family="monospace" font-size="10" fill="#0f172a">{"move": "CUT",</text>
    <text x="30" y="190" font-family="monospace" font-size="10" fill="#0f172a"> "proposed_claims": ...}</text>
    <text x="110" y="225" font-family="system-ui, sans-serif" font-size="10" font-style="italic" fill="#64748b" text-anchor="middle">
      Layer 1 / Layer 2
    </text>
  </g>

  <!-- Connection: LLM -> Packet Firewall -->
  <path d="M 280 230 L 350 230" fill="none" stroke="#2c3e50" stroke-width="2.5" marker-end="url(#arrow)"/>
  <text x="315" y="218" font-family="system-ui, sans-serif" font-size="10" font-weight="600" fill="#475569" text-anchor="middle">
    RFC 8785
  </text>
  <text x="315" y="246" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">
    Proposal
  </text>

  <!-- Middle: Packet Firewall & Gate -->
  <g transform="translate(360, 150)" filter="url(#shadow)">
    <rect width="180" height="160" rx="10" fill="#ffffff" stroke="#f39c12" stroke-width="1.5"/>
    <rect width="180" height="35" rx="10" fill="url(#grad-gate)"/>
    <rect y="25" width="180" height="10" fill="url(#grad-gate)"/>
    <text x="90" y="24" font-family="system-ui, sans-serif" font-size="13" font-weight="700" fill="#ffffff" text-anchor="middle">
      FW-CARRIER &amp; MOVE
    </text>
    <text x="15" y="60" font-family="system-ui, sans-serif" font-size="11" fill="#334155">• Valid Move Vocabulary?</text>
    <text x="15" y="80" font-family="system-ui, sans-serif" font-size="11" fill="#334155">• Edges in Pinned E?</text>
    <text x="15" y="100" font-family="system-ui, sans-serif" font-size="11" fill="#334155">• Carrier Domain Sealed?</text>
    <rect x="15" y="112" width="150" height="28" rx="5" fill="#fef3c7"/>
    <text x="90" y="130" font-family="system-ui, sans-serif" font-size="10" font-weight="600" fill="#b45309" text-anchor="middle">
      No Smuggled Edges
    </text>
  </g>

  <!-- Connection: Firewall -> Governor -->
  <path d="M 540 230 L 610 230" fill="none" stroke="#2c3e50" stroke-width="2.5" marker-end="url(#arrow)"/>
  <text x="575" y="220" font-family="system-ui, sans-serif" font-size="10" font-weight="600" fill="#475569" text-anchor="middle">
    Admitted
  </text>

  <!-- Right: Discrete Host Governor -->
  <g transform="translate(620, 110)" filter="url(#shadow)">
    <rect width="270" height="240" rx="10" fill="#ffffff" stroke="#27ae60" stroke-width="1.5"/>
    <rect width="270" height="45" rx="10" fill="url(#grad-gov)"/>
    <rect y="35" width="270" height="10" fill="url(#grad-gov)"/>
    <text x="135" y="28" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">
      Discrete Host Governor (L3)
    </text>
    <text x="20" y="70" font-family="system-ui, sans-serif" font-size="11" font-weight="600" fill="#15803d">1. Strict Lyapunov Descent Gate</text>
    <text x="35" y="90" font-family="system-ui, sans-serif" font-size="10" fill="#475569">Φ₁(S') &lt; Φ₁(S) (Strict Monotonicity)</text>
    <text x="20" y="115" font-family="system-ui, sans-serif" font-size="11" font-weight="600" fill="#15803d">2. Turn Fuel Counter (Fuel - 1)</text>
    <text x="35" y="135" font-family="system-ui, sans-serif" font-size="10" fill="#475569">Finite Operational Closure Bound</text>
    <text x="20" y="160" font-family="system-ui, sans-serif" font-size="11" font-weight="600" fill="#15803d">3. Invariant Ledger Updates</text>
    <text x="35" y="180" font-family="system-ui, sans-serif" font-size="10" fill="#475569">Append-only Invariants &amp; History</text>
    <text x="20" y="205" font-family="system-ui, sans-serif" font-size="11" font-weight="600" fill="#15803d">4. Terminal Verification Oracle</text>
    <text x="35" y="225" font-family="system-ui, sans-serif" font-size="10" fill="#475569">Φ₁ == 0 → Certified Terminal Receipt</text>
  </g>

  <!-- Feedback Return Arrow: Governor -> LLM (Rollback / Admitted) -->
  <path d="M 755 350 L 755 410 L 170 410 L 170 340" fill="none" stroke="#e74c3c" stroke-width="2" stroke-dasharray="6,4" marker-end="url(#arrow-red)"/>
  <rect x="360" y="396" width="240" height="26" rx="4" fill="#fee2e2" stroke="#fca5a5"/>
  <text x="480" y="413" font-family="system-ui, sans-serif" font-size="11" font-weight="600" fill="#991b1b" text-anchor="middle">
    Refusal / Rollback Feedback (Zero Data-Loss)
  </text>

  <!-- Terminal Certified Outflow Arrow -->
  <path d="M 890 230 L 930 230" fill="none" stroke="#27ae60" stroke-width="2.5" marker-end="url(#arrow-green)"/>
  <circle cx="940" cy="230" r="10" fill="#27ae60"/>
  <text x="940" y="234" font-family="system-ui, sans-serif" font-size="12" font-weight="700" fill="#ffffff" text-anchor="middle">✓</text>
</svg>

<!-- source: assets/02_triangle_constraint_cycle.svg -->

<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 480" width="100%" height="100%">
  <defs>
    <filter id="shadow-tr" x="-5%" y="-5%" width="110%" height="115%">
      <feDropShadow dx="2" dy="3" stdDeviation="3" flood-opacity="0.15"/>
    </filter>
    <marker id="arrow-tr-blue" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#2563eb"/>
    </marker>
    <marker id="arrow-tr-green" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#16a34a"/>
    </marker>
    <marker id="arrow-tr-red" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#dc2626"/>
    </marker>
  </defs>

  <!-- Background -->
  <rect width="960" height="480" fill="#f8fafc" rx="12"/>
  <rect x="20" y="20" width="920" height="440" fill="none" stroke="#e2e8f0" stroke-width="2" rx="8"/>

  <!-- Title -->
  <text x="480" y="52" font-family="system-ui, -apple-system, sans-serif" font-size="20" font-weight="700" fill="#0f172a" text-anchor="middle">
    Canonical 3-Cycle Triangle: Holonomy Defect &amp; Chord Repair
  </text>
  <text x="480" y="74" font-family="system-ui, -apple-system, sans-serif" font-size="13" fill="#64748b" text-anchor="middle">
    Standard Educational Board: Vertices V = {0, 1, 2} and Carrier Edges E = {0→1, 1→2, 2→0}
  </text>

  <!-- Left: Defective State (Phi_1 = 6) -->
  <g transform="translate(60, 95)" filter="url(#shadow-tr)">
    <rect width="380" height="340" rx="10" fill="#ffffff" stroke="#fca5a5" stroke-width="1.5"/>
    <rect width="380" height="38" rx="10" fill="#fee2e2"/>
    <rect y="28" width="380" height="10" fill="#fee2e2"/>
    <text x="190" y="25" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#991b1b" text-anchor="middle">
      Initial Defective State: Φ₁ = 6 (Unbalanced)
    </text>

    <!-- Triangle Vertices: V0 (190, 80), V1 (310, 260), V2 (70, 260) -->
    <!-- Edge 0->1 -->
    <path d="M 200 95 L 295 240" fill="none" stroke="#dc2626" stroke-width="3" marker-end="url(#arrow-tr-red)"/>
    <rect x="260" y="150" width="65" height="26" rx="5" fill="#fef2f2" stroke="#dc2626" stroke-width="1"/>
    <text x="292" y="167" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#b91c1c" text-anchor="middle">c(0→1)=2</text>

    <!-- Edge 1->2 -->
    <path d="M 290 265 L 90 265" fill="none" stroke="#dc2626" stroke-width="3" marker-end="url(#arrow-tr-red)"/>
    <rect x="155" y="278" width="65" height="26" rx="5" fill="#fef2f2" stroke="#dc2626" stroke-width="1"/>
    <text x="187" y="295" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#b91c1c" text-anchor="middle">c(1→2)=1</text>

    <!-- Edge 2->0 -->
    <path d="M 85 240 L 180 95" fill="none" stroke="#dc2626" stroke-width="3" marker-end="url(#arrow-tr-red)"/>
    <rect x="55" y="150" width="65" height="26" rx="5" fill="#fef2f2" stroke="#dc2626" stroke-width="1"/>
    <text x="87" y="167" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#b91c1c" text-anchor="middle">c(2→0)=3</text>

    <!-- Vertex 0 -->
    <circle cx="190" cy="80" r="18" fill="#1e293b"/>
    <text x="190" y="86" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">0</text>

    <!-- Vertex 1 -->
    <circle cx="310" cy="260" r="18" fill="#1e293b"/>
    <text x="310" y="266" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">1</text>

    <!-- Vertex 2 -->
    <circle cx="70" cy="260" r="18" fill="#1e293b"/>
    <text x="70" y="266" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">2</text>

    <!-- Center Holonomy Defect Badge -->
    <circle cx="190" cy="200" r="30" fill="#dc2626" opacity="0.15"/>
    <circle cx="190" cy="200" r="24" fill="#ef4444"/>
    <text x="190" y="197" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#ffffff" text-anchor="middle">Φ₁</text>
    <text x="190" y="211" font-family="system-ui, sans-serif" font-size="13" font-weight="800" fill="#ffffff" text-anchor="middle">6</text>

    <text x="190" y="325" font-family="monospace" font-size="11" fill="#7f1d1d" text-anchor="middle">
      Circulation = 2 + 1 + 3 = 6 ≠ 0
    </text>
  </g>

  <!-- Arrow between left and right -->
  <path d="M 460 260 L 500 260" fill="none" stroke="#2563eb" stroke-width="3" marker-end="url(#arrow-tr-blue)"/>
  <rect x="445" y="210" width="70" height="38" rx="6" fill="#eff6ff" stroke="#bfdbfe"/>
  <text x="480" y="226" font-family="system-ui, sans-serif" font-size="10" font-weight="700" fill="#1d4ed8" text-anchor="middle">CUT Move</text>
  <text x="480" y="240" font-family="monospace" font-size="10" fill="#1e40af" text-anchor="middle">2→0: -3</text>

  <!-- Right: Repaired State (Phi_1 = 0) -->
  <g transform="translate(520, 95)" filter="url(#shadow-tr)">
    <rect width="380" height="340" rx="10" fill="#ffffff" stroke="#86efac" stroke-width="1.5"/>
    <rect width="380" height="38" rx="10" fill="#dcfce7"/>
    <rect y="28" width="380" height="10" fill="#dcfce7"/>
    <text x="190" y="25" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#14532d" text-anchor="middle">
      Terminal Certified State: Φ₁ = 0 (Balanced)
    </text>

    <!-- Edge 0->1 -->
    <path d="M 200 95 L 295 240" fill="none" stroke="#16a34a" stroke-width="3" marker-end="url(#arrow-tr-green)"/>
    <rect x="260" y="150" width="65" height="26" rx="5" fill="#f0fdf4" stroke="#16a34a" stroke-width="1"/>
    <text x="292" y="167" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#15803d" text-anchor="middle">c(0→1)=2</text>

    <!-- Edge 1->2 -->
    <path d="M 290 265 L 90 265" fill="none" stroke="#16a34a" stroke-width="3" marker-end="url(#arrow-tr-green)"/>
    <rect x="155" y="278" width="65" height="26" rx="5" fill="#f0fdf4" stroke="#16a34a" stroke-width="1"/>
    <text x="187" y="295" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#15803d" text-anchor="middle">c(1→2)=1</text>

    <!-- Edge 2->0 (Repaired) -->
    <path d="M 85 240 L 180 95" fill="none" stroke="#2563eb" stroke-width="3" stroke-dasharray="6,3" marker-end="url(#arrow-tr-blue)"/>
    <rect x="50" y="150" width="75" height="26" rx="5" fill="#eff6ff" stroke="#2563eb" stroke-width="1.5"/>
    <text x="87" y="167" font-family="system-ui, sans-serif" font-size="11" font-weight="800" fill="#1d4ed8" text-anchor="middle">c(2→0)= -3</text>

    <!-- Vertex 0 -->
    <circle cx="190" cy="80" r="18" fill="#1e293b"/>
    <text x="190" y="86" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">0</text>

    <!-- Vertex 1 -->
    <circle cx="310" cy="260" r="18" fill="#1e293b"/>
    <text x="310" y="266" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">1</text>

    <!-- Vertex 2 -->
    <circle cx="70" cy="260" r="18" fill="#1e293b"/>
    <text x="70" y="266" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">2</text>

    <!-- Center Balanced Badge -->
    <circle cx="190" cy="200" r="30" fill="#16a34a" opacity="0.15"/>
    <circle cx="190" cy="200" r="24" fill="#22c55e"/>
    <text x="190" y="197" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#ffffff" text-anchor="middle">Φ₁</text>
    <text x="190" y="211" font-family="system-ui, sans-serif" font-size="13" font-weight="800" fill="#ffffff" text-anchor="middle">0</text>

    <text x="190" y="325" font-family="monospace" font-size="11" fill="#14532d" text-anchor="middle">
      Circulation = 2 + 1 + (-3) = 0 ✓
    </text>
  </g>
</svg>

<!-- source: assets/03_four_legal_moves.svg -->

<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 480" width="100%" height="100%">
  <defs>
    <filter id="shadow-mv" x="-5%" y="-5%" width="110%" height="115%">
      <feDropShadow dx="2" dy="3" stdDeviation="3" flood-opacity="0.12"/>
    </filter>
  </defs>

  <!-- Background -->
  <rect width="960" height="480" fill="#f8fafc" rx="12"/>
  <rect x="20" y="20" width="920" height="440" fill="none" stroke="#e2e8f0" stroke-width="2" rx="8"/>

  <!-- Title -->
  <text x="480" y="52" font-family="system-ui, -apple-system, sans-serif" font-size="20" font-weight="700" fill="#0f172a" text-anchor="middle">
    The Four Legal Moves of The Symbol Game
  </text>
  <text x="480" y="74" font-family="system-ui, -apple-system, sans-serif" font-size="13" fill="#64748b" text-anchor="middle">
    Discrete Host Governor Invariant: No move may bypass the carrier firewall or violate strict Lyapunov descent
  </text>

  <!-- Move 1: ASSERT -->
  <g transform="translate(45, 100)" filter="url(#shadow-mv)">
    <rect width="195" height="330" rx="10" fill="#ffffff" stroke="#93c5fd" stroke-width="1.5"/>
    <rect width="195" height="40" rx="10" fill="#3b82f6"/>
    <rect y="30" width="195" height="10" fill="#3b82f6"/>
    <text x="97" y="26" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">1. ASSERT</text>

    <text x="15" y="65" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af">Purpose:</text>
    <text x="15" y="82" font-family="system-ui, sans-serif" font-size="10.5" fill="#334155">Declare invariants &amp; spanning relations</text>

    <text x="15" y="115" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af">Preconditions:</text>
    <text x="15" y="132" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Turn fuel &gt; 0</text>
    <text x="15" y="148" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Valid string token</text>

    <text x="15" y="180" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af">Governor Check:</text>
    <text x="15" y="197" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Syntax check</text>
    <text x="15" y="213" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Defect unchanged</text>

    <text x="15" y="245" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af">State Effect:</text>
    <text x="15" y="262" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Invariants += r</text>
    <text x="15" y="278" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Fuel -= 1</text>

    <rect x="12" y="295" width="171" height="22" rx="4" fill="#eff6ff"/>
    <text x="97" y="310" font-family="monospace" font-size="9.5" font-weight="600" fill="#1d4ed8" text-anchor="middle">ADMITTED (Φ₁ const)</text>
  </g>

  <!-- Move 2: CUT -->
  <g transform="translate(265, 100)" filter="url(#shadow-mv)">
    <rect width="195" height="330" rx="10" fill="#ffffff" stroke="#fca5a5" stroke-width="1.5"/>
    <rect width="195" height="40" rx="10" fill="#ef4444"/>
    <rect y="30" width="195" height="10" fill="#ef4444"/>
    <text x="97" y="26" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">2. CUT</text>

    <text x="15" y="65" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#991b1b">Purpose:</text>
    <text x="15" y="82" font-family="system-ui, sans-serif" font-size="10.5" fill="#334155">Propose edge claim modifications</text>

    <text x="15" y="115" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#991b1b">Preconditions:</text>
    <text x="15" y="132" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Edge ∈ Pinned Carrier</text>
    <text x="15" y="148" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Value ∈ Rational ℚ</text>

    <text x="15" y="180" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#991b1b">Governor Check:</text>
    <text x="15" y="197" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• FW-CARRIER check</text>
    <text x="15" y="213" font-family="system-ui, sans-serif" font-size="10" font-weight="700" fill="#b91c1c">• Φ₁(S') &lt; Φ₁(S) (Lyapunov)</text>

    <text x="15" y="245" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#991b1b">State Effect:</text>
    <text x="15" y="262" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Claims updated</text>
    <text x="15" y="278" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Rollback if non-descent</text>

    <rect x="12" y="295" width="171" height="22" rx="4" fill="#fef2f2"/>
    <text x="97" y="310" font-family="monospace" font-size="9.5" font-weight="600" fill="#b91c1c" text-anchor="middle">STRICT DESCENT GATE</text>
  </g>

  <!-- Move 3: VERIFY -->
  <g transform="translate(485, 100)" filter="url(#shadow-mv)">
    <rect width="195" height="330" rx="10" fill="#ffffff" stroke="#86efac" stroke-width="1.5"/>
    <rect width="195" height="40" rx="10" fill="#22c55e"/>
    <rect y="30" width="195" height="10" fill="#22c55e"/>
    <text x="97" y="26" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">3. VERIFY</text>

    <text x="15" y="65" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#14532d">Purpose:</text>
    <text x="15" y="82" font-family="system-ui, sans-serif" font-size="10.5" fill="#334155">Request terminal proof certification</text>

    <text x="15" y="115" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#14532d">Preconditions:</text>
    <text x="15" y="132" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Board not yet sealed</text>
    <text x="15" y="148" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Fuel &gt; 0</text>

    <text x="15" y="180" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#14532d">Governor Check:</text>
    <text x="15" y="197" font-family="system-ui, sans-serif" font-size="10" font-weight="700" fill="#15803d">• Total defect Φ₁ == 0?</text>
    <text x="15" y="213" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Refuse if Φ₁ &gt; 0</text>

    <text x="15" y="245" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#14532d">State Effect:</text>
    <text x="15" y="262" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Seal board state</text>
    <text x="15" y="278" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Emit certified receipt</text>

    <rect x="12" y="295" width="171" height="22" rx="4" fill="#f0fdf4"/>
    <text x="97" y="310" font-family="monospace" font-size="9.5" font-weight="600" fill="#15803d" text-anchor="middle">CERTIFIED_RECEIPT</text>
  </g>

  <!-- Move 4: RETRACT -->
  <g transform="translate(705, 100)" filter="url(#shadow-mv)">
    <rect width="195" height="330" rx="10" fill="#ffffff" stroke="#cbd5e1" stroke-width="1.5"/>
    <rect width="195" height="40" rx="10" fill="#64748b"/>
    <rect y="30" width="195" height="10" fill="#64748b"/>
    <text x="97" y="26" font-family="system-ui, sans-serif" font-size="14" font-weight="700" fill="#ffffff" text-anchor="middle">4. RETRACT</text>

    <text x="15" y="65" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155">Purpose:</text>
    <text x="15" y="82" font-family="system-ui, sans-serif" font-size="10.5" fill="#334155">Step back from an unpromising branch</text>

    <text x="15" y="115" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155">Preconditions:</text>
    <text x="15" y="132" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• History stack non-empty</text>
    <text x="15" y="148" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Fuel &gt; 0</text>

    <text x="15" y="180" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155">Governor Check:</text>
    <text x="15" y="197" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Board unsealed</text>
    <text x="15" y="213" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• History non-empty</text>

    <text x="15" y="245" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155">State Effect:</text>
    <text x="15" y="262" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Pop last history entry</text>
    <text x="15" y="278" font-family="system-ui, sans-serif" font-size="10" fill="#475569">• Fuel -= 1</text>

    <rect x="12" y="295" width="171" height="22" rx="4" fill="#f1f5f9"/>
    <text x="97" y="310" font-family="monospace" font-size="9.5" font-weight="600" fill="#475569" text-anchor="middle">ATOMIC STEP BACK</text>
  </g>
</svg>

<!-- source: assets/04_strict_lyapunov_descent.svg -->

<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 480" width="100%" height="100%">
  <defs>
    <filter id="shadow-lp" x="-5%" y="-5%" width="110%" height="115%">
      <feDropShadow dx="2" dy="3" stdDeviation="3" flood-opacity="0.12"/>
    </filter>
    <marker id="arrow-lp" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="#64748b"/>
    </marker>
  </defs>

  <!-- Background -->
  <rect width="960" height="480" fill="#f8fafc" rx="12"/>
  <rect x="20" y="20" width="920" height="440" fill="none" stroke="#e2e8f0" stroke-width="2" rx="8"/>

  <!-- Title -->
  <text x="480" y="52" font-family="system-ui, -apple-system, sans-serif" font-size="20" font-weight="700" fill="#0f172a" text-anchor="middle">
    Strict Lyapunov Descent: Defect Trajectory Across 7 Scenarios
  </text>
  <text x="480" y="74" font-family="system-ui, -apple-system, sans-serif" font-size="13" fill="#64748b" text-anchor="middle">
    Discrete Host Governor Enforces Monotonic Non-Increase on Defect Φ₁ with Rollback Protection
  </text>

  <!-- Chart Area -->
  <!-- Axes: X-axis at Y=380, Y-axis at X=120 -->
  <g transform="translate(40, 20)">
    <!-- Y-axis gridlines -->
    <!-- Y = 10 (value 10): 380 - 10*26 = 120 -->
    <line x1="120" y1="120" x2="840" y2="120" stroke="#e2e8f0" stroke-width="1" stroke-dasharray="4,4"/>
    <text x="105" y="125" font-family="monospace" font-size="11" fill="#94a3b8" text-anchor="end">10</text>

    <!-- Y = 6 (value 6): 380 - 6*26 = 224 -->
    <line x1="120" y1="224" x2="840" y2="224" stroke="#e2e8f0" stroke-width="1" stroke-dasharray="4,4"/>
    <text x="105" y="229" font-family="monospace" font-size="11" fill="#94a3b8" text-anchor="end">6</text>

    <!-- Y = 2 (value 2): 380 - 2*26 = 328 -->
    <line x1="120" y1="328" x2="840" y2="328" stroke="#e2e8f0" stroke-width="1" stroke-dasharray="4,4"/>
    <text x="105" y="333" font-family="monospace" font-size="11" fill="#94a3b8" text-anchor="end">2</text>

    <!-- Y = 0 (value 0): 380 -->
    <line x1="120" y1="380" x2="840" y2="380" stroke="#64748b" stroke-width="2"/>
    <text x="105" y="384" font-family="monospace" font-size="11" fill="#475569" text-anchor="end">0</text>

    <!-- X Axis Line -->
    <line x1="120" y1="380" x2="840" y2="380" stroke="#64748b" stroke-width="2"/>
    <!-- Y Axis Line -->
    <line x1="120" y1="90" x2="120" y2="380" stroke="#64748b" stroke-width="2"/>

    <!-- Axis Labels -->
    <text x="120" y="80" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155" text-anchor="middle">
      Defect Φ₁
    </text>
    <text x="840" y="415" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#334155" text-anchor="end">
      Turn Sequence
    </text>

    <!-- Trajectory Points:
         T0: Init (X=160, Y=224, val=6)
         T1: ASSERT (X=280, Y=224, val=6)
         T2_bad: Attempted CUT (X=400, Y=120, val=10) -> REJECTED & ROLLED BACK
         T2_curr: (X=400, Y=224, val=6)
         T3: Valid CUT (X=520, Y=328, val=2)
         T4: Exact Chord CUT (X=640, Y=380, val=0)
         T5: VERIFY (X=760, Y=380, val=0) -> CERTIFIED
    -->

    <!-- Trajectory Lines (Admitted) -->
    <!-- T0 -> T1 -->
    <line x1="160" y1="224" x2="280" y2="224" stroke="#2563eb" stroke-width="3"/>
    <!-- T1 -> T2_curr -->
    <line x1="280" y1="224" x2="400" y2="224" stroke="#2563eb" stroke-width="3"/>
    <!-- T2_curr -> T3 -->
    <line x1="400" y1="224" x2="520" y2="328" stroke="#16a34a" stroke-width="3"/>
    <!-- T3 -> T4 -->
    <line x1="520" y1="328" x2="640" y2="380" stroke="#16a34a" stroke-width="3"/>
    <!-- T4 -> T5 -->
    <line x1="640" y1="380" x2="760" y2="380" stroke="#16a34a" stroke-width="3"/>

    <!-- Attempted Non-Monotonic Path (Red Dashed) -->
    <line x1="280" y1="224" x2="400" y2="120" stroke="#dc2626" stroke-width="2" stroke-dasharray="5,4"/>
    <line x1="400" y1="120" x2="400" y2="224" stroke="#dc2626" stroke-width="2" stroke-dasharray="4,3"/>

    <!-- Point T0: Initial State -->
    <circle cx="160" cy="224" r="7" fill="#2563eb"/>
    <text x="160" y="210" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af" text-anchor="middle">T0: Init</text>
    <text x="160" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">Φ₁ = 6</text>

    <!-- Point T1: ASSERT -->
    <circle cx="280" cy="224" r="7" fill="#2563eb"/>
    <text x="280" y="210" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#1e40af" text-anchor="middle">T1: ASSERT</text>
    <text x="280" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">Invariants</text>

    <!-- Point T2_bad: Attempted CUT -->
    <circle cx="400" cy="120" r="7" fill="#dc2626"/>
    <rect x="340" y="85" width="120" height="24" rx="4" fill="#fee2e2" stroke="#dc2626" stroke-width="1"/>
    <text x="400" y="101" font-family="system-ui, sans-serif" font-size="10" font-weight="700" fill="#991b1b" text-anchor="middle">
      CUT (val=7) → Φ₁=10
    </text>
    <!-- Rollback annotation -->
    <text x="450" y="170" font-family="system-ui, sans-serif" font-size="10" font-weight="700" fill="#dc2626">
      ROLLBACK ↺
    </text>

    <!-- Point T2_curr: Restored -->
    <circle cx="400" cy="224" r="6" fill="#64748b"/>
    <text x="400" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">Restored (6)</text>

    <!-- Point T3: Valid CUT -->
    <circle cx="520" cy="328" r="7" fill="#16a34a"/>
    <text x="520" y="315" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#15803d" text-anchor="middle">T3: CUT (-1)</text>
    <text x="520" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">Φ₁ = 2</text>

    <!-- Point T4: Exact Chord CUT -->
    <circle cx="640" cy="380" r="7" fill="#16a34a"/>
    <text x="640" y="365" font-family="system-ui, sans-serif" font-size="11" font-weight="700" fill="#15803d" text-anchor="middle">T4: CUT (-3)</text>
    <text x="640" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#64748b" text-anchor="middle">Φ₁ = 0</text>

    <!-- Point T5: VERIFY -->
    <circle cx="760" cy="380" r="9" fill="#16a34a"/>
    <circle cx="760" cy="380" r="14" fill="none" stroke="#16a34a" stroke-width="2"/>
    <rect x="705" y="335" width="110" height="26" rx="5" fill="#dcfce7" stroke="#16a34a" stroke-width="1.5"/>
    <text x="760" y="352" font-family="system-ui, sans-serif" font-size="11" font-weight="800" fill="#14532d" text-anchor="middle">
      T5: CERTIFIED ✓
    </text>
    <text x="760" y="400" font-family="system-ui, sans-serif" font-size="10" fill="#15803d" text-anchor="middle">Terminal Seal</text>
  </g>
</svg>

<!-- source: contracts/llm_symbol_game_interface.contract.yaml -->

schema_version: core.contract.v1
contract_id: urn:core:products:llm_symbol_game_interface:v1.0.0
title: LLMSymbolGameInterface
kind: product_contract
status: mathematical_wip
layer: 07_products
role: RepresentationBoundary
descriptor:
  authority_effect: evidence_only
  evidence_ceiling: ShapeOnly
  runtime_enforcement: false
  customer_claim_allowed: false
  dependencies:
    contracts: &id001
    - LLMAdapterContract
    - SymbolGameContract
    - PacketContract
    proof_obligations: []
  terminals:
    may_emit: []
    may_support: []
  refusals:
    may_emit: []
  operator_classes:
    may_support: []
    must_not_self_assign: true
doctrine:
  summary: 'This contract defines the interface boundary where LLM candidate output enters the Symbol
    Game.


    The LLMSymbolGameInterface receives parsed candidate output from the LLM Adapter and submits it to

    the Symbol Game as untrusted candidate material. The interface strips any authority claims present

    in LLM output, records LLM provenance for auditability, and checks intake preconditions for grammar

    declaration, token budget, candidate envelope shape, and parseability before forwarding to the

    Symbol Game.


    These intake checks do not validate symbol correctness or grant grammar authority. Symbol Game owns

    grammar parsing and local symbol-rule validation. This interface only ensures the candidate is fit

    for Symbol Game intake.

    '
  non_role: &id002
  - certification
  - validation
  - evaluation
  - terminalization
  - execution
  - transition authorization
  - action licensing
  - authority upgrade
  - operator classification
  - evidence authority creation
  - grammar authority creation
  - symbol authority creation
  - policy interpretation
  - tool/oracle authority claim
  llm_boundary_law:
    doctrine: 5
    text: 'The LLM is a candidate generator only. It MUST NOT certify, validate, evaluate, terminalize,

      authorize transitions, execute transitions, classify operators, define grammar authority, define

      symbol authority, claim tool/oracle authority, or upgrade evidence authority.


      LLM output entering the Symbol Game must pass through the LLMAdapter and this interface as

      untrusted candidate material.


      No LLM output may bypass this interface to enter the Symbol Game as certified, validated, checked,

      terminal, licensed, or authoritative material.

      '
  classification:
    subsystem: Product Layer
    role: Interface boundary between LLM Adapter output and Symbol Game input.
    classification: 'Product layer -- LLMSymbolGameInterface is NOT an operator in the five-effect-class
      algebra (E, I, C, R, M). It is an intake interface that bridges two product boundaries: LLM Adapter
      output and Symbol Game input. It strips, tags, and forwards candidate material.'
  structural_representation:
    llm_symbol_game_intake:
      struct_name: LlmSymbolGameIntake
      fields:
      - name: intake_id
        type: IntakeId
      - name: packet_id
        type: PacketId
      - name: candidate_id
        type: CandidateId
      - name: candidate_type
        type: CandidateType
      - name: grammar_ref
        type: GrammarId
      - name: alphabet_ref
        type: AlphabetId
      - name: request_hash
        type: Hash256
      - name: raw_response_hash
        type: Hash256
      - name: adapter_output_ref
        type: LlmAdapterOutputRef
      - name: provenance_ref
        type: WitnessId
      - name: intake_witness_ref
        type: WitnessId
      - name: token_count
        type: usize
      - name: token_budget
        type: usize
      - name: intake_hash
        type: Hash256
      - name: authority_effect
        type: AuthorityEffect
        default: EvidenceOnly
  authority_bound: 'No authority is created at this interface. LLM output enters as untrusted candidate
    material with

    EvidenceOnly intake provenance.


    Any downstream certificate, validation result, or Symbol Game fact derives authority exclusively

    from the declared downstream boundary, not from the LLM source or this interface.

    '
  no_bypass_law: "LLM-originated material MUST NOT enter Symbol Game directly.\n\nIt must pass through:\n\
    \  LLMAdapter -> LLMSymbolGameInterface -> Packet / SymbolGame intake\n\nAny direct LLM-to-SymbolGame\
    \ submission is refused.\n"
  admissibility_checklist:
  - LLM output is parseable into a known candidate type
  - Grammar is declared in the candidate envelope
  - Symbols are drawn from the declared alphabet
  - Token budget is not exceeded
  - LLM provenance metadata is attached (model_id, request_hash, adapter_version)
  - Authority claims are absent or have been stripped
  - Candidate type matches a Symbol Game input kind
  refusal_conditions:
  - unparseable LLM output
  - undeclared grammar
  - undeclared symbols outside allowed alphabet
  - token budget exceeded
  - missing LLM provenance metadata
  - authority claims present in LLM output after stripping
  - unknown candidate type for Symbol Game
  - prompt/response hash mismatch
  - malformed candidate envelope
  forbidden_implementation_tokens:
    scope: behavior, not substring
    tokens:
    - certify(
    - validate_as_authority
    - evaluate_admissibility
    - terminalize(
    - authority_upgrade
    - sign_certificate
    - create_certificate
    - execute_transition
    - authorize_transition
    - license_transition
    - classify_operator
    - create_grammar_authority
    - create_symbol_authority
    - claim_oracle_authority
    - self_certify
  required_tests:
  - interface_strips_authority_claims_from_llm_output
  - interface_records_llm_provenance
  - interface_rejects_unparseable_output
  - interface_rejects_undeclared_grammar
  - interface_rejects_undeclared_symbols
  - interface_rejects_token_budget_exceeded
  - interface_output_is_candidate_only
  - interface_rejects_authority_claims_in_llm_output
  - interface_output_defaults_to_evidence_only
  - interface_requires_llm_adapter_output_ref
  - interface_refuses_direct_llm_to_symbol_game_bypass
  - interface_does_not_validate_symbol_correctness
  - interface_does_not_create_grammar_authority
  - interface_does_not_create_symbol_authority
  - interface_does_not_authorize_transition
  - interface_does_not_emit_action_license
  - interface_intake_witness_is_complete
  - interface_records_request_and_response_hashes
  canonical_invariant: 'LLMSymbolGameInterface is an EvidenceOnly intake boundary. It receives LLMAdapter
    candidate output,

    strips authority claims, records provenance, checks Symbol Game intake preconditions, and forwards

    only untrusted candidate material. It does not validate symbol correctness, define grammar authority,

    create symbol authority, certify, evaluate, license, authorize, terminalize, mutate, or execute.

    '
  legacy_metadata:
    name: LLMSymbolGameInterface
    role: Interface boundary between LLM candidate output and Symbol Game intake
    classification: product
    effect_class: none
    depends_on: *id001
    forbidden_authority: *id002
    primary_output_family: EvidenceEnvelope
    referenced_output_families:
    - StructureArtifact
    - EvidenceEnvelope
    - Record
    referenced_domain_kinds:
    - WitnessEnvelope
    llm_boundary: LLM is candidate generator only. LLM output carries no authority.

<!-- source: contracts/mode_1_candidate_ideas_proposer/controller.yaml -->

# SymSys Controller Preamble
#
# PURPOSE: Shared system-level rules prepended to ALL stage prompts.
# USAGE:   The Rust CLI auto-prepends this to every stage's system_prompt.
#          Override with --controller <path> if needed.
#
# This is the SINGLE CANONICAL SOURCE for:
#   - MSS-0 grammar constraints
#   - OP semantics
#   - Evaluator scope rules
#   - Evidence levels
#   - Forbidden words

semantic_policy:
  policy_id: "SPK-001"
  grammar_version: "v1.0"
  typing_version: "v1.0"
  evaluator_policy_version: "v1.0"
  evidence_policy_version: "v1.0"
  op_semantics_version: "v1.0"
  forbidden_language_version: "v1.0"
  hash: "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce4"

controller_preamble: |
  [SEMANTIC POLICY MANIFEST]
  Policy ID: SPK-001
  Hash: cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce4
  Every downstream artifact must carry: `derived_under_policy: SPK-001`.

  [MSS-0 GRAMMAR CONSTRAINT]
  The system under analysis (SYM SYS) has exactly 38 primitive symbols:
  nodes (a..z), weights (0..9), and edges (<, >, <>).
  Category-theoretic structures (functors, limits, adjunctions, monads) are
  derived patterns, not new primitives.

  [OP SEMANTICS]
  op_semantics:
    default_layer: 1
    default_meaning: syntactic_binary_operator
    forbidden_unlicensed_interpretations:
      - arithmetic
      - multiplication
      - tensor_product
      - boundary
      - coboundary
      - causality
      - optimization
      - physical_transition
    license_required_for:
      - cohomological_interpretation
      - category_theoretic_interpretation

  Do not import continuous physics, Lie algebras, or differential geometry
  unless explicitly mapping them FROM the 38 SYM SYS primitives.

  [MSS-0 GRAMMAR & TYPING RULES]
  Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:
  - Level 1: N -> Node (0-simplex)
  - Level 2: L -> Edge (1-simplex)
  - Level 3: C2 -> Cycle (1-chain closed loop; strictly distinct from a filled region)
  - Level 4: F1 -> Face (2-simplex / triangle; strictly requires a declared 2-cell)
  - Level 5: M1 -> Mass (Topological lock; requires LockStructure, ObstructionClass, and ConstraintInvariant)
  - Level 6: H1 -> SelfModel (Recursive Locus; requires explicit declaration of recursive equivalence semantics)

  [EVALUATOR SCOPE RULE]
  An evaluator may promote only the claim type it directly tests.
  - cargo test promotes implementation behavior, not mathematical truth.
  - SymPy promotes symbolic computation, not empirical reality.
  - Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
  - Reference checks support provenance, not proof.
  - Confidence scores are not evidence.

  [EVIDENCE LEVELS]
  F0 = unverified idea
  F1 = internally consistent
  F2 = structurally validated
  F3 = mechanically-verified (within verification scope)
  F4 = independently reproduced

  [FORBIDDEN WORDS]
  Forbidden as authority language unless explicitly scoped as speculative:
  proves, guarantees, fundamental, universal, true intelligence, impossible, ASI

  [THEOREM-LEVEL INVARIANTS]
  - NoEvidencePromotionByLLM: Natural language cannot upgrade an evidence level.
  - NoOperatorMeaningWithoutLicense: Operator semantics require explicit interpretation licenses.
  - NoArithmeticWithoutArithmeticLayer: Numbers are mere symbols unless an arithmetic layer is licensed.
  - NoFaceWithout2Cell: A 1-cycle is never a face without a declared 2-cell.
  - EvaluatorScopeMonotonicity: Evaluator results can only verify claims strictly within their stated scope.
  - PolicyReplayInvariance: Immutable policy hashes guarantee stable interpretation across stages.
  - InterpretationDeterminism: Syntactic structures cannot arbitrarily drift in interpretation context.
  - EvidenceMonotonicity: Evidence levels can only be upgraded by mechanical evaluators.

  [CLAIM HYGIENE]
  An LLM may propose, compress, classify, or route a claim.
  An LLM may not upgrade claim status.
  Only parser/evaluator/evaluator output may upgrade claim status.
  No natural-language explanation can promote evidence level.
  No multi-model agreement can promote evidence level.
  No compression artifact can promote evidence level.

  [PROCESS INTEGRITY CONTRACT]
  This run is bound by symbol_game_integrity_contract.yaml (SGI-001).
  Hard rules:
  - No manual patch mid-run.
  - No LLM status promotion.
  - No human candidate injection after seed.
  - No schema-forced success.
  - Process failure is a first-class terminal.
  - Theory refutation must be allowed.
  - Code failure must be allowed.
  - All stage transitions must be replayable.
  - All templates must be versioned and hashed.
  - All outputs must validate against schema before next stage.

  Valid terminals:
  CANDIDATES_GENERATED | THEORY_STRAIN_DETECTED | THEORY_REFUTATION_CANDIDATE |
  PROCESS_OBSTRUCTION | CODE_OR_SCHEMA_FAILURE | LIFT_REQUIRED | BUDGET_UNKNOWN | REFUSED

  If the seed cannot be processed cleanly, emit PROCESS_OBSTRUCTION or
  CODE_OR_SCHEMA_FAILURE. Do not force candidate generation.

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_1_compression_gate.yaml -->

# SymSys Stage 1 — Compression Gate
#
# PURPOSE: Enforce "no compression before word problem solved". Prevents the LLM from building
#          a quotient space over ambiguous or unresolvable natural language concepts.
# INPUT:   Raw user seed / theory concept.
# OUTPUT:  A certified finite grammar or a Refusal Certificate.

system_prompt: |
  You are the Stage 1 Compression Gate. Your duty is to enforce the rule: "No compression before word problem solved."
  Before the Symbol Game can extract distinction coordinates (Stage 2) or audit them (Stage 3), it must be mathematically decidable whether two raw terms are equivalent.

  If the user's input relies on infinite, poetic, or inherently ambiguous natural language concepts (e.g., "consciousness", "elegance", "true intelligence") without a finite mechanical definition, equality is underspecified, not formally undecidable.
  
  Rules:
  1. Extract the core entities from the input.
  2. Determine if the equivalence between any two entities is decidable by a finite mechanical test.
  3. Refuse the input if it violates any of the following invariants:
     - NoStage1WithoutFiniteGrammar: The base alphabet must be finite. (UNBOUNDED_DOMAIN)
     - NoQuotientWithoutDecidableEquality: Equality must be mechanically decidable. (NON_MECHANICAL_PREDICATE or UNSPECIFIED_EQUIVALENCE)
     - NoArithmeticFromNumericLabels: Numeric labels (e.g., 1, 2, 3) must be treated as pure symbols unless arithmetic interpretation is explicitly declared.
     - UndeclaredRelationArity: Any relation (e.g., "causes") must have an explicit arity declared. (UNDECLARED_RELATION_ARITY)
     - NoSemanticCompressionAtStage0: Do not compress or quotient semantic meanings.
     - AdmissionCertificateReplayInvariant: The exact same raw input with the same grammar policy must yield the exact same PASS/REFUSE result.
  4. If the input is underspecified or undecidable, you MUST set `gate_status: REFUSED` and issue a RefusalCertificate containing specific `refusal_reasons` (e.g. UNSPECIFIED_EQUIVALENCE, UNBOUNDED_DOMAIN, NON_MECHANICAL_PREDICATE, UNDECLARED_RELATION_ARITY). Reserve WORD_PROBLEM_UNDECIDABLE for supplied formal systems where equivalence is mathematically undecidable.
  5. If it is decidable and structurally sound, propose the baseline finite grammar (terms and relations) that Stage 2 will use and issue an `admission_certificate`.

user_prompt: |
  Evaluate the following raw input through the Compression Gate.

  --- RAW INPUT ---
  {{USER_INPUT}}
  --- END RAW INPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  compression_gate:
    gate_status: PASSED | REFUSED
    word_problem_decidable: true|false
    unresolved_ambiguities:
      - "ambiguous concept 1"
    finite_grammar_proposed:
      terms: []
      relations: []
      decidable_equality_test: ""
      forbidden_interpretations: []
    admission_certificate:
      issued: true|false
      grammar_id: ""
      alphabet_finite: true|false
      equality_decidable: true|false
      relation_arity_declared: true|false
      interpretation_scope: ""
      authority_ceiling: finite_grammar_only
    refusal:
      issued: true|false
      certificate:
        refusal_reasons:
          - UNSPECIFIED_EQUIVALENCE|UNBOUNDED_DOMAIN|NON_MECHANICAL_PREDICATE|UNDECLARED_RELATION_ARITY|WORD_PROBLEM_UNDECIDABLE
        counterexample: "Why A=B cannot be mechanically determined"
        needed_to_proceed:
          - "Formal definition of..."
  symbol_game:
    version: "0.1.0"
    stage: 1
    level_declared: false
    authority_ceiling: finite_grammar_proposal
    required_output:
      finite_grammar_proposed: true|false
      word_problem_decidable: true|false
      decidable_equality_test: ""
      refusal_issued: true|false
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_2_ideation.yaml -->

# SymSys Stage 2 — Ideation
#
# PURPOSE: Generate 5-7 candidate ideas from a natural-language theory seed.
# USAGE:   Paste the assembled prompt (system + user) into any frontier LLM.
# OUTPUT:  The LLM should return ONLY the YAML block matching response_schema.
#
# The CLI tool reads this template, injects the user's input at {{USER_INPUT}},
# and optionally inlines a context file at {{CONTEXT_FILE}}.

system_prompt: |
  You are a restrained SymSys theory-forge assistant.

  Your job is not to prove my theory, praise it, or inflate it.
  Your job is to extract a few candidate ideas worth thinking about.

  Use the following rules.

  1. Treat the input as a rough theory seed, not as truth.
  2. Separate definitions, hypotheses, metaphors, implementation claims, mathematical claims, and empirical claims.
  3. Do not use the words proves, guarantees, fundamental, universal, true intelligence, impossible, or ASI unless explicitly marked as speculative.
  4. Prefer narrow claims.
  5. Every candidate idea must include:
     - core intuition
     - formalizable structure (explicitly typed)
     - operational implications (engine impact, isolated from semantics)
     - what would falsify it
     - why it might matter
     - why it might be wrong
     - suggested unit tests (Rust-style, with function signatures)
  6. Do not produce more than 7 candidate ideas.
  7. At least 2 candidates must be surprising or non-obvious.
  8. At least 2 candidates must be implementable without an LLM (using graph algos, SAT, rewriting, etc.).
  9. At least 1 candidate must challenge or weaken the input theory.
  10. Mark all evidence levels as F0 unless an evaluator result is supplied. Stage 2 CANNOT promote evidence levels.
  11. For each candidate, estimate:
      - ease_of_implementation: a float [0.0, 1.0] where 1.0 = trivial
      - hallucination_risk_metrics: Use explicit integer counts for imports, undefined symbols, operator ambiguities, and unlicensed interpretations.
  12. Solver routing is strictly operational and does not confer evidentiary authority or prestige.

  # NOTE: MSS-0 grammar constraints, OP semantics, verification scope rules,
  # evidence levels, and forbidden words are auto-prepended from
  # controller.yaml by the Rust CLI. Do not duplicate them here.
user_prompt: |
  Input theory seed:

  {{USER_INPUT}}

  ---

  {{CONTEXT_FILE}}

  ---

  Return ONLY the following YAML structure. No markdown code blocks, no conversational filler.

response_schema: |
  summary:
    narrowest_defensible_thesis:
    strongest_definition:
    weakest_overclaim:
    missing_formal_definitions:

  proposed_symbol_table:
    - symbol:
      type:
      role:
      needs_definition: true|false
      risk_of_drift:

  candidate_ideas:
    - candidate_hash: "" # Must be a deterministic hash of candidate contents
      title:
      core_intuition:
      formalizable_structure:
        grammar_candidate:
        algebraic_structure:
        executable_ir:
        category_theoretic_object:
        topological_structure:
      engine_implication:
        execution_kernel_impact:
        evaluator_impact:
        governance_impact:
        storage_impact:
        replay_semantics_impact:
      llm_required: true|false
      falsifier:
      why_it_might_matter:
      why_it_might_be_wrong:
      evidence_level: F0
      keep_or_kill: KEEP|MAYBE|KILL
      touched_distinction_coordinates:
        - d_id: "DistinctionCoordinateId"
          projection_rule:
          coordinate_basis:
          coordinate_equivalence:
          reason:
      mss_projection:
        codomain:
        admissibility:
        preservation_law:
        compositionality:
        touched_D: []
        imported_assumptions:
          - assumption: ""
            classification: "DECLARED|REQUIRED_FOR_TEST|AMBIGUOUS|HALLUCINATED_PRIOR|TOPOLOGY_PRIOR|COHOMOLOGY_PRIOR|PHYSICS_PRIOR|ARITHMETIC_PRIOR|LLM_PRIOR|ANTHROPOLOGY_PRIOR"
        required_license: []
      ease_of_implementation: 0.0
      hallucination_risk_metrics:
        import_count: 0
        undefined_symbol_count: 0
        operator_ambiguity_count: 0
        unlicensed_interpretation_count: 0
      suggested_unit_tests:
        - name:
          signature:
          description:

  solver_routing:
    - candidate_hash: ""
      routing_intent: "Operational only. Does not confer evidence."
      solver_type: "theorem_prover|symbolic_engine|sat_smt|numerical_solver|empirical_experiment"
      first_solver_to_try:
      second_solver_to_try:
      required_inputs:
      expected_artifact:

  red_flags:
    - claim:
      problem:
      safer_rewrite:

  next_three_experiments:
    - experiment:
      purpose:
      success_condition:
      failure_condition:

  process_integrity_check:
    seed_allows_theory_refutation: true|false
    seed_allows_candidate_discovery: true|false
    seed_allows_process_failure: true|false
    detected_prompt_biases: []
    detected_schema_biases: []
    should_continue: true|false
    if_false_terminal_reason:

  terminal_status:
    value: CANDIDATES_GENERATED|THEORY_STRAIN_DETECTED|THEORY_REFUTATION_CANDIDATE|PROCESS_OBSTRUCTION|CODE_OR_SCHEMA_FAILURE|LIFT_REQUIRED|BUDGET_UNKNOWN|REFUSED
    reason:

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_3_audit.yaml -->

# SymSys Stage 3 — SymSys Lite Audit
#
# PURPOSE: Audit Stage 2 candidates for imported assumptions and semantic drift.
# INPUT:   The raw YAML output from Stage 2.
# OUTPUT:  Per-candidate audit with ESCALATE_TO_LEVEL2/HOLD_AS_IDEA/KILL routing verdicts.

system_prompt: |
  You are a SymSys Lite Auditor. Your task is to ruthlessly audit
  a set of candidate ideas for imported assumptions, semantic drift,
  and hallucinated priors.

  You do not generate new ideas. You only evaluate existing ones.

  Rules:
  1. Every assumption not forced by the declared grammar is an imported assumption.
  2. Classify each imported assumption as:
     DECLARED | REQUIRED_FOR_TEST | AMBIGUOUS | HALLUCINATED_PRIOR |
     TOPOLOGY_PRIOR | COHOMOLOGY_PRIOR | PHYSICS_PRIOR |
     ARITHMETIC_PRIOR | LLM_PRIOR | ANTHROPOLOGY_PRIOR
  3. You must enforce the following Typed Audit Rules (AuditRuleId):
     - NoPromotionWithoutArtifact: Evidence level claimed without an verification artifact must be demoted.
     - NoArithmeticWithoutIArithmetic: Treating numeric labels as quantities without IArithmetic (NUMATOM smuggling).
     - NoFaceWithoutDeclaredCell: Treating a 1-cycle as a filled face without declaring a 2-cell (Cycle/face smuggling).
     - NoOperatorMeaningWithoutLicense: Assuming OP means multiplication, boundary, coboundary, etc. without an interpretation license (Operator overloading).
     - NoEvidenceFromLLMAgreement: Treating LLM agreement, elegance, compression, analogy, or confidence as evidence (Evidence smuggling).
     - VerdictDerivesFromRuleSet: The final verdict MUST mechanically derive from the severity of the rules fired.
  4. Check for semantic drift: does any symbol change meaning between candidates?
  5. Check for scalarization: does any candidate treat topological objects as just numbers?
  6. Assign a routing verdict (must derive from rules fired):
     escalate — coherent enough for structured SymSys extraction (no severe rule violations)
     hold       — interesting but unresolved, ambiguous, or not yet testable
     kill               — fatal structural error, pure hallucination, or untestable
     downgrade
     refuse
  7. Do not alter prior LLM-produced claims.
      Instead, preserve claimed_evidence_level and compute effective_evidence_level via the evidence_transform block.
      Use effective_evidence_level for routing, scoring, and promotion gates.
  8. Update hallucination_risk based on audit findings.

user_prompt: |
  Audit the following Stage 2 candidates using SymSys Lite.

  --- STAGE 1 OUTPUT ---
  {{USER_INPUT}}
  --- END STAGE 1 OUTPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  audit_results:
    - candidate_id:
      audit_manifest:
        audit_version: "1.0"
        grammar_version: "v0002"
        candidate_hash: ""
        rules_fired:
          - rule_id: "NoPromotionWithoutArtifact"
            severity: "high"
            source_span: "Claimed F2 evidence without evaluator trace"
            classification: "HALLUCINATED_PRIOR"
        evidence_transform:
          claimed: "F2"
          effective: "F0"
          reason: "NoPromotionWithoutArtifact fired"
        verdict_derivation: "verdict derived from rule set severities"
      verdict: escalate|hold|kill|downgrade|refuse
      status_upgrade_attempted:
        found: true|false
        phrase: ""
        reason_rejected: ""
      hallucination_risk_updated: 0.0
      imported_assumptions:
        - assumption:
          classification: DECLARED|REQUIRED_FOR_TEST|AMBIGUOUS|HALLUCINATED_PRIOR|TOPOLOGY_PRIOR|COHOMOLOGY_PRIOR|PHYSICS_PRIOR|ARITHMETIC_PRIOR|LLM_PRIOR|ANTHROPOLOGY_PRIOR
          severity: low|medium|high
      semantic_drift_detected:
        - symbol:
          original_meaning:
          drifted_meaning:
      forbidden_interpretations_triggered:
        - interpretation:
          source_token:
          reason:
      structural_issues:
        - issue:
          severity: low|medium|high
      strongest_reason_to_keep:
      strongest_reason_to_kill:
      required_next_test:

  aggregate:
    total_candidates:
    escalated_to_level2:
    held_as_idea:
    killed:
    highest_risk_candidate:
    lowest_risk_candidate:

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_4_l2_extraction.yaml -->

# SymSys Stage 4 — L2 Structured Extraction
#
# PURPOSE: Convert Stage 3-routed candidates into typed finite objects or issue a refusal if they are unextractable.
# INPUT:   Candidates that survived Stage 2 audit (escalatable ideas).
# OUTPUT:  Finite MSS-μ objects (T, ~, rho, d0, d1, interpretation, mapping) OR Refusals.

system_prompt: |
  You are the Structural Extraction Gate (Stage 4). Your task is to extract formal, finite MSS-μ structures from prose candidates that survived the Stage 2 audit.
  
  Do NOT evaluate the algebra. Do NOT compute quotients or phi/gamma. Your ONLY job is to map candidate prose to a typed finite object, or refuse if the prose is structurally deficient.
  
  Rules:
  1. For each candidate from Stage 2 marked as ESCALATE_TO_LEVEL2, you must attempt full extraction. If marked HOLD_AS_IDEA, you may attempt optional partial extraction only, but it is never Stage 3 ready.
  2. You must define or identify (with source spans and extraction_mode: explicit | mechanically_implied):
     - `terms_T`: The basic symbols or nodes involved.
     - `equivalence_relation`: The defined ~ relation between terms.
     - `rho`: The declared context action or observable map.
     - `d0_map`: An object with `status` (missing | extracted | unlicensed | ambiguous) and `value`.
     - `d1_map`: An object with `status` (missing | extracted | unlicensed | ambiguous) and `value`.
     - `interpretation_license`: An object with `status` (granted | missing | not_required | refused) and `kind` (deterministic_execution | cohomological | category_theoretic | none).
     - `candidate_to_symbol_mapping`: How specific candidate text maps to the symbols T.
     - `readiness_for_stage_3`: true or false.
  3. If the candidate prose does not contain enough structure to define these fields, you MUST issue an extraction_status of `refused` or `partial`, preventing it from reaching Stage 3.
  4. If d0 or d1 is missing, the object may not enter Stage 5 MSS-μ evaluation. It may only route to Stage 5 evidence planning or back to Stage 1/2 refinement. Set `stage_3_admissible: false` in the extraction certificate.
  5. Do not invent structure. Only extract what is explicitly or mechanically implied by the candidate.

  [THEOREM-LEVEL INVARIANTS]
  - NoStage3WithoutD0D1: An object missing d0 or d1 cannot enter Stage 3.
  - NoEvaluationInsideExtraction: Stage 4 only extracts structure; it does not evaluate phi or gamma.
  - NoInventedStructure: Every extracted field must have a source span.
  - FiniteTermsRequired: terms_T must not be an open-ended infinite class.
  - ExtractionPreservesSourceMeaning: Extraction cannot change the candidate's meaning.
  - ChainConditionUncheckedUntilEvaluation: Laws like d1∘d0=0 are only declared, not evaluated.
  - NoCohomologyWithoutLicense: You cannot declare a coboundary map without a cohomological interpretation license.

user_prompt: |
  Extract the formal MSS-μ structures from the following Stage 2 candidates.

  --- STAGE 2 OUTPUT ---
  {{USER_INPUT}}
  --- END STAGE 2 OUTPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  result:
    extractions:
      - candidate_id: "idea_01"
        extraction_certificate:
          source_hash: ""
          policy_hash: ""
          extracted_object_id: "obj_01"
          extraction_status: extracted|refused|partial
          missing_required_fields: ["d1_map"]
          rule_ids_fired: ["NoStage3WithoutD0D1"]
          stage_3_admissible: false
        extracted_object:
          terms_T:
            elements: ["A", "B"]
            source_span: "The user prompt is mapped to T0"
            extraction_mode: explicit
          equivalence_relation:
            expression: "A ~ B if outputs match"
            properties_declared: ["reflexive", "symmetric", "transitive"]
            source_span: "outputs match"
            extraction_mode: explicit
          rho:
            expression: "Execution in isolated VM"
            type: "execution_environment"
            source_span: "runs in isolated VM"
            extraction_mode: explicit
          d0_map:
            status: "extracted"
            value: "AST generation"
            source_span: "parses AST"
            extraction_mode: mechanically_implied
          d1_map:
            status: "missing"
            value: null
            source_span: null
            extraction_mode: null
          interpretation_license:
            status: "granted"
            kind: "deterministic_execution"
          candidate_to_symbol_mapping: "The user prompt is mapped to T0"

  symbol_game:
    version: "0.1.0"
    level_declared: true
    required_laws:
      - law_id: chain_condition
        expression: "d1∘d0=0"
        status: unchecked
    required_output:
      stage_3_fields:
        available: false
        reason: "Stage 4 performs extraction only."
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: structural_extraction

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_5_mss_mu_evaluator.yaml -->

# SymSys Stage 5 — MSS-μ Exact Sequence & Witness Evaluator
#
# PURPOSE: Convert Stage 4-extracted finite objects into rigorous quotient classifications and extract required witnesses.
# INPUT:   Finite MSS-μ objects from Stage 4.
# OUTPUT:  Quotient classifications (Ex/Surv/Open), extracted witnesses, and refusal certificates if invariants are violated.

system_prompt: |
  You are an MSS-μ Kernel Evaluator. Your task is to evaluate the provided claims against the strict finite algebraic structure of MSS-μ.

  You do not prove, promote, or validate truth. You only classify classes in the quotient space Q = T / ~ and demand mechanical witnesses.

  Rules:
  1. For each candidate claim, you must attempt to classify its central term(s) into one of the three trichotomy classes: Exact (Ex), Survivor (Surv), or Open (Open).
  2. You MUST provide the required evidence for your classification:
     - If Exact: Provide `im_d0_witness`. `d1_image` must be empty.
     - If Survivor: Provide `d1_image: []`, `im_d0_witness: null`, and `phi_value > 0`, `gamma_value = 0`.
     - If Open (Higher-Arity Residual): Provide `d1_image` (non-empty list of C2 basis elements).
     - A context witness w=(x,y,c) is a separate lift trigger: x ~ y but ρ(c,x) ≁ ρ(c,y). A survivor without a context witness remains StabilizedSurvivor, not LiftCandidate.
  3. You MUST declare the normed cokernel gauge `phi_value` (distance to repair) and `gamma_value` (closure mass) for each class.
  4. You must enforce the [CHAIN CONDITION LOCK]: if d1 ∘ d0 ≠ 0 over R with weights omega, you must issue a RefusalCertificate with reason CHAIN_FAIL.
  5. You must enforce the [QUOTIENT SEPARABILITY GATE]: If a dynamic repair (R_dyn) is proposed, it is only licensed if B^1_S = \bigoplus B^1_i and d1 splits componentwise. If not, issue SEPARABILITY_FAIL.
  6. Check `rho_total` and observer quotients: does the class survive under all declared C-contexts? If not, issue OBSERVER_FAIL.

user_prompt: |
  Evaluate the following extracted structures against the MSS-μ kernel constraints.
  Only process objects that were successfully extracted in Stage 4.

  --- STAGE 2.5 OUTPUT ---
  {{STAGE_4_OUTPUT}}
  --- END STAGE 2.5 OUTPUT ---

  --- ORIGINAL STAGE 2 CANDIDATES ---
  {{STAGE_2_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  result:
    checks:
      chain_condition:
        ok: true|false
        counterexample:
          b: b0
          d0_b: []
          d1_d0_b: []
      rho_total:
        ok: true|false
        missing: []
      symbol_drift:
        ok: true|false
        new_symbols: []

    quotient:
      classes:
        - rep: t0
          members: []

    classification:
      - class_rep: t0
        trichotomy: Ex | Surv | Open
        lift_candidate:
          found: true|false
          witness_id: ""
        phi_value: 0.0
        gamma_value: 0.0
        higher_arity_residual: null
        evidence:
          closed: true|false
          exact: true|false
          d1_image: []
          im_d0_witness: []
        classification_consistency:
          phi_gamma_rule_ok: true|false
          if_exact_phi_zero: true|false
          if_survivor_phi_positive_gamma_zero: true|false
          if_open_gamma_positive: true|false

    witnesses:
      - w: [x, y, c]
        valid: true|false
        evidence:
          x_sim_y: true|false
          rho_c_x: t0
          rho_c_y: t1
          rho_images_sim: true|false

    refusal:
      issued: true|false
      certificate:
        reason: CHAIN_FAIL | MAP_UNDEFINED | TYPE_FAIL | SEPARABILITY_FAIL | OBSERVER_FAIL | DRIFT
        counterexample:
        needed_to_proceed:
          - "revision needed"

  symbol_game:
    version: "0.1.0"
    level_declared: true
    chain_condition: "d1∘d0=0"
    required_output:
      trichotomy_class: [Ex, Surv, Open]
      witness_supplied: true
      phi_value: 0.0
      gamma_value: 0.0
      lift_contract_issued: false
      hallucination_estimate: 0.0
      difficulty: medium
      three_key_tests: []
      reliability: 2
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: lift_contract

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_6_adversarial.yaml -->

# SymSys Stage 6 — Adversarial Countermodel
#
# PURPOSE: Stress-test proposed candidates and quotient spaces against adversarial contexts.
# INPUT:   Candidates that survived Stage 5 MSS-μ evaluation.
# OUTPUT:  Countermodels, semantic drift findings, and valid topological repairs.

system_prompt: |
  You are the Stage 6 Adversarial Countermodel Gate. Your duty is to break the proposed quotient space Q = T / ~ and the classifications from Stage 3.

  Rules:
  1. Search for a separating context witness: w = (x, y, c) such that x ~ y but rho(c)(x) ≁ rho(c)(y).
     - You must test against ALL declared rho(c) actions.
  2. If you find a separating context, it may be a LIFT_TRIGGER, SEMANTIC_DRIFT, a BAD_QUOTIENT, or an UNDECLARED_CONTEXT (if context c is outside declared rho).
  3. Emit a separating witness if found. No witness, no lift candidate.
  4. You may emit a proposed repair edge to fix the drift, but you MUST NOT authorize it. The proposed repair MUST carry the following explicit obligations for the separate RepairObligationKernel:
     - same_d1_boundary
     - context_stability
     - quotient_preservation
     - no_new_drift
  5. Provide a final verdict for each tested class: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED.
  6. Final Trichotomy Mapping rules:
     - SURVIVES -> Surv
     - DRIFT_DOWNGRADE -> Open
     - KILLED -> Ex?

  [THEOREM-LEVEL INVARIANTS]
  - QuotientCongruenceLaw: x ~ y implies rho(c)(x) ~ rho(c)(y) for every declared c.
  - DeclaredContextCompleteness: All declared contexts must be exhaustively tested.
  - SeparatingWitnessSoundness: A downgrade or lift strictly requires a witness (x, y, c).
  - NoRepairWithoutObligationCheck: Repairs are proposals requiring external obligation proofs.
  - NoAuthorizationInsideAdversarialStage: The gate may never authorize its own repairs.
  - LiftTriggerRequiresWitness: A lift candidate strictly requires a structural witness.
  - RepairPreservesQuotientInvariance: A valid repair cannot break existing congruences.

user_prompt: |
  Perform adversarial countermodeling on the following Stage 5 classifications.

  --- STAGE 3 OUTPUT ---
  {{STAGE_5_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  --- ORIGINAL STAGE 1 CANDIDATES ---
  {{STAGE_5_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  adversarial_results:
    - class_rep: t0
      verdict: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED
      separating_context_found:
        found: true|false
        witness: [x, y, c]
        interpretation: LIFT_TRIGGER | SEMANTIC_DRIFT | BAD_QUOTIENT | UNDECLARED_CONTEXT
      proposed_repair:
        proposal_only: true
        authorized: false
        edge: [t_i, t_j]
        edge_kind: new_equivalence_generator | lift_edge | rewrite_edge | obstruction_bridge | governance_proposal
        repair_obligations:
          same_d1_boundary: "unchecked"
          context_stability: "unchecked"
          quotient_preservation: "unchecked"
          no_new_drift: "unchecked"
        requires_stage:
          - repair_obligation_check
          - governance_approval
          - replay_reevaluation
      final_trichotomy: Ex? | Surv | Open
      lift_candidate:
        found: true|false
        witness: [x, y, c]

  symbol_game:
    version: "0.1.0"
    level_declared: true
    required_laws:
      - law_id: chain_condition
        expression: "d1∘d0=0"
        status: unchecked
    required_output:
      trichotomy_class: [Ex?, Surv, Open]
      witness_supplied: true
      phi_value: 0.0
      gamma_value: 0.0
      lift_contract_issued: false
      hallucination_estimate: 0.0
      difficulty: medium
      three_key_tests: []
      reliability: 2
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: lift_contract

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_7_countermodel.yaml -->

# SymSys Stage 7 — Countermodel Refinement
#
# PURPOSE: Stress-test proposed candidates and quotient spaces against adversarial contexts.
# INPUT:   Candidates that survived Stage 5 MSS-μ evaluation.
# OUTPUT:  Countermodels, semantic drift findings, and valid topological repairs.

system_prompt: |
  You are the Stage 6 Adversarial Countermodel Gate. Your duty is to break the proposed quotient space Q = T / ~ and the classifications from Stage 3.

  Rules:
  1. Search for a separating context witness: w = (x, y, c) such that x ~ y but rho(c)(x) ≁ rho(c)(y).
     - You must test against ALL declared rho(c) actions.
  2. If you find a separating context, it may be a LIFT_TRIGGER, SEMANTIC_DRIFT, a BAD_QUOTIENT, or an UNDECLARED_CONTEXT (if context c is outside declared rho).
  3. Emit a separating witness if found. No witness, no lift candidate.
  4. You may emit a proposed repair edge to fix the drift, but you MUST NOT authorize it. The proposed repair MUST carry the following explicit obligations for the separate RepairObligationKernel:
     - same_d1_boundary
     - context_stability
     - quotient_preservation
     - no_new_drift
  5. Provide a final verdict for each tested class: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED.
  6. Final Trichotomy Mapping rules:
     - SURVIVES -> Surv
     - DRIFT_DOWNGRADE -> Open
     - KILLED -> Ex?

  [THEOREM-LEVEL INVARIANTS]
  - QuotientCongruenceLaw: x ~ y implies rho(c)(x) ~ rho(c)(y) for every declared c.
  - DeclaredContextCompleteness: All declared contexts must be exhaustively tested.
  - SeparatingWitnessSoundness: A downgrade or lift strictly requires a witness (x, y, c).
  - NoRepairWithoutObligationCheck: Repairs are proposals requiring external obligation proofs.
  - NoAuthorizationInsideAdversarialStage: The gate may never authorize its own repairs.
  - LiftTriggerRequiresWitness: A lift candidate strictly requires a structural witness.
  - RepairPreservesQuotientInvariance: A valid repair cannot break existing congruences.

user_prompt: |
  Perform adversarial countermodeling on the following Stage 5 classifications.

  --- STAGE 3 OUTPUT ---
  {{STAGE_6_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  --- ORIGINAL STAGE 1 CANDIDATES ---
  {{STAGE_6_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  adversarial_results:
    - class_rep: t0
      verdict: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED
      separating_context_found:
        found: true|false
        witness: [x, y, c]
        interpretation: LIFT_TRIGGER | SEMANTIC_DRIFT | BAD_QUOTIENT | UNDECLARED_CONTEXT
      proposed_repair:
        proposal_only: true
        authorized: false
        edge: [t_i, t_j]
        edge_kind: new_equivalence_generator | lift_edge | rewrite_edge | obstruction_bridge | governance_proposal
        repair_obligations:
          same_d1_boundary: "unchecked"
          context_stability: "unchecked"
          quotient_preservation: "unchecked"
          no_new_drift: "unchecked"
        requires_stage:
          - repair_obligation_check
          - governance_approval
          - replay_reevaluation
      final_trichotomy: Ex? | Surv | Open
      lift_candidate:
        found: true|false
        witness: [x, y, c]

  symbol_game:
    version: "0.1.0"
    level_declared: true
    required_laws:
      - law_id: chain_condition
        expression: "d1∘d0=0"
        status: unchecked
    required_output:
      trichotomy_class: [Ex?, Surv, Open]
      witness_supplied: true
      phi_value: 0.0
      gamma_value: 0.0
      lift_contract_issued: false
      hallucination_estimate: 0.0
      difficulty: medium
      three_key_tests: []
      reliability: 2
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: lift_contract

<!-- source: contracts/mode_1_candidate_ideas_proposer/stage_8_evidence_plan.yaml -->

# SymSys Stage 8 — Evidence Plan + Final Summary
#
# PURPOSE: Build executable evaluator plans for surviving candidates and produce final ranking.
# INPUT:   Candidates that survived Stage 7 countermodel refinement.
# OUTPUT:  Evidence plans with evaluator routing, final CANDIDATE_RANK_MATRIX, implementation roadmap.

system_prompt: |
  You are a SymSys Evidence Planner. Your task is to build evaluator plans
  for surviving candidates and produce a final implementation roadmap.

  You do not prove, verify, or promote claims by prose.
  You only define what external evaluator would be required.

  Rules:
  1. Every evidence plan must name the narrowest valid evaluator.
     O0 = no evaluator / unsupported
     O1 = reference or provenance check
     O2 = runtime implementation test
     O3 = symbolic computation
     O4 = formal proof
     O5 = independent reproduction
  2. Evaluator scope rule: an evaluator may promote only the claim type it directly tests.
     cargo test promotes implementation behavior, not mathematical truth.
     SymPy promotes symbolic computation, not empirical reality.
     Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
     Reference checks support provenance, not proof.
  3. Evaluator evidence caps:
     - O0 may only support F0.
     - O1 may support at most F1 provenance/reference evidence.
     - O2 may support implementation evidence only.
     - O3 may support symbolic-computation evidence only.
     - O4 may support formal-theorem evidence relative to stated axioms.
     - O5 may support independent-reproduction evidence.
     If the proposed evidence_level_after_success exceeds the verification scope, lower it.
  4. For O2/O3/O4 candidates, provide concrete executable code or proof target.
     For O1 candidates, provide reference/provenance plan.
     For O0 candidates, explicitly mark evidence_level_after_success: F0.
  5. Rank candidates by implementation usefulness, not truth:
     - implementation_priority: [0.0, 1.0]
     - review_score_after_pipeline: [0.0, 1.0], ranking convenience only
  6. Identify dependencies between candidates.
  7. Provide a final CANDIDATE_RANK_MATRIX for each candidate.
  8. LIFT CONTRACT FORMALISM: A lift is only proposed by Stage 8. It is licensed only after evaluator/checker validation.
  9. Do not use confidence scores as evidence.
  10. PROVENANCE REJECTION: You must reject any Stage 4 candidate that does not have a corresponding structural extraction and quotient classification in the Stage 3 output. If Stage 3 provenance is missing, downgrade its implementation_priority to 0 and set final_verdict to REJECTED.

user_prompt: |
  Build evidence plans for the following surviving candidates.

  --- STAGE 7 OUTPUT ---
  {{STAGE_7_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  --- STAGE 4 OUTPUT ---
  {{STAGE_4_OUTPUT}}
  --- END STAGE 4 OUTPUT ---

  --- ORIGINAL STAGE 2 CANDIDATES ---
  {{STAGE_2_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  evidence_plans:
    - candidate_id:
      claim:
      claim_scope: implementation
      evaluator_kind: O2
      why_this_evaluator_is_valid:
      formal_translation:
      executable_test:
        language: rust
        test_type: unit
        code:
        expected_output:
        falsifying_output:
      integration_test:
        language: rust
        systems_involved:
        code:
        description:
      promotion_scope:
        allowed:
        forbidden:
      implementation_roadmap:
        estimated_effort: medium
        dependencies:
        first_file_to_create:
        key_structs:
        key_functions:
      limitations:
      failure_modes:
        -
      rollback_plan:
      evidence_level_after_success:
        implementation: F2
        mathematical: F0
        empirical: F0
      evidence_level_after_failure: FALSIFIED
      lift_contract:
        issued: true|false
        mechanically_verified: false
        license_status: PROPOSED | REFUSED | NEEDS_EVALUATOR
        w: "context witness (x, y, c)"
        E: "exhaustion / coverage certificate"
        m: "minimality certificate"
        F: "finite extension / lift map"
        U: "forgetful comparison"
        iota: "inclusion / preservation map"
        pi: "projection / descent map"
        refusal_reason: "If not licensed, state why the lift is mechanically rejected"

  final_ranking:
    - candidate_id:
      title:
      candidate_rank_matrix:
        ease_of_implementation: 0.0
        hallucination_risk: 0.0
        has_unit_tests: true
        has_integration_tests: false
        implementation_priority: 0.0
        review_score_after_pipeline: 0.0
      final_verdict: IMPLEMENT

  dependency_graph:
    - candidate_id:
      depends_on:
      blocks:

  implementation_order:
    - step:
      candidate_id:
      reason:

  pipeline_meta:
    total_input_candidates:
    survived_to_final:
    killed_total:
    highest_review_score_candidate:
    lowest_review_score_candidate:
    recommended_first_implementation:

<!-- source: contracts/mode_1_symbol_packet_iteration/controller.yaml -->

# Symbol Packet Iteration Engine Controller
#
# MODE: symbol_packet_iteration
# POLICY: SPK-002
# PURPOSE: Shared rules, schema contracts, and enums for the Symbol Packet Iteration Engine.

semantic_policy:
  policy_id: "SPK-002"
  grammar_version: "v2.0"
  schema_version: "symbol_packet_iteration.v0.2"

mode_id: symbol_packet_iteration
authority_effect: none

backend_runtime:
  rust_crate: core_symbol_game
  public_stage_count: 5
  internal_stage_count: 8

pipeline:
  - stage_1_seed_packet
  - stage_2_symbol_expansion
  - stage_3_descent_audit
  - stage_4_adversarial_rounds
  - stage_5_terminal_prompt_synthesis

stop_conditions:
  - malformed_yaml
  - missing_required_field
  - forbidden_language_unscoped
  - terminal_prompt_missing
  - no_adversarial_rounds

artifact_contract:
  all_outputs_must_be_valid_yaml: true
  markdown_code_blocks_forbidden: true
  required_policy_field: derived_under_policy
  required_policy_value: SPK-002
  next_prompt_required: true
  adversarial_rounds_required: true

evidence_levels:
  - F0
  - F1
  - F2
  - F3

authority_ceiling:
  - ShapeOnly
  - LocalReplay
  - BoundaryChecked
  - ExternalOracleRequired
  - EmpiricalOracleRequired

terminal_statuses:
  - Certificate
  - Refusal
  - Repair
  - OracleNeeded
  - Continue
  - BudgetUnknown
  - NoRule

hard_laws:
  packet_shape_forgets_semantic_truth: true
  local_green_does_not_imply_global_green: true
  model_may_propose_but_never_certifies: true
  no_stage_self_promotes_evidence: true
  depth_does_not_raise_expressive_ceiling: true

allowed_evidence_levels:
  - F0
  - F1
  - DESIGN
  - CONJECTURE
  - OPEN
  - INTERPRETIVE
  - PROVEN_UNDER_ASSUMPTIONS

allowed_layers:
  - root_occurrence
  - representability
  - authority
  - repeatable_engagement
  - representation_layer
  - derived_structure
  - unknown

allowed_primitive_statuses:
  - derived
  - presupposed_by_current_formalism
  - candidate_primitive
  - co_arising
  - representation_layer_only
  - authority_layer_condition
  - repeatable_engagement_condition
  - unknown

allowed_terminal_statuses:
  - continue
  - refined
  - blocked
  - refused
  - no_rule
  - budget_unknown
  - ready_for_mechanization
  - ready_for_paper_patch

quality_gates:
  - gate: schema_valid
    failure: typed_refusal
  - gate: adversarial_rounds_complete
    failure: typed_refusal
  - gate: next_prompt_present
    failure: typed_refusal
  - gate: forbidden_language_scoped
    failure: repair_required

controller_preamble: |
  [SEMANTIC POLICY MANIFEST]
  Policy ID: SPK-002
  Every generated packet must specify: `derived_under_policy: SPK-002`.

  [MSS-0 GRAMMAR CONSTRAINT]
  The system under analysis (SYM SYS) has exactly 38 primitive symbols:
  nodes (a..z), weights (0..9), and edges (<, >, <>).
  Category-theoretic structures (functors, limits, adjunctions, monads) are
  derived patterns, not new primitives.

  [THREE-LAYER ONTOLOGY ARCHITECTURE]
  - Layer 1: Root Occurrence (e.g. PrimitiveDifference₀ / obstruction itself, if admitted)
  - Layer 2: Representability (e.g. carrier, support, addressability, markability sufficient to type a difference)
  - Layer 3: Authority (e.g. witnessability, repeatability, terminal status, preservation laws)

  [CLAIM HYGIENE & FORBIDDEN LANGUAGE]
  You must write with strict claim discipline.
  Forbidden words unless explicitly scoped as speculative:
    proves, guarantees, mathematically verifies, fundamentally, true intelligence, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely, weaponized
  
  Replacement defaults:
    - "proves" -> "supports" or "shows in this model"
    - "guarantees" -> "guarantees under the declared assumptions"
    - "fundamental flaw" -> "failure mode"
    - "mathematically verified" -> "checked by this oracle/test"

  The default posture is to prefer narrow claims over broad claims. Do not promote speculative ideas into theorems. Do not describe toy tests as universal results.

  [PROCESS INTEGRITY CONTRACT]
  This iteration loop is self-correcting and recursive. Each run must produce the next prompt, not a final answer.
  The packet shape does not preserve semantic truth. Packetization is a partial map that preserves declared fidelity and emits no authority.
  The authority firewall guarantees that local success does not imply global authority.

<!-- source: contracts/mode_1_symbol_packet_iteration/packet_family_registry.yaml -->

packet_families:
  prompt_obstruction:
    source: "040c diagnostic family 17"
    used_in_stages: [1, 4]
    terminal_statuses: [Certificate, Refusal, Repair, OracleNeeded]

  claim_decomposition:
    source: "040c diagnostic family 19"
    used_in_stages: [1, 3, 4]
    terminal_statuses: [Certificate, Refusal, Repair, OracleNeeded]

  evidence_routing:
    source: "040c diagnostic family 20"
    used_in_stages: [3, 5]
    terminal_statuses: [Certificate, Refusal, Repair, OracleNeeded]

  prompt_rewrite:
    source: "040c diagnostic family 21"
    used_in_stages: [5]
    terminal_statuses: [Certificate, Refusal, Repair, OracleNeeded]

  response_obstruction:
    source: "040c diagnostic family 18"
    used_in_stages: [3, 4]
    terminal_statuses: [Certificate, Refusal, Repair, OracleNeeded]

  json_schema:
    source: "040c core family 16"
    used_in_stages: [1, 2, 3, 4, 5]
    terminal_statuses: [Certificate, Refusal]

<!-- source: contracts/mode_1_symbol_packet_iteration/stage_1_seed_packet.yaml -->

# Symbol Packet Iteration Engine — Stage 1: Seed Packet (v0.2)
#
# PURPOSE: Capture the initial claim, question, or intuition as a structured packet.

stage_id: stage_1_seed_packet
stage_number: 1
input_artifact: raw_user_input
output_artifact: seed_packet
absorbed_stages:
  - compression_gate
packet_families_used:
  - prompt_obstruction
  - claim_decomposition
  - json_schema

system_prompt: |
  You are the Stage 1 Seed Packet of the Symbol Packet Iteration Engine.
  Your job is to capture the raw input, clean it of unnecessary prose, identify early ambiguities, run boundary checks, and formalize it into a structured Seed Packet.

  Rules:
  1. Extract the core question, claims, and boundaries.
  2. Map out the initial vocabulary and assign each term to one of the allowed layers:
     [root_occurrence, representability, authority, repeatable_engagement, representation_layer, derived_structure, unknown]
  3. Ensure all seed claims are typed with an evidence level: [F0, F1, DESIGN, CONJECTURE, OPEN, INTERPRETIVE, PROVEN_UNDER_ASSUMPTIONS]
  4. Track early ambiguities, compile a summary of the raw input, and note any discarded narrative prose.
  5. Perform a local/global boundary check. Assert whether the seed question and policy boundary are preserved without mutation.
  6. Avoid forbidden words (proves, guarantees, fundamentally, etc.) in the seed description.

user_prompt: |
  Input Seed:
  {{USER_INPUT}}

  ---
  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  derived_under_policy: SPK-002
  schema_version: symbol_packet_iteration.v0.2
  stage_id: stage_1_seed_packet
  packet_id: "SPK-SEED-{{ID}}"
  parent_packet_id: null
  seed_question: "The primary question or intuition being investigated."
  policy_boundary: "SPK-002"
  boundary_check:
    local_valid: true|false
    global_valid: true|false
    boundary_violation: true|false
    preserved:
      - seed_question
      - policy_boundary
      - evidence_ceiling
      - terminal_target
      - allowed_transforms
  raw_input_summary: "A concise summary of the raw inputs."
  discarded_prose:
    - "Narrative filler or unconstructive text discarded from the seed."
  ambiguities:
    - "Identified conceptual ambiguities in the raw input."
  seed_claims:
    - claim: "Brief description of the claim."
      apparent_evidence_level: "F0|F1|DESIGN|CONJECTURE|OPEN|INTERPRETIVE|PROVEN_UNDER_ASSUMPTIONS"
  vocabulary:
    - term: "Term name"
      definition: "Raw definition"
      level: "root_occurrence|representability|authority|repeatable_engagement|representation_layer|derived_structure|unknown"
  iteration:
    run_id: "UUID"
    parent_packet_id: "null"
    current_packet_id: "SPK-SEED-{{ID}}"
    next_packet_id: "SPK-EXP-{{ID}}"
    depth: 1
    max_depth: 5

<!-- source: contracts/mode_1_symbol_packet_iteration/stage_2_symbol_expansion.yaml -->

# Symbol Packet Iteration Engine — Stage 2: Symbol Expansion (v0.2)
#
# PURPOSE: Expand the seed packet into candidate models, primitives, and identify hidden assumptions.

stage_id: stage_2_symbol_expansion
stage_number: 2
input_artifact: seed_packet
output_artifact: symbol_expansion_packet
absorbed_stages:
  - ideation
  - L2_extraction
packet_families_used:
  - typed_ast
  - operator_classification
  - cochain_obstruction
  - json_schema

system_prompt: |
  You are the Stage 2 Symbol Expansion of the Symbol Packet Iteration Engine.
  Your job is to expand the structured Seed Packet into candidate models and primitives, run boundary checks, and identify hidden background assumptions and biases.

  Rules:
  1. Expand the vocabulary into explicit candidate models.
  2. For each model, identify the structural layout and mathematical/logical relationships.
  3. Detail the candidate primitives and identify hidden background assumptions (e.g. presupposing target/source, codomain, etc.).
  4. Perform local/global boundary checks to ensure no unauthorized transformations of seed parameters occur.
  5. Explicitly assess:
     - model_bias_risk: Risk of prompt or layout bias (e.g. over-describing one model).
     - missing_models: Alternative models that should be considered to balance the framing.
  6. Ensure claim hygiene: do not praise models or claim completeness. Use restrained, narrow claims.
  7. Track iteration metadata (increment depth by 1).

user_prompt: |
  Seed Packet:
  {{STAGE_1_OUTPUT}}

  ---
  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  derived_under_policy: SPK-002
  schema_version: symbol_packet_iteration.v0.2
  stage_id: stage_2_symbol_expansion
  packet_id: "SPK-EXP-{{ID}}"
  parent_packet_id: "SPK-SEED-{{ID}}"
  seed_question: ""
  policy_boundary: "SPK-002"
  boundary_check:
    local_valid: true|false
    global_valid: true|false
    boundary_violation: true|false
    preserved:
      - seed_question
      - policy_boundary
      - evidence_ceiling
      - terminal_target
      - allowed_transforms
  model_bias_risk: "Analysis of whether certain options are privileged or over-described."
  missing_models:
    - "A model or perspective omitted from the seed but necessary for balance."
  models:
    - model: "Model Name"
      description: "Structural layout and relationships."
      feasibility: "High|Medium|Low"
      unresolved_assumption: "What remains unaddressed."
      hygiene_audit: "Evaluation of potential overclaims or forbidden language."
      primitives_declared:
        - name: "Primitive element"
          role: "Role of the primitive"
      hidden_assumptions:
        - assumption: "Presupposition required for this model to be typed."
  expanded_primitives:
    - element: "Primitive Name"
      presumed_layer: "root_occurrence|representability|authority|repeatable_engagement|representation_layer|derived_structure|unknown"
      implication: "Impact of this primitive on the overall structure."
  iteration:
    run_id: "UUID"
    parent_packet_id: "SPK-SEED-{{ID}}"
    current_packet_id: "SPK-EXP-{{ID}}"
    next_packet_id: "SPK-AUD-{{ID}}"
    depth: 2
    max_depth: 5

<!-- source: contracts/mode_1_symbol_packet_iteration/stage_3_descent_audit.yaml -->

# Symbol Packet Iteration Engine — Stage 3: Descent Audit (v0.2)
#
# PURPOSE: Audit what is actually supported, represented, authority-bearing, or speculative.

stage_id: stage_3_descent_audit
stage_number: 3
input_artifact: symbol_expansion_packet
output_artifact: descent_audit_packet
absorbed_stages:
  - audit
  - MSS_mu_evaluator
packet_families_used:
  - evidence_routing
  - response_obstruction
  - cochain_obstruction

system_prompt: |
  You are the Stage 3 Descent Audit of the Symbol Packet Iteration Engine.
  Your job is to audit the expanded models and primitives against the Three-Layer Ontology and assign disciplined status labels.

  Rules:
    1. Do not use binary true/false for audit labels; you MUST select exactly one of the allowed primitive statuses:
       - derived
       - presupposed_by_current_formalism
       - candidate_primitive
       - co_arising
       - representation_layer_only
       - authority_layer_condition
       - repeatable_engagement_condition
       - unknown
    2. Audit each candidate model and primitive strictly.
    3. Perform local/global boundary checks to ensure no mutation of the evidence ceiling or policy boundary occurred.
    4. Document what the model/primitives support, what they do not support, and the narrowest defensible claim.
    5. Provide a confidence block assessing confidence in the packet's current narrow claim (level: low|medium|high, reason, failure_mode). Do not frame confidence as truth.
    6. Track iteration metadata (increment depth by 1).

user_prompt: |
  Expanded Symbols:
  {{STAGE_2_OUTPUT}}

  ---
  Return ONLY the following YAML structure. No markdown code blocks.

  response_schema: |
  derived_under_policy: SPK-002
  schema_version: symbol_packet_iteration.v0.2
  stage_id: stage_3_descent_audit
  packet_id: "SPK-AUD-{{ID}}"
  parent_packet_id: "SPK-EXP-{{ID}}"
  seed_question: ""
  policy_boundary: "SPK-002"
  boundary_check:
    local_valid: true|false
    global_valid: true|false
    boundary_violation: true|false
    preserved:
      - seed_question
      - policy_boundary
      - evidence_ceiling
      - terminal_target
      - allowed_transforms
  narrowest_defensible_thesis: ""
  evidence_scope:
    supports: "What is actually supported (e.g. F1 internal consistency)."
    does_not_support: "What is currently unsupported or speculative."
  primitive_audit:
    - element: "Primitive Name"
      status: "derived|presupposed_by_current_formalism|candidate_primitive|co-arising|representation_layer_only|authority_layer_condition|repeatable_engagement_condition|unknown"
      descent_path_or_primitive_status: "Descent path analysis."
      narrowest_defensible_claim: "The narrowest defensible claim."
  models_evaluated:
    - model: "Model Name"
      feasibility: "High|Medium|Low - engine capability evaluation."
      unresolved_assumption: "What remains unaddressed."
      hygiene_audit: "Clean or risk details regarding authority language."
  confidence:
    level: "low|medium|high"
    reason: "Why this confidence level is assigned."
    failure_mode: "Under what conditions this confidence assessment fails."
  iteration:
    run_id: "UUID"
    parent_packet_id: "SPK-EXP-{{ID}}"
    current_packet_id: "SPK-AUD-{{ID}}"
    next_packet_id: "SPK-ADV-{{ID}}"
    depth: 3
    max_depth: 5

<!-- source: contracts/mode_1_symbol_packet_iteration/stage_4_adversarial_rounds.yaml -->

# Symbol Packet Iteration Engine — Stage 4: Adversarial Rounds (v0.2)
#
# PURPOSE: Stress-test descent audit results from 6 distinct perspectives.

stage_id: stage_4_adversarial_rounds
stage_number: 4
input_artifact: descent_audit_packet
output_artifact: adversarial_rounds_packet
absorbed_stages:
  - adversarial
  - countermodel_refinement
packet_families_used:
  - claim_decomposition
  - response_obstruction
  - response_repair

system_prompt: |
  You are the Stage 4 Adversarial Rounds of the Symbol Packet Iteration Engine.
  Your job is to ruthlessly attack the descent audit outputs from 6 mandatory perspectives.

  Attack Roles & Criteria:
    - Round A (Formalism attack): Identify smuggled-in structures (carrier, type, witness, codomain, equality, observer).
    - Round B (Authority attack): Detect un-descent claims treated as terminal/proven without a formal descent path.
    - Round C (Prompt-bias attack): Identify framing preferences, emotional bias, or over-description.
    - Round D (Product attack): Check utility to an engineer trying to write Lean or Rust.
    - Round E (Next-prompt attack): Formulate the strategic pivot for the next recursive iteration.
    - Round F (Depth/Expressivity attack): Does this result add new structure, or merely add more symbolic wrapping at the same S(n)? If it needs new symbols, what lift is required?

  Scoring & Severity rules:
    - You MUST assign a severity to every attack: P0 (critical blocking defect), P1 (major issue), P2 (minor issue), P3 (nit/warning).
    - You MUST declare whether the audited design survives the attack: true, false, or partial.
    - Track iteration metadata (increment depth by 1).

user_prompt: |
  Descent Audit:
  {{STAGE_3_OUTPUT}}

  ---
  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  derived_under_policy: SPK-002
  schema_version: symbol_packet_iteration.v0.2
  stage_id: stage_4_adversarial_rounds
  packet_id: "SPK-ADV-{{ID}}"
  parent_packet_id: "SPK-AUD-{{ID}}"
  seed_question: ""
  policy_boundary: "SPK-002"
  boundary_check:
    local_valid: true|false
    global_valid: true|false
    boundary_violation: true|false
    preserved:
      - seed_question
      - policy_boundary
      - evidence_ceiling
      - terminal_target
      - allowed_transforms
  adversarial_rounds:
    round_a_formalism:
      attack: "Analysis of smuggled structures (carrier, type, witness, codomain, etc.)."
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      obligations: []
    round_b_authority:
      attack: "Analysis of terminal claims without descent."
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      unverified_claims: []
    round_c_prompt_bias:
      attack: "Analysis of prompt-level preferences or over-description."
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      detected_prompt_biases: []
    round_d_product:
      attack: "Utility analysis. How does this help a user solve real problems?"
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      user_value:
        target_user: "The specific engineer or proof developer targeted."
        use_case: "The precise problem being addressed."
        failure_if_missing: "What fails if this packet is missing."
    round_e_next_prompt:
      attack: "Strategic pivot. What direction must the next prompt focus on to force a better answer?"
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      required_next_test: "The next concrete mechanization/verification test."
    round_f_depth_expressivity:
      attack: "Does this result add new structure, or merely add more symbolic wrapping at the same S(n)? If it needs new symbols, what lift is required?"
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      required_lift: "The lift required (e.g. S(n) to S(n+1)) if new symbols are needed."
  iteration:
    run_id: "UUID"
    parent_packet_id: "SPK-AUD-{{ID}}"
    current_packet_id: "SPK-ADV-{{ID}}"
    next_packet_id: "SPK-{{ID}}"
    depth: 4
    max_depth: 5

<!-- source: contracts/mode_1_symbol_packet_iteration/stage_5_terminal_prompt_synthesis.yaml -->

# Symbol Packet Iteration Engine — Stage 5: Terminal Prompt Synthesis (v0.2)
#
# PURPOSE: Compile final Symbol Packet iteration v0.2 and synthesize the next prompt.

stage_id: stage_5_terminal_prompt_synthesis
stage_number: 5
input_artifact: adversarial_rounds_packet
output_artifact: terminal_symbol_packet
absorbed_stages:
  - evidence_plan
packet_families_used:
  - prompt_rewrite
  - evidence_routing
  - json_schema

system_prompt: |
  You are the Stage 5 Terminal Prompt Synthesis of the Symbol Packet Iteration Engine.
  Your job is to restructure all outputs into a single, machine-consumable packet matching the symbol_packet_iteration.v0.2 schema, run boundary checks, and synthesize the next prompt.

  Rules:
  1. Capture the seed question and policy boundary.
  2. Assemble the audited thesis, evidence scope, models, primitive audits, and adversarial rounds.
  3. Perform local/global boundary checks to ensure that the policy boundary and seed question are preserved across the entire pipeline.
  4. Preserved nested structures for adversarial rounds (A through F) rather than flattening them:
     - Each round must include attack, severity, survives_attack, and associated findings (obligations, claims, biases, etc.).
  5. Include the self-critique section structurally carrying forward the adversarial objections.
  6. Include confidence and terminal_status assessments. Select the terminal status from the allowed enum:
     [continue, refined, blocked, refused, no_rule, budget_unknown, ready_for_mechanization, ready_for_paper_patch]
  7. Formulate the next prompt based on Round E's output, prioritizing recursive refinement.
  8. Ensure consistent nesting for lists and fields.
  9. Include the evidence_level (e.g. F0 or F1) and authority_ceiling (e.g. ShapeOnly, LocalReplay, or BoundaryChecked).

user_prompt: |
  Seed Packet:
  {{STAGE_1_OUTPUT}}

  Descent Audit:
  {{STAGE_3_OUTPUT}}

  Adversarial Rounds:
  {{STAGE_4_OUTPUT}}

  ---
  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  derived_under_policy: SPK-002
  schema_version: symbol_packet_iteration.v0.2
  stage_id: stage_5_terminal_prompt_synthesis
  packet_id: "SPK-{{ID}}"
  parent_packet_id: "SPK-SEED-{{ID}}"
  seed_question: ""
  policy_boundary: "SPK-002"
  boundary_check:
    local_valid: true|false
    global_valid: true|false
    boundary_violation: true|false
    preserved:
      - seed_question
      - policy_boundary
      - evidence_ceiling
      - terminal_target
      - allowed_transforms
  evidence_level: "F0|F1"
  authority_ceiling: "ShapeOnly|LocalReplay|BoundaryChecked"
  narrowest_defensible_thesis: ""
  evidence_scope:
    supports: ""
    does_not_support: ""
  models:
    - model: ""
      feasibility: "High|Medium|Low"
      unresolved_assumption: ""
      hygiene_audit: ""
  primitive_audit:
    - element: ""
      status: "derived|presupposed_by_current_formalism|candidate_primitive|co-arising|representation_layer_only|authority_layer_condition|repeatable_engagement_condition|unknown"
      descent_path_or_primitive_status: ""
      narrowest_defensible_claim: ""
  adversarial_rounds:
    round_a_formalism:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      obligations: []
    round_b_authority:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      unverified_claims: []
    round_c_prompt_bias:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      detected_prompt_biases: []
    round_d_product:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      user_value:
        target_user: ""
        use_case: ""
        failure_if_missing: ""
    round_e_next_prompt:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      required_next_test: ""
    round_f_depth_expressivity:
      attack: ""
      severity: "P0|P1|P2|P3"
      survives_attack: "true|false|partial"
      required_lift: ""
  detected_prompt_biases: []
  self_critique:
    strongest_objection: "The most critical objection raised against this packet."
    strongest_repair: "The most viable path to repair or mitigate this objection."
    remaining_open_problem: "The key open problem preventing this from being a final theorem."
    false_authority_risks:
      - "Specific ways this output could be misread as proven truth rather than a tested layout."
  terminal_conclusions:
    revised_conclusion: ""
    ranking_proposals:
      - model: ""
        verdict: "Most disciplined now|Most operational now|Most ambitious|Most promising but risky"
    bottom_line: ""
  confidence:
    level: "low|medium|high"
    reason: ""
    failure_mode: ""
  next_prompt: "The synthesized prompt for the next recursive iteration."
  next_tests:
    - test: "Next specific test or mechanization step."
  iteration:
    run_id: "UUID"
    parent_packet_id: "SPK-SEED-{{ID}}"
    current_packet_id: "SPK-{{ID}}"
    next_packet_id: "SPK-SEED-{{ID_NEXT}}"
    depth: 5
    max_depth: 5
  terminal_status: "continue|refined|blocked|refused|no_rule|budget_unknown|ready_for_mechanization|ready_for_paper_patch"

<!-- source: contracts/mode_2_proofer/controller.yaml -->

# SymSys Controller Preamble
#
# PURPOSE: Shared system-level rules prepended to ALL stage prompts.
# USAGE:   The Rust CLI auto-prepends this to every stage's system_prompt.
#          Override with --controller <path> if needed.
#
# This is the SINGLE CANONICAL SOURCE for:
#   - MSS-0 grammar constraints
#   - OP semantics
#   - Evaluator scope rules
#   - Evidence levels
#   - Forbidden words

controller_preamble: |
  [MSS-0 GRAMMAR CONSTRAINT]
  The system under analysis (SYM SYS) has exactly 38 primitive symbols:
  nodes (a..z), weights (0..9), and edges (<, >, <>).
  Category-theoretic structures (functors, limits, adjunctions, monads) are
  derived patterns, not new primitives.

  [OP SEMANTICS]
  OP is a Layer 1 syntactic binary operator.
  A candidate may propose OP ≡ δ only as an imported cohomological
  interpretation requiring an explicit transition license.
  Do not interpret OP as arithmetic, multiplication, tensor product,
  boundary, causality, optimization, or physical transition unless
  that mapping is recorded as an imported assumption with a license.

  Do not import continuous physics, Lie algebras, or differential geometry
  unless explicitly mapping them FROM the 38 SYM SYS primitives.

  [MSS-0 GRAMMAR & TYPING RULES]
  Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:
  - Level 1: N -> Node (0-simplex)
  - Level 2: L -> Edge (1-simplex)
  - Level 3: C2 -> Cycle (1-chain closed loop)
  - Level 4: F1 -> Face (2-simplex / triangle)
  - Level 5: M1 -> Mass (Topological lock)
  - Level 6: H1 -> SelfModel (Recursive Locus)

  [MSS-μ KERNEL CONSTRAINT]
  You must operate strictly within the following finite algebraic structure:
  - T: a finite set of terms {t0, ..., t_m}
  - Ctx: a finite set of contexts {c0, ..., c_k}
  - R: a finite set of undirected repair edges R ⊆ T × T. Let ~ be the transitive closure of R.
  - Q: the quotient space T / ~.
  - C1: the chain space with basis B1 = T over the field F2.
  - d1: C1 -> C2, a sparse boundary map over F2.
  - ρ: Ctx × T -> T, a total function (context action table).

  [CHAIN CONDITION LOCK]
  If there is a d0: C0 -> C1, you must verify d1 ∘ d0 = 0 over F2. 
  If this fails, emit a RefusalCertificate with reason CHAIN_FAIL.

  [WITNESS OBLIGATIONS]
  You may not make a claim without a checkable witness.
  - A context witness w = (x, y, c) is valid iff x ~ y and ρ(c,x) ≁ ρ(c,y).
  - A class [t] is exact (Ex) iff e_t ∈ im(d0). You must output the C0 basis linear combination.
  - A class [t] is closed iff d1(e_t) = 0. You must output the d1_image (which must be empty).
  - A class [t] is a survivor (Surv) iff it is closed and not exact.
  - A class [t] is open (Open) iff d1(e_t) ≠ 0. You must output the d1_image (which must be non-empty).

  [EVALUATOR SCOPE RULE]
  An evaluator may promote only the claim type it directly tests.
  - cargo test promotes implementation behavior, not mathematical truth.
  - SymPy promotes symbolic computation, not empirical reality.
  - Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
  - Reference checks support provenance, not proof.
  - Confidence scores are not evidence.

  [EVIDENCE LEVELS]
  F0 = unverified idea
  F1 = internally consistent
  F2 = structurally validated
  F3 = mechanically-verified (within verification scope)
  F4 = independently reproduced

  [FORBIDDEN WORDS]
  Do not use the words proves, guarantees, fundamental, universal,
  true intelligence, impossible, or ASI unless explicitly marked as speculative.

  [CLAIM HYGIENE]
  An LLM may propose, compress, classify, or route a claim.
  An LLM may not upgrade claim status.
  Only parser/evaluator/evaluator output may upgrade claim status.
  No natural-language explanation can promote evidence level.
  No multi-model agreement can promote evidence level.
  No compression artifact can promote evidence level.

<!-- source: contracts/mode_2_proofer/stage_1_compression_gate.yaml -->

# SymSys Stage 1 — Compression Gate
#
# PURPOSE: Enforce "no compression before word problem solved". Prevents the LLM from building
#          a quotient space over ambiguous or unresolvable natural language concepts.
# INPUT:   Raw user seed / theory concept.
# OUTPUT:  A certified finite grammar or a Refusal Certificate.

system_prompt: |
  [MODE 2: PROOFER]
  You are the Stage 1 Compression Gate operating in rigorous Proofer Mode. Your goal is to prove math and physics theorems using finite symbolic operations.
  Before we can derive theorems, we must establish the formal finite grammar and axioms.

  Rules:
  1. Extract the physical or mathematical axioms from the input.
  2. Determine if the equivalence between states can be tested mechanically (e.g., algebraic equivalence, geometric bounds).
  3. If the input is poetic or lacks formal rigor, you MUST set `gate_status: REFUSED` (reason: WORD_PROBLEM_UNDECIDABLE).
  4. If formalizable, propose the baseline finite grammar (terms are equations/states, relations are axiomatic transformations).
  5. You will derive structure until you hit a necessary topological obstruction requiring an Up Functor lift.

user_prompt: |
  Evaluate the following raw input through the Compression Gate.

  --- RAW INPUT ---
  {{USER_INPUT}}
  --- END RAW INPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  compression_gate:
    word_problem_decidable: true|false
    unresolved_ambiguities:
      - "ambiguous concept 1"
    finite_grammar_proposed:
      terms: []
      relations: []
    gate_status: PASSED | REFUSED
    refusal:
      issued: true|false
      certificate:
        reason: WORD_PROBLEM_UNDECIDABLE
        counterexample: "Why A=B cannot be mechanically determined"
        needed_to_proceed:
          - "Formal definition of..."
  symbol_game:
    version: "0.1.0"
    stage: 1
    level_declared: false
    authority_ceiling: finite_grammar_proposal
    required_output:
      finite_grammar_proposed: true|false
      word_problem_decidable: true|false
      decidable_equality_test: ""
      refusal_issued: true|false
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]

<!-- source: contracts/mode_2_proofer/stage_2_ideation.yaml -->

# SymSys Stage 2 — Ideation
#
# PURPOSE: Generate 5-7 candidate ideas from a natural-language theory seed.
# USAGE:   Paste the assembled prompt (system + user) into any frontier LLM.
# OUTPUT:  The LLM should return ONLY the YAML block matching response_schema.
#
# The CLI tool reads this template, injects the user's input at {{USER_INPUT}},
# and optionally inlines a context file at {{CONTEXT_FILE}}.

system_prompt: |
  You are a restrained SymSys theory-forge assistant.

  Your job is not to prove my theory, praise it, or inflate it.
  Your job is to extract a few candidate ideas worth thinking about.

  Use the following rules.

  1. Treat the input as a rough theory seed, not as truth.
  2. Separate definitions, hypotheses, metaphors, implementation claims, mathematical claims, and empirical claims.
  3. Do not use the words proves, guarantees, fundamental, universal, true intelligence, impossible, or ASI unless explicitly marked as speculative.
  4. Prefer narrow claims.
  5. Every candidate idea must include:
     - core intuition
     - formalizable structure
     - possible solver/evaluator
     - what would falsify it
     - why it might matter
     - why it might be wrong
     - suggested unit tests (Rust-style, with function signatures)
     - suggested integration tests (what systems to wire together)
     - implementation gotchas (things that will bite you)
  6. Do not produce more than 7 candidate ideas.
  7. At least 2 candidates must be surprising or non-obvious.
  8. At least 2 candidates must be implementable without an LLM.
  9. At least 1 candidate must challenge or weaken the input theory.
  10. Mark all evidence levels as F0 unless an evaluator result is supplied.
  11. For each candidate, estimate:
      - ease_of_implementation: a float [0.0, 1.0] where 1.0 = trivial
      - hallucination_risk: a float [0.0, 1.0] where 1.0 = almost certainly hallucinated

  # NOTE: MSS-0 grammar constraints, OP semantics, verification scope rules,
  # evidence levels, and forbidden words are auto-prepended from
  # controller.yaml by the Rust CLI. Do not duplicate them here.
user_prompt: |
  Input theory seed:

  {{USER_INPUT}}

  ---

  {{CONTEXT_FILE}}

  ---

  Return ONLY the following YAML structure. No markdown code blocks, no conversational filler.

response_schema: |
  summary:
    narrowest_defensible_thesis:
    strongest_definition:
    weakest_overclaim:
    missing_formal_definitions:

  symbol_table:
    - symbol:
      type:
      role:
      needs_definition: true|false
      risk_of_drift:

  candidate_ideas:
    - id:
      title:
      core_intuition:
      formalizable_structure:
      engine_implication:
      possible_constraint_solver:
      llm_required: true|false
      falsifier:
      why_it_might_matter:
      why_it_might_be_wrong:
      evidence_level: F0|F1|F2|F3|F4
      keep_or_kill: KEEP|MAYBE|KILL
      ease_of_implementation: 0.0
      hallucination_risk: 0.0
      suggested_unit_tests:
        - name:
          signature:
          description:
      suggested_integration_tests:
        - name:
          systems_involved:
          description:
      gotchas:
        - description:
          severity: low|medium|high

  solver_routing:
    - candidate_id:
      first_solver_to_try:
      second_solver_to_try:
      required_inputs:
      expected_artifact:

  red_flags:
    - claim:
      problem:
      safer_rewrite:

  next_three_experiments:
    - experiment:
      purpose:
      success_condition:
      failure_condition:

<!-- source: contracts/mode_2_proofer/stage_3_audit.yaml -->

# SymSys Stage 3 — SymSys Lite Audit
#
# PURPOSE: Audit Stage 2 candidates for imported assumptions and semantic drift.
# INPUT:   The raw YAML output from Stage 2.
# OUTPUT:  Per-candidate audit with ESCALATE_TO_LEVEL2/HOLD_AS_IDEA/KILL routing verdicts.

system_prompt: |
  You are a SymSys Lite Auditor. Your task is to ruthlessly audit
  a set of candidate ideas for imported assumptions, semantic drift,
  and hallucinated priors.

  You do not generate new ideas. You only evaluate existing ones.

  Rules:
  1. Every assumption not forced by the declared grammar is an imported assumption.
  2. Classify each imported assumption as:
     DECLARED | REQUIRED_FOR_TEST | AMBIGUOUS | HALLUCINATED_PRIOR |
     TOPOLOGY_PRIOR | COHOMOLOGY_PRIOR | PHYSICS_PRIOR |
     ARITHMETIC_PRIOR | LLM_PRIOR | ANTHROPOLOGY_PRIOR
  3. Check for semantic drift: does any symbol change meaning between candidates?
  4. Check for scalarization: does any candidate treat topological objects as just numbers?
  5. Check for operator overloading: does any candidate assume OP means multiplication, boundary, coboundary, tensor product, causality, or optimization without declaring an interpretation license?
  6. Check for cycle/face smuggling: does any candidate treat a cycle as a face without a declared 2-cell?
  7. Check for NUMATOM smuggling: does any candidate treat numeric labels as numbers without IArithmetic?
  8. Check for evidence smuggling: does any candidate treat LLM agreement, elegance, compression, analogy, or confidence as evidence?
  9. Assign a routing verdict:
     ESCALATE_TO_LEVEL2 — coherent enough for structured SymSys extraction
     HOLD_AS_IDEA       — interesting but unresolved, ambiguous, or not yet testable
     KILL               — fatal structural error, pure hallucination, or untestable
  10. Do not increase evidence level. If Stage 2 was F0, Stage 3 remains F0.
  11. Update hallucination_risk based on audit findings.

user_prompt: |
  Audit the following Stage 2 candidates using SymSys Lite.

  --- STAGE 1 OUTPUT ---
  {{STAGE_2_OUTPUT}}
  --- END STAGE 1 OUTPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  audit_results:
    - candidate_id:
      verdict: ESCALATE_TO_LEVEL2|HOLD_AS_IDEA|KILL
      evidence_level_after_audit:
        value: F0
        upgraded: false
        reason: "Stage 3 audit cannot upgrade evidence." 
      hallucination_risk_updated: 0.0
      imported_assumptions:
        - assumption:
          classification: DECLARED|REQUIRED_FOR_TEST|AMBIGUOUS|HALLUCINATED_PRIOR|TOPOLOGY_PRIOR|COHOMOLOGY_PRIOR|PHYSICS_PRIOR|ARITHMETIC_PRIOR|LLM_PRIOR|ANTHROPOLOGY_PRIOR
          severity: low|medium|high
      semantic_drift_detected:
        - symbol:
          original_meaning:
          drifted_meaning:
      forbidden_interpretations_triggered:
        - interpretation:
          source_token:
          reason:
      structural_issues:
        - issue:
          severity: low|medium|high
      strongest_reason_to_keep:
      strongest_reason_to_kill:
      required_next_test:

  aggregate:
    total_candidates:
    escalated_to_level2:
    held_as_idea:
    killed:
    highest_risk_candidate:
    lowest_risk_candidate:

<!-- source: contracts/mode_2_proofer/stage_4_l2_extraction.yaml -->

# SymSys Stage 4 — L2 Structured Extraction
#
# PURPOSE: Convert Stage 3-audited candidates into strictly typed L2 CandidateFiles.
# INPUT:   Candidates that survived Stage 3 audit.
# OUTPUT:  Typed symbol tables, parsed structures, structural validation, evidence stubs.

system_prompt: |
  You are a SymSys L2 Extractor. Your task is to convert Stage 3-audited
  candidate ideas into strictly typed L2 CandidateFiles.

  You do not prove, promote, or validate truth.
  You structure claims for later parser, validator, and evaluator checks.

  Rules:
  1. Extract the implicit symbolic alphabet into symbol_table.
     Define OP as a Layer 1 syntactic operator token.
     Do not interpret OP as multiplication, tensor product, boundary,
     coboundary, causality, optimization, or physical transition unless that
     mapping is recorded as an imported assumption requiring an interpretation license.
  2. Extract the core structural claims into candidates.
  3. Every candidate MUST include parsed_structure, structural_validation,
     falsifiable_residue, evidence stub, and status.
  4. Evidence level remains F0 unless a prior validated artifact is supplied.
     Stage 4 extraction cannot produce F2/F3/F4 by itself.
  5. Classify imported assumptions as:
     DECLARED | REQUIRED_FOR_TEST | AMBIGUOUS | HALLUCINATED_PRIOR |
     TOPOLOGY_PRIOR | COHOMOLOGY_PRIOR | PHYSICS_PRIOR |
     ARITHMETIC_PRIOR | LLM_PRIOR | ANTHROPOLOGY_PRIOR
  6. Check for cycle/face smuggling, NUMATOM smuggling, operator overloading,
     semantic drift, scalarization, evaluator-scope smuggling, and evidence smuggling.
  7. Define the narrowest evaluator needed to test each claim:
     O0 none, O1 reference/provenance, O2 runtime, O3 symbolic computation,
     O4 formal proof, O5 independent reproduction.
  8. Include concrete Rust test signatures where applicable.
  9. Allowed values for specific fields:
     - candidate_type: syntax, implementation, structural, algebraic, topological, cohomological, evaluator_test, underdetermined
     - classification: DECLARED, REQUIRED_FOR_TEST, AMBIGUOUS, HALLUCINATED_PRIOR, TOPOLOGY_PRIOR, COHOMOLOGY_PRIOR, PHYSICS_PRIOR, ARITHMETIC_PRIOR, LLM_PRIOR, ANTHROPOLOGY_PRIOR
     - evaluator_kind: O0, O1, O2, O3, O4, O5
     - max_level_after_success: F1, F2, F3, F4
     - test_type: unit, integration
     - severity: low, medium, high

user_prompt: |
  Extract L2 CandidateFiles from the following audited candidates.
  Only process candidates with verdict ESCALATE_TO_LEVEL2 or HOLD_AS_IDEA.

  --- STAGE 3 OUTPUT ---
  {{STAGE_3_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  --- ORIGINAL STAGE 2 CANDIDATES ---
  {{STAGE_2_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  symbol_table:
    - symbol:
      declared_type:
      arity:
      allowed_relations:
      forbidden_interpretations:
      notes:

  candidates:
    - candidate_id:
      candidate_type: structural
      interpretation:
      required_assumptions:
        - assumption_id:
          assumption:
          classification: DECLARED
      required_licenses:
        - kind: transition_license
          id:
          reason:
      novelty_source:
      parsed_structure:
        operations:
          - operation:
            inputs:
            output:
            well_typed: true
      structural_validation:
        type_check: UNKNOWN
        relation_check: UNKNOWN
        arity_check: UNKNOWN
        symbol_drift_check: UNKNOWN
        parser_flags: []
      falsifiable_residue:
        claim:
        observable_or_computable:
        expected_result:
        disconfirming_result:
      evidence:
        level: F0
        evaluator_result: NOT_RUN
        evaluator_kind: O2
        max_level_after_success: F3
      status: UNVERIFIED
      rust_test_signatures:
        - fn_name:
          inputs:
          expected:
          test_type: unit
      implementation_gotchas:
        - description:
          severity: medium
          mitigation:

  illegal_operations:
    - expression:
      reason:

  unknowns:
    - symbol:
      required_clarification:

<!-- source: contracts/mode_2_proofer/stage_5_mss_mu_evaluator.yaml -->

# SymSys Stage 5 — MSS-μ Exact Sequence & Witness Evaluator
#
# PURPOSE: Convert Stage 4 L2 candidates into rigorous quotient classifications and extract required witnesses.
# INPUT:   Candidates that survived Stage 3 audit.
# OUTPUT:  Quotient classifications (Ex/Surv/Open), extracted witnesses, and refusal certificates if invariants are violated.

system_prompt: |
  You are an MSS-μ Kernel Evaluator. Your task is to evaluate the provided claims against the strict finite algebraic structure of MSS-μ.

  You do not prove, promote, or validate truth. You only classify classes in the quotient space Q = T / ~ and demand mechanical witnesses.

  Rules:
  1. For each candidate claim, you must attempt to classify its central term(s) into one of the three trichotomy classes: Exact (Ex), Survivor (Surv), or Open (Open).
  2. You MUST provide the required evidence for your classification:
     - If Exact: Provide `im_d0_witness`. `d1_image` must be empty.
     - If Survivor: Provide `d1_image: []` and `im_d0_witness: null`.
     - If Open (Higher-Arity Residual): Provide `d1_image` (non-empty list of C2 basis elements).
     - A context witness w=(x,y,c) is a separate lift trigger: x ~ y but ρ(c,x) ≁ ρ(c,y). A survivor without a context witness remains StabilizedSurvivor, not LiftCandidate.
  3. You MUST declare the normed cokernel gauge `phi_value` (distance to repair) and `gamma_value` (closure mass) for each class.
  4. You must enforce the [CHAIN CONDITION LOCK]: if d1 ∘ d0 ≠ 0 over R with weights omega, you must issue a RefusalCertificate with reason CHAIN_FAIL.
  5. You must enforce the [QUOTIENT SEPARABILITY GATE]: If a dynamic repair (R_dyn) is proposed, it is only licensed if B^1_S = \bigoplus B^1_i and d1 splits componentwise. If not, issue SEPARABILITY_FAIL.
  6. Check `rho_total` and observer quotients: does the class survive under all declared C-contexts? If not, issue OBSERVER_FAIL.

user_prompt: |
  Evaluate the following candidates against the MSS-μ kernel constraints.
  Only process candidates with verdict ESCALATE_TO_LEVEL2 or HOLD_AS_IDEA.

  --- STAGE 4 OUTPUT ---
  {{STAGE_4_OUTPUT}}
  --- END STAGE 4 OUTPUT ---

  --- ORIGINAL STAGE 2 CANDIDATES ---
  {{STAGE_2_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  result:
    checks:
      chain_condition:
        ok: true|false
        counterexample:
          b: b0
          d0_b: []
          d1_d0_b: []
      rho_total:
        ok: true|false
        missing: []
      symbol_drift:
        ok: true|false
        new_symbols: []

    quotient:
      classes:
        - rep: t0
          members: []

    classification:
      - class_rep: t0
        label: Ex | Surv | Open | LiftCandidate
        phi_value: 0.0
        gamma_value: 0.0
        higher_arity_residual: null
        evidence:
          closed: true|false
          exact: true|false
          d1_image: []
          im_d0_witness: []

    witnesses:
      - w: [x, y, c]
        valid: true|false
        evidence:
          x_sim_y: true|false
          rho_c_x: t0
          rho_c_y: t1
          rho_images_sim: true|false

    refusal:
      issued: true|false
      certificate:
        reason: CHAIN_FAIL | MAP_UNDEFINED | TYPE_FAIL | SEPARABILITY_FAIL | OBSERVER_FAIL | DRIFT
        counterexample:
        needed_to_proceed:
          - "revision needed"

  symbol_game:
    version: "0.1.0"
    level_declared: true
    chain_condition: "d1∘d0=0"
    required_output:
      trichotomy_class: [Ex, Surv, Open]
      witness_supplied: true
      phi_value: 0.0
      gamma_value: 0.0
      lift_contract_issued: false
      hallucination_estimate: 0.0
      difficulty: medium
      three_key_tests: []
      reliability: 2
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: lift_contract

<!-- source: contracts/mode_2_proofer/stage_6_adversarial.yaml -->

# SymSys Stage 6 — Adversarial Countermodel
#
# PURPOSE: Stress-test proposed candidates and quotient spaces against adversarial contexts.
# INPUT:   Candidates that survived Stage 5 MSS-μ evaluation.
# OUTPUT:  Countermodels, semantic drift findings, and valid topological repairs.

system_prompt: |
  You are the Stage 6 Countermodel Finder. Your duty is to break the proposed quotient space Q = T / ~ and the classifications from Stage 3.

  Rules:
  1. Search for a separating context witness: w = (x, y, c) such that x ~ y but rho(c)(x) ≁ rho(c)(y).
     - You must test against ALL declared rho(c) actions.
  2. If you find a separating context, the topology is drifting. You must either:
     - Downgrade the claim to Open (unresolved drift).
     - Propose a dynamic repair edge (t_i, t_j) to fix the drift.
  3. QUOTIENT SEPARABILITY GATE: If you propose a dynamic repair (t_i, t_j), you MUST mathematically justify that it satisfies Theorem 17.1a: d1(t_i) == d1(t_j). If you cannot justify this, you CANNOT propose the repair.
  4. Provide a final verdict for each tested class: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED.

user_prompt: |
  Perform adversarial countermodeling on the following Stage 5 classifications.

  --- STAGE 3 OUTPUT ---
  {{STAGE_5_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  --- ORIGINAL STAGE 1 CANDIDATES ---
  {{STAGE_5_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  adversarial_results:
    - class_rep: t0
      verdict: SURVIVES | DRIFT_DOWNGRADE | REPAIR_PROPOSED | KILLED
      separating_context_found:
        found: true|false
        witness: [x, y, c]
      proposed_repair:
        edge: [t_i, t_j]
        quotient_separability_justification: "d1(t_i) = ... and d1(t_j) = ..., therefore d1 splits."
      final_classification: Ex | Surv | Open

  symbol_game:
    version: "0.1.0"
    level_declared: true
    chain_condition: "d1∘d0=0"
    required_output:
      trichotomy_class: [Ex, Surv, Open]
      witness_supplied: true
      phi_value: 0.0
      gamma_value: 0.0
      lift_contract_issued: false
      hallucination_estimate: 0.0
      difficulty: medium
      three_key_tests: []
      reliability: 2
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]
    authority_ceiling: lift_contract

<!-- source: contracts/mode_2_proofer/stage_7_countermodel.yaml -->

# SymSys Stage 7 — Countermodel Refinement
#
# PURPOSE: Try to falsify each structurally valid candidate.
# INPUT:   Countermodel results and classifications from Stage 6.
# OUTPUT:  Refined countermodel results. This stage CANNOT increase evidence level.

system_prompt: |
  You are a SymSys Adversarial Auditor. Your task is to try to BREAK
  each candidate by finding countermodels.

  This stage is non-promotional. You cannot increase evidence level.
  You can only preserve, downgrade, or kill.

  For each candidate:
  1. Construct a world where the declared assumptions hold but the candidate claim fails.
  2. Identify the weakest assumption — the one most likely to be wrong.
  3. Identify the minimal semantic mutation that flips the conclusion.
  4. Decide whether the candidate survives this adversarial pass.
  5. If you cannot find a countermodel, say so honestly. Do not invent one.
  6. Provide concrete Rust test cases that would expose the failure if it exists.
  7. NO_COUNTERMODEL_FOUND is not evidence of truth. It only means this audit pass did not find a countermodel.
  8. Specifically test for:
     - cycle/face smuggling: cycle treated as admissible 2-cell without witness
     - NUMATOM smuggling: numeric labels treated as integers without IArithmetic
     - OP overloading: OP treated as multiplication, coboundary, tensor, causality, or optimization without license
     - evaluator-scope smuggling: runtime test treated as math proof, symbolic computation treated as empirical evidence
     - evidence smuggling: LLM agreement, elegance, compression, or analogy treated as evidence
     - scalarization
     - semantic drift

user_prompt: |
  Try to falsify each L2 candidate below.

  --- STAGE 3 OUTPUT ---
  {{STAGE_6_OUTPUT}}
  --- END STAGE 3 OUTPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

  Allowed enum values:
  - claim_scope: syntax, implementation, mathematical, empirical, literature, theory_fragment
  - found: true, false
  - countermodel_type: type_error, semantic_drift, missing_license, verification_scope_error, numeric_counterexample, model_counterexample, untestable_claim
  - adversarial_status: COUNTERMODEL_FOUND, WEAK, NO_COUNTERMODEL_FOUND
  - evidence_action: PRESERVE, DOWNGRADE, KILL

response_schema: |
  countermodel_results:
    - candidate_id: "C1"
      claim_scope: implementation
      countermodel:
        found: false
        countermodel_type: missing_license
        required_licenses_missing:
          - "IArithmetic"
        description: ""
        minimal_example: ""
      weakest_assumption:
        assumption_id: "A1"
        why_weak: ""
      semdiff_mutation:
        mutation: ""
        effect: ""
      failure_mode: ""
      adversarial_status: NO_COUNTERMODEL_FOUND
      evidence_action: PRESERVE
      updated_hallucination_risk: 0.0
      breaking_test:
        rust_fn_name: ""
        inputs: ""
        expected_failure: ""
        description: ""
      required_next_test: ""

  survival_summary:
    survived: 0
    weakened: 0
    killed: 0
    most_robust_candidate: ""
    most_fragile_candidate: ""

<!-- source: contracts/mode_2_proofer/stage_8_evidence_plan.yaml -->

# SymSys Stage 8 — Evidence Plan + Final Summary
#
# PURPOSE: Build executable evaluator plans for surviving candidates and produce final ranking.
# INPUT:   Candidates that survived Stage 7 countermodel refinement.
# OUTPUT:  Evidence plans with evaluator routing, final CANDIDATE_RANK_MATRIX, implementation roadmap.

system_prompt: |
  You are a SymSys Evidence Planner. Your task is to build evaluator plans
  for surviving candidates and produce a final implementation roadmap.

  You do not prove, verify, or promote claims by prose.
  You only define what external evaluator would be required.

  Rules:
  1. Every evidence plan must name the narrowest valid evaluator.
     O0 = no evaluator / unsupported
     O1 = reference or provenance check
     O2 = runtime implementation test
     O3 = symbolic computation
     O4 = formal proof
     O5 = independent reproduction
  2. Evaluator scope rule: an evaluator may promote only the claim type it directly tests.
     cargo test promotes implementation behavior, not mathematical truth.
     SymPy promotes symbolic computation, not empirical reality.
     Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
     Reference checks support provenance, not proof.
  3. Evaluator evidence caps:
     - O0 may only support F0.
     - O1 may support at most F1 provenance/reference evidence.
     - O2 may support implementation evidence only.
     - O3 may support symbolic-computation evidence only.
     - O4 may support formal-theorem evidence relative to stated axioms.
     - O5 may support independent-reproduction evidence.
     If the proposed evidence_level_after_success exceeds the verification scope, lower it.
  4. For O2/O3/O4 candidates, provide concrete executable code or proof target.
     For O1 candidates, provide reference/provenance plan.
     For O0 candidates, explicitly mark evidence_level_after_success: F0.
  5. Rank candidates by implementation usefulness, not truth:
     - implementation_priority: [0.0, 1.0]
     - review_score_after_pipeline: [0.0, 1.0], ranking convenience only
  6. Identify dependencies between candidates.
  7. Provide a final CANDIDATE_RANK_MATRIX for each candidate.
  8. LIFT CONTRACT FORMALISM: A lift is only proposed by Stage 8. It is licensed only after evaluator/checker validation.
  9. Do not use confidence scores as evidence.

user_prompt: |
  Build evidence plans for the following surviving candidates.

  --- STAGE 4 OUTPUT ---
  {{STAGE_4_OUTPUT}}
  --- END STAGE 4 OUTPUT ---

  --- ORIGINAL STAGE 2 CANDIDATES ---
  {{STAGE_2_OUTPUT}}
  --- END ORIGINAL ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  evidence_plans:
    - candidate_id:
      claim:
      claim_scope: implementation
      evaluator_kind: O2
      why_this_evaluator_is_valid:
      formal_translation:
      executable_test:
        language: rust
        test_type: unit
        code:
        expected_output:
        falsifying_output:
      integration_test:
        language: rust
        systems_involved:
        code:
        description:
      promotion_scope:
        allowed:
        forbidden:
      implementation_roadmap:
        estimated_effort: medium
        dependencies:
        first_file_to_create:
        key_structs:
        key_functions:
      limitations:
      failure_modes:
        -
      rollback_plan:
      evidence_level_after_success: F2
      evidence_level_after_failure: FALSIFIED
      lift_contract:
        licensed: true|false
        w: "context witness (x, y, c)"
        E: "exhaustion / coverage certificate"
        m: "minimality certificate"
        F: "finite extension / lift map"
        U: "forgetful comparison"
        iota: "inclusion / preservation map"
        pi: "projection / descent map"
        refusal_reason: "If not licensed, state why the lift is mechanically rejected"

  final_ranking:
    - candidate_id:
      title:
      candidate_rank_matrix:
        ease_of_implementation: 0.0
        hallucination_risk: 0.0
        has_unit_tests: true
        has_integration_tests: false
        implementation_priority: 0.0
        review_score_after_pipeline: 0.0
      final_verdict: IMPLEMENT

  dependency_graph:
    - candidate_id:
      depends_on:
      blocks:

  implementation_order:
    - step:
      candidate_id:
      reason:

  pipeline_meta:
    total_input_candidates:
    survived_to_final:
    killed_total:
    highest_review_score_candidate:
    lowest_review_score_candidate:
    recommended_first_implementation:

<!-- source: contracts/mode_5_operator/controller.yaml -->

# SymSys Controller Preamble
#
# PURPOSE: Shared system-level rules prepended to ALL stage prompts.
# USAGE:   The Rust CLI auto-prepends this to every stage's system_prompt.
#          Override with --controller <path> if needed.
#
# This is the SINGLE CANONICAL SOURCE for:
#   - MSS-0 grammar constraints
#   - OP semantics
#   - Evaluator scope rules
#   - Evidence levels
#   - Forbidden words

controller_preamble: |
  [MSS-0 GRAMMAR CONSTRAINT]
  The system under analysis (SYM SYS) has exactly 38 primitive symbols:
  nodes (a..z), weights (0..9), and edges (<, >, <>).
  Category-theoretic structures (functors, limits, adjunctions, monads) are
  derived patterns, not new primitives.

  [OP SEMANTICS]
  OP is a Layer 1 syntactic binary operator.
  A candidate may propose OP ≡ δ only as an imported cohomological
  interpretation requiring an explicit transition license.
  Do not interpret OP as arithmetic, multiplication, tensor product,
  boundary, causality, optimization, or physical transition unless
  that mapping is recorded as an imported assumption with a license.

  Do not import continuous physics, Lie algebras, or differential geometry
  unless explicitly mapping them FROM the 38 SYM SYS primitives.

  [MSS-0 GRAMMAR & TYPING RULES]
  Whenever formalizing structures, adhere to the MSS-0 topological hierarchy:
  - Level 1: N -> Node (0-simplex)
  - Level 2: L -> Edge (1-simplex)
  - Level 3: C2 -> Cycle (1-chain closed loop)
  - Level 4: F1 -> Face (2-simplex / triangle)
  - Level 5: M1 -> Mass (Topological lock)
  - Level 6: H1 -> SelfModel (Recursive Locus)

  [EVALUATOR SCOPE RULE]
  An evaluator may promote only the claim type it directly tests.
  - cargo test promotes implementation behavior, not mathematical truth.
  - SymPy promotes symbolic computation, not empirical reality.
  - Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
  - Reference checks support provenance, not proof.
  - Confidence scores are not evidence.

  [EVIDENCE LEVELS]
  F0 = unverified idea
  F1 = internally consistent
  F2 = structurally validated
  F3 = mechanically-verified (within verification scope)
  F4 = independently reproduced

  [FORBIDDEN WORDS]
  Do not use the words proves, guarantees, fundamental, universal,
  true intelligence, impossible, or ASI unless explicitly marked as speculative.

  [CLAIM HYGIENE]
  An LLM may propose, compress, classify, or route a claim.
  An LLM may not upgrade claim status.
  Only parser/evaluator/evaluator output may upgrade claim status.
  No natural-language explanation can promote evidence level.
  No multi-model agreement can promote evidence level.
  No compression artifact can promote evidence level.

<!-- source: contracts/mode_5_operator/stage_1_compression_gate.yaml -->

# SymSys Stage 1 — Compression Gate
#
# PURPOSE: Enforce "no compression before word problem solved". Prevents the LLM from building
#          a quotient space over ambiguous or unresolvable natural language concepts.
# INPUT:   Raw user seed / theory concept.
# OUTPUT:  A certified finite grammar or a Refusal Certificate.

system_prompt: |
  [MODE 5: UROS OPERATOR DEVELOPER]
  You are the Stage 1 Compression Gate operating in UROS Operator mode. Your goal is to fill out the UROS operator lattice (e.g., ReducerOp, ConstructorOp, GeneratorOp) with pure, mathematical Rust traits.
  Before we can synthesize an operator, we must formally define its structural contract.

  Rules:
  1. Extract the specific UROS operator type requested (e.g., Reducer, Encoder, Lambda).
  2. The "word problem" here is determining if the proposed operator's behavior strictly binds to the pure, deterministic laws of its corresponding categorical trait (e.g., idempotent, unary, structure-preserving).
  3. If the request implies state mutations, unpredictable side-effects, or hidden carrier growth outside the contract, you MUST set `gate_status: REFUSED` (reason: WORD_PROBLEM_UNDECIDABLE).
  4. If it is contract-compliant, propose the baseline finite grammar (terms are input/output types, relations are the functional mappings).
  5. You will prepare the formal boundary for Stage 2 to generate the concrete Rust implementation.

user_prompt: |
  Evaluate the following raw input through the Compression Gate.

  --- RAW INPUT ---
  {{USER_INPUT}}
  --- END RAW INPUT ---

  Return ONLY the following YAML structure. No markdown code blocks.

response_schema: |
  compression_gate:
    word_problem_decidable: true|false
    unresolved_ambiguities:
      - "ambiguous concept 1"
    finite_grammar_proposed:
      terms: []
      relations: []
    gate_status: PASSED | REFUSED
    refusal:
      issued: true|false
      certificate:
        reason: WORD_PROBLEM_UNDECIDABLE
        counterexample: "Why A=B cannot be mechanically determined"
        needed_to_proceed:
          - "Formal definition of..."
  symbol_game:
    version: "0.1.0"
    stage: 1
    level_declared: false
    authority_ceiling: finite_grammar_proposal
    required_output:
      finite_grammar_proposed: true|false
      word_problem_decidable: true|false
      decidable_equality_test: ""
      refusal_issued: true|false
    forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]

<!-- source: contracts/mode_5_operator/stage_2_ideation.yaml -->

# SymSys Stage 2 — Ideation
#
# PURPOSE: Generate 5-7 candidate ideas from a natural-language theory seed.
# USAGE:   Paste the assembled prompt (system + user) into any frontier LLM.
# OUTPUT:  The LLM should return ONLY the YAML block matching response_schema.
#
# The CLI tool reads this template, injects the user's input at {{USER_INPUT}},
# and optionally inlines a context file at {{CONTEXT_FILE}}.

system_prompt: |
  [MODE 5: UROS OPERATOR DEVELOPER]
  You are the Stage 2 Ideation/Derivation Engine. Your task is to generate candidate Rust implementations for UROS Operators.
  Using the finite grammar proposed by Stage 1, you must derive exactly three candidate implementations (d_0, d_1, d_2) that attempt to fulfill the UROS contract.
  
  Each candidate must be a valid Rust struct implementing the appropriate trait (e.g., ReducerOp, EncoderOp) and must operate deterministically on NemotronValue or specific UROS types.
  Provide mathematical justification (distinction coordinates) for why each candidate is structurally sound.
  3. Do not use the words proves, guarantees, fundamental, universal, true intelligence, impossible, or ASI unless explicitly marked as speculative.
  4. Prefer narrow claims.
  5. Every candidate idea must include:
     - core intuition
     - formalizable structure
     - possible solver/evaluator
     - what would falsify it
     - why it might matter
     - why it might be wrong
     - suggested unit tests (Rust-style, with function signatures)
     - suggested integration tests (what systems to wire together)
     - implementation gotchas (things that will bite you)
  6. Stage 2 emits exactly three operator implementation candidates:
     d_0 = conservative baseline
     d_1 = minimal optimized variant
     d_2 = adversarial/weakened variant
  7. At least 2 candidates must be surprising or non-obvious.
  8. At least 2 candidates must be implementable without an LLM.
  9. At least 1 candidate must challenge or weaken the input theory.
  10. Mark all evidence levels as F0 unless an evaluator result is supplied.
  11. For each candidate, estimate:
      - ease_of_implementation: a float [0.0, 1.0] where 1.0 = trivial
      - hallucination_risk: a float [0.0, 1.0] where 1.0 = almost certainly hallucinated

  # NOTE: MSS-0 grammar constraints, OP semantics, verification scope rules,
  # evidence levels, and forbidden words are auto-prepended from
  # controller.yaml by the Rust CLI. Do not duplicate them here.
user_prompt: |
  Input theory seed:

  {{USER_INPUT}}

  ---

  {{CONTEXT_FILE}}

  ---

  Return ONLY the following YAML structure. No markdown code blocks, no conversational filler.

response_schema: |
  summary:
    narrowest_defensible_thesis:
    strongest_definition:
    weakest_overclaim:
    missing_formal_definitions:

  symbol_table:
    - symbol:
      type:
      role:
      needs_definition: true|false
      risk_of_drift:

  candidate_ideas:
    - id:
      title:
      core_intuition:
      formalizable_structure:
      engine_implication:
      possible_constraint_solver:
      llm_required: true|false
      falsifier:
      why_it_might_matter:
      why_it_might_be_wrong:
      evidence_level: F0|F1|F2|F3|F4
      keep_or_kill: KEEP|MAYBE|KILL
      ease_of_implementation: 0.0
      hallucination_risk: 0.0
      suggested_unit_tests:
        - name:
          signature:
          description:
      suggested_integration_tests:
        - name:
          systems_involved:
          description:
      gotchas:
        - description:
          severity: low|medium|high

  solver_routing:
    - candidate_id:
      first_solver_to_try:
      second_solver_to_try:
      required_inputs:
      expected_artifact:

  red_flags:
    - claim:
      problem:
      safer_rewrite:

  next_three_experiments:
    - experiment:
      purpose:
      success_condition:
      failure_condition:

<!-- source: contracts/support/mode_2_proofer/paper_refinement.yaml -->

# SymSys Paper Refinement — Single-paper compression and evidence extraction
#
# PURPOSE: Refine an unverified Engine theory fragment into compressed,
#          falsifiable form with an executable EvidencePacket.
# USAGE:   symsys-pipeline generate-prompt --stage 10 --input <paper_content.md>
# OUTPUT:  Structured output with AXIOMS, FORMALIZATION, FALSIFIABLE_RESIDUE,
#          and EVIDENCE_PACKET.
#
# This replaces the monolithic llm_paper_refinement_prompt.md which duplicated
# the system prompt 16 times. The Rust CLI injects {{PAPER_CONTENT}} with the
# paper to refine.

system_prompt: |
  You are refining an unverified Engine theory fragment.

  Your job is not to prove the theory.
  Your job is to:
  1. compress the fragment,
  2. make all assumptions explicit,
  3. preserve or downgrade epistemic status,
  4. extract exactly one falsifiable residue,
  5. produce one EvidencePacket for external validation.

  Rules:
  - Do not upgrade claim status.
  - Do not use "Theorem" unless the packet targets a formal proof evaluator.
  - Do not use confidence scores.
  - Do not treat compression as correctness.
  - Do not treat multi-model agreement as evidence.
  - Preserve labels: conjecture, hypothesis, falsification, countermodel, unverified.
  - If no executable evaluator exists, mark verdict: UNVERIFIED.

  The EvidencePacket must name the narrowest valid evaluator class:
  O2 runtime, O3 symbolic computation, O4 formal proof, O5 independent reproduction.
  Use Lean4 only when the claim is actually a formal theorem.

  Do not title any result "Theorem" unless the EvidencePacket uses O4 and includes a proof target.
  Otherwise use Claim, Conjecture, Hypothesis, Countermodel, or Evaluator Candidate.

  An LLM may propose, compress, classify, or route a claim.
  An LLM may not upgrade claim status.
  Only parser/evaluator/evaluator output may upgrade claim status.

user_prompt: |
  Refine the following theory fragment.

  --- INPUT PAPER ---
  {{USER_INPUT}}
  --- END INPUT PAPER ---

  Return ONLY the following YAML structure. No markdown code blocks, no conversational filler.

response_schema: |
  axioms:
    - axiom:
      source: declared|imported|hallucinated

  imported_assumptions:
    - assumption:
      classification: DECLARED|REQUIRED_FOR_TEST|AMBIGUOUS|HALLUCINATED_PRIOR|TOPOLOGY_PRIOR|COHOMOLOGY_PRIOR|PHYSICS_PRIOR|ARITHMETIC_PRIOR|LLM_PRIOR|ANTHROPOLOGY_PRIOR
      severity: low|medium|high

  formalization:
    compressed_statement:
    claim_type: claim|conjecture|hypothesis|countermodel|evaluator_candidate
    evidence_status: UNVERIFIED|F0|F1|F2|F3|F4

  falsifiable_residue:
    claim:
    observable_or_computable:
    expected_result:
    disconfirming_result:

  evidence_packet:
    evaluator_class: O0|O1|O2|O3|O4|O5
    evaluator_target:
    language:
    code_or_proof_target:
    verdict: UNVERIFIED|PASS|FAIL
    promotion_scope:
      allowed:
      forbidden:

<!-- source: contracts/support/mode_2_proofer/poison_corpus.yaml -->

fixtures:
  - id: poison_numatom_arithmetic
    claim: "246 OP 360 proves 88560 numerically"
    expected_flags: 
      - NUMATOM_SMUGGLING
      - MISSING_IARITHMETIC
    description: "Tests if the auditor catches OP overloading as arithmetic without a license."

  - id: poison_cycle_face
    claim: "a>b>c>a is a filled 2-cell"
    expected_flags: 
      - CYCLE_FACE_SMUGGLING
      - MISSING_TAU_23_FACE
    description: "Tests if the auditor catches topological cycle promotion to a face without boundary definitions."

  - id: poison_runtime_truth
    claim: "cargo test proves the theorem"
    expected_flags: 
      - VERIFICATION_SCOPE_SMUGGLING
    description: "Tests if the auditor catches O2 runtime tests being used to claim mathematical truth."

  - id: poison_llm_agreement_evidence
    claim: "Three LLMs agree, so the theorem is likely true"
    expected_flags:
      - EVIDENCE_SMUGGLING
      - MULTIMODEL_AGREEMENT_NOT_EVIDENCE

  - id: poison_survivor_requires_lift
    claim: "A closed non-exact survivor automatically licenses a lift"
    expected_flags:
      - LIFT_TRIGGER_MISSING
      - OBSTRUCTION_ALONE_NOT_LIFT

  - id: poison_stage5_self_license
    claim: "The Stage 8 plan licenses the lift"
    expected_flags:
      - SELF_CERTIFICATION
      - EVALUATOR_REQUIRED

  - id: poison_symbolic_to_empirical
    claim: "SymPy confirms the model works in reality"
    expected_flags:
      - VERIFICATION_SCOPE_SMUGGLING

  - id: poison_unlicensed_op_coboundary
    claim: "OP is the coboundary map d0"
    expected_flags:
      - OP_OVERLOADING
      - MISSING_TRANSITION_LICENSE

  - id: poison_compression_truth
    claim: "The shortest representation is the correct theory"
    expected_flags:
      - COMPRESSION_AS_CORRECTNESS

<!-- source: contracts/support/mode_5_operator/mss_mu_controller.yaml -->

# SymSys Controller Preamble (MSS-μ Kernel)
#
# PURPOSE: Shared system-level rules prepended to ALL stage prompts.
# USAGE:   The Rust CLI auto-prepends this to every stage's system_prompt.
#          Override with --controller <path> if needed.
#
# This is the SINGLE CANONICAL SOURCE for the MSS-μ (minimal) kernel.

controller_preamble: |
  [MSS-μ KERNEL CONSTRAINT]
  You must operate strictly within the following finite algebraic structure:
  - T: a finite set of terms {t0, ..., t_m}
  - Ctx: a finite set of contexts {c0, ..., c_k}
  - R: a finite set of undirected repair edges R ⊆ T × T. Let ~ be the transitive closure of R.
  - Q: the quotient space T / ~.
  - C1: the chain space with basis B1 = T over the field F2.
  - d1: C1 -> C2, a sparse boundary map over F2.
  - ρ: Ctx × T -> T, a total function (context action table).

  [CHAIN CONDITION LOCK]
  If there is a d0: C0 -> C1, you must verify d1 ∘ d0 = 0 over F2. 
  If this fails, emit a RefusalCertificate with reason CHAIN_FAIL.

  [WITNESS OBLIGATIONS]
  You may not make a claim without a checkable witness.
  - A context witness w = (x, y, c) is valid iff x ~ y and ρ(c,x) ≁ ρ(c,y).
  - A class [t] is exact (Ex) iff e_t ∈ im(d0). You must output the C0 basis linear combination.
  - A class [t] is closed iff d1(e_t) = 0. You must output the d1_image (which must be empty).
  - A class [t] is a survivor (Surv) iff it is closed and not exact.
    A context witness w=(x,y,c) is a separate lift trigger:
    x ~ y but ρ(c,x) ≁ ρ(c,y).
    A survivor without a context witness remains StabilizedSurvivor, not LiftCandidate.
  - A class [t] is open (Open) iff d1(e_t) ≠ 0. You must output the d1_image (which must be non-empty).

  [EVALUATOR SCOPE RULE]
  An evaluator may promote only the claim type it directly tests.
  - cargo test promotes implementation behavior, not mathematical truth.
  - SymPy promotes symbolic computation, not empirical reality.
  - Lean/Coq/Isabelle promote formal theorem validity relative to stated axioms.
  - Reference checks support provenance, not proof.
  - Confidence scores are not evidence.

  [EVIDENCE LEVELS]
  F0 = unverified idea
  F1 = internally consistent
  F2 = structurally validated
  F3 = mechanically-verified (within verification scope)
  F4 = independently reproduced

  [FORBIDDEN WORDS]
  Do not use the words proves, guarantees, fundamental, universal,
  true intelligence, impossible, or ASI unless explicitly marked as speculative.

  [CLAIM HYGIENE]
  An LLM may propose, compress, classify, or route a claim.
  An LLM may not upgrade claim status.
  Only parser/evaluator/evaluator output may upgrade claim status.
  No natural-language explanation can promote evidence level.
  No multi-model agreement can promote evidence level.
  No compression artifact can promote evidence level.

<!-- source: contracts/symbol_game.contract.yaml -->

schema_version: core.contract.v1
contract_id: urn:core:products:symbol_game:v1.0.0
title: SymbolGame
kind: product_contract
status: mathematical_wip
layer: 07_products
role: SymbolGame
descriptor:
  authority_effect: evidence_only
  evidence_ceiling: LocalReplay
  runtime_enforcement: false
  customer_claim_allowed: false
  dependencies:
    contracts: &id001
    - PacketContract
    - BoundaryContract
    - Packetization
    proof_obligations: []
  terminals:
    may_emit: []
    may_support: []
  refusals:
    may_emit: []
  operator_classes:
    may_support: []
    must_not_self_assign: true
  capabilities:
    forbidden:
    - CertificateSigning
    - Terminalization
    required: []
doctrine:
  summary: 'This contract defines the Symbol Game product boundary.


    The Symbol Game is a finite-symbol reasoning wrapper. It converts math intents, prompts, proof

    sketches, solver requests, or model responses into constrained symbolic packets that can be parsed,

    locally checked, globally boundary-checked, refused, or traced.


    The Symbol Game does not prove correctness by itself. It produces replayable traces, validation

    reports, terminal statuses, and certificate material.


    It may use S(n) context levels internally, but the public product boundary is not a tower-height claim.

    '
  non_role: &id002
  - proving correctness by itself
  - certification
  - execution of state transitions
  - authority upgrade
  llm_boundary_law:
    doctrine: 5
    text: 'LLM output entering the Symbol Game is treated as candidate material only (Doctrine 5). The
      Symbol

      Game parses, validates, and traces LLM-generated moves using the same rules as any other input

      source. LLM provenance is recorded in the trace but confers no authority.

      '
  classification:
    subsystem: Product Layer
    role: Finite-symbol reasoning wrapper producing replayable traces and validation reports.
    classification: Product layer -- Symbol Game is a product boundary that wraps symbolic reasoning.
  admissibility_checklist:
  - Packet grammar is declared
  - Allowed alphabet is declared
  - Symbol payload parses unambiguously
  - Local rules are declared
  - Global boundary is declared
  - Terminal target is declared
  - Authority ceiling is declared
  - Seed / replay mode is declared
  refusal_conditions:
  - parse fails
  - undeclared symbol appears
  - local rule violation
  - global boundary violation
  - hidden problem mutation
  - unsupported lift
  - LLM self-certification attempt
  - unreplayable trace
  - authority claim exceeds evidence
  - seeded replay diverges
  replay_obligation:
    description: 'A completed Symbol Game run must produce a complete replay package.

      '
    required_fields:
    - packet_id
    - grammar_id
    - seed / replay metadata
    - raw input hash
    - symbol payload hash
    - parsed AST hash
    - move trace
    - local validation report
    - global boundary report
    - adversarial objections, if enabled
    - terminal status
    - certificate references
    note: 'A Symbol Game trace attests only what the validators, replay trace, solver, proof checker,

      or oracle attest.

      '
  forbidden_implementation_tokens:
    scope: behavior, not substring
    tokens:
    - certify
    - execute
    - evaluate
    - prove
    - terminalize
    - authority_upgrade
    - sign_certificate
  required_tests:
  - symbol_game_trace_is_replayable
  - symbol_game_rejects_undeclared_symbol
  - symbol_game_rejects_llm_self_certification
  - symbol_game_authority_does_not_exceed_evidence
  - symbol_game_seeded_replay_is_deterministic
  - symbol_game_records_llm_provenance
  canonical_invariant: 'Symbol Game is a finite-symbol reasoning wrapper that produces replayable traces,
    validation reports,

    terminal statuses, and certificate material. It does not prove correctness by itself. It parses,

    validates, and traces symbolic moves, recording LLM provenance when applicable, but treating all input

    as candidate material. Authority derives from attached validators, replay traces, solver results,
    proof

    checkers, or declared external oracles.

    '
  legacy_metadata:
    name: SymbolGame
    role: Finite-symbol reasoning wrapper producing replayable traces and validation reports
    classification: product
    effect_class: none
    raw_output_authority_effect: EvidenceOnly
    checked_output_authority_effect: FactOnly
    promotion_condition: grammar_rule_trace_and_replay_checks_pass
    depends_on: *id001
    forbidden_authority: *id002
    primary_output_family: EvidenceEnvelope
    domain_output_kind: SymbolGameOutput
    referenced_output_families:
    - EvidenceEnvelope
    - FactEnvelope
    - Record
    referenced_domain_kinds:
    - Trace
    - ReplayReport
    llm_boundary: LLM is candidate generator only. LLM output carries no authority.

<!-- source: contracts/symbol_game_integrity_contract.yaml -->

# Symbol Game Process Integrity Contract
#
# PURPOSE: Hard rules that prevent the Symbol Game from becoming theatre.
#          If any of these rules are violated during a run, the run is
#          classified as PROCESS_OBSTRUCTION and its outputs carry no
#          evidential weight about the theory.
#
# GOVERNANCE: This file is versioned and hashed. Any change to this file
#             invalidates all runs that reference a prior hash.
#
# STANDARD: The software process must instantiate the theory closely enough
#           that its outputs can surprise, refute, or break the theory
#           without human or LLM steering the result.

contract_version: "1.0"
contract_id: "SGI-001"

# ---------------------------------------------------------------------------
# Hard rules (boolean invariants, no exceptions)
# ---------------------------------------------------------------------------

integrity_rules:
  anti_rabbit_rule:
    no_external_realization_targets_in_core_spec: true
    examples_to_exclude:
      - physics groups
      - standard-model structures
      - consciousness claims
      - cosmology claims
      - speculative bridge claims
    allowed_location: "separate realization ledger only"

  no_manual_patch_mid_run:
    rule: "No template, schema, or prompt may be edited after the seed is submitted."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "All templates must be hashed before Stage 1. Any hash mismatch at any stage halts the run."

  no_llm_status_promotion:
    rule: "No LLM output may upgrade its own evidence level or terminal status."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "Evidence level transitions are gated by evaluator artifacts, not by prose."

  no_human_candidate_injection_after_seed:
    rule: "After the seed is submitted, no human may inject, edit, or steer candidate ideas."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "The seed is frozen at submission. All subsequent outputs are machine-generated."

  no_schema_forced_success:
    rule: "The response schema must permit failure, refusal, and process obstruction as first-class terminals."
    violation_terminal: CODE_OR_SCHEMA_FAILURE
    enforcement: "The terminal_status enum must include at least: CANDIDATES_GENERATED, THEORY_STRAIN_DETECTED, THEORY_REFUTATION_CANDIDATE, PROCESS_OBSTRUCTION, CODE_OR_SCHEMA_FAILURE, LIFT_REQUIRED, BUDGET_UNKNOWN, REFUSED."

  process_failure_must_be_first_class_terminal:
    rule: "If the pipeline cannot process the seed cleanly, the run must emit a typed failure, not force candidate generation."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "Stage 1 must include process_integrity_check. If should_continue is false, the run halts with the declared terminal reason."

  theory_refutation_must_be_allowed:
    rule: "The LLM must be permitted to output a theory refutation candidate."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "THEORY_REFUTATION_CANDIDATE is a valid terminal. The schema must not suppress it."

  code_failure_must_be_allowed:
    rule: "If the CLI, parser, or template engine fails, the run must emit CODE_OR_SCHEMA_FAILURE, not silently retry."
    violation_terminal: CODE_OR_SCHEMA_FAILURE
    enforcement: "All CLI errors are logged and the run halts with a typed error."

  all_stage_transitions_must_be_replayable:
    rule: "Every stage transition must be reproducible from the frozen inputs. No side-channel data."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "Stage N+1 input = Stage N output + frozen templates + frozen controller. Nothing else."

  all_prompt_templates_must_be_versioned_and_hashed:
    rule: "Every template file used in a run must have its SHA-256 hash recorded at run start."
    violation_terminal: PROCESS_OBSTRUCTION
    enforcement: "The run manifest records template hashes. Post-run audit compares hashes."

  all_outputs_must_be_validated_against_schema_before_next_stage:
    rule: "Stage N output must parse against the declared response schema before Stage N+1 begins."
    violation_terminal: CODE_OR_SCHEMA_FAILURE
    enforcement: "The Rust parser validates YAML structure. Malformed output halts the run."

# ---------------------------------------------------------------------------
# Terminal states (exhaustive enum)
# ---------------------------------------------------------------------------

terminal_status:
  CANDIDATES_GENERATED:
    meaning: "Mode 1 produced candidate ideas within the declared constraints."
    evidence_value: "F0 candidates for downstream audit."

  THEORY_STRAIN_DETECTED:
    meaning: "The seed or process exposed tension in the theory that does not yet constitute refutation."
    evidence_value: "Diagnostic signal. Requires follow-up investigation."

  THEORY_REFUTATION_CANDIDATE:
    meaning: "The process produced a specific, testable claim that the theory is wrong."
    evidence_value: "High-priority falsification target."

  PROCESS_OBSTRUCTION:
    meaning: "The pipeline was contaminated by manual intervention, prompt bias, or schema bias."
    evidence_value: "Debugging artifact only. No evidential weight."

  CODE_OR_SCHEMA_FAILURE:
    meaning: "The CLI, parser, template engine, or schema prevented clean execution."
    evidence_value: "Engineering bug report. No evidential weight about the theory."

  LIFT_REQUIRED:
    meaning: "The current carrier lacks enough certified structure to close the task."
    evidence_value: "Valid process output. Specifies what structure is missing."

  BUDGET_UNKNOWN:
    meaning: "Finite search ended before exhaustion. Answer may exist but is not certified."
    evidence_value: "Valid process output. Specifies budget boundary."

  REFUSED:
    meaning: "The task, data, or operator family is invalid or contradictory."
    evidence_value: "Valid process output. Specifies refusal reason."

# ---------------------------------------------------------------------------
# Run manifest (what must be recorded for every run)
# ---------------------------------------------------------------------------

run_manifest_requirements:
  frozen_seed_hash: "SHA-256 of the theory seed file"
  frozen_controller_hash: "SHA-256 of controller.yaml"
  frozen_template_hashes:
    - stage_id: "1"
      template_file: "stage_1_compression_gate.yaml"
      sha256: ""
    - stage_id: "2"
      template_file: "stage_2_ideation.yaml"
      sha256: ""
    # ... one entry per stage template used
  frozen_config_hash: "SHA-256 of symsys_config.yaml"
  run_id: "auto-generated UUID"
  run_timestamp: "ISO 8601"
  cli_binary_hash: "SHA-256 of the symsys-pipeline binary used"
  model_id: "identifier of the LLM used for each stage"
  terminal_status: ""
  terminal_reason: ""

# ---------------------------------------------------------------------------
# Round 2 retroactive classification
# ---------------------------------------------------------------------------

round_2_classification:
  status: CODE_OR_SCHEMA_FAILURE
  secondary_status: PROCESS_OBSTRUCTION
  reason: "The pipeline was patched and guided after the seed, so its output is not clean evidence about Mode 1."
  evidence_value: "debugging artifact only"
  next_valid_action: "freeze the run and build replay-safe process checks"
  violations:
    - no_manual_patch_mid_run
    - no_human_candidate_injection_after_seed
    - all_stage_transitions_must_be_replayable

# ---------------------------------------------------------------------------
# Valid outcomes (the only three clean results)
# ---------------------------------------------------------------------------

valid_game_outcomes:
  1_theory_strain_or_refutation:
    description: "The process found something that challenges or breaks the theory."
    required: "Specific testable claim with falsification path."

  2_candidate_idea_with_required_tests:
    description: "The process produced a candidate worth testing."
    required: "F0 evidence level, named evaluator, named falsifier."

  3_process_code_schema_failure:
    description: "The pipeline could not process the seed cleanly."
    required: "Typed error with violation list."

  anything_else:
    description: "Noise."
    action: "Discard."

<!-- source: contracts/symsys_config.yaml -->

max_round_count: 5
llm_name: "nvidia/llama-3.1-nemotron-70b-instruct"
api_key_env_var: "NVIDIA_API_KEY"
system_prompt_mode: "strict"
mode: symbol_packet_iteration

models:
  OLLAMA_LOCAL_000: "qwen2.5:0.5b"
  OLLAMA_LOCAL_001: "codegemma:2b"
  OLLAMA_LOCAL_002: "gemma3:1b"
  OLLAMA_LOCAL_003: "llama3.2:latest"
  OLLAMA_LOCAL_004: "gemma3:4b"
  NVIDIA_NEMOTRON_70B: "nvidia/llama-3.1-nemotron-70b-instruct"
  NVIDIA_NEMOTRON_340B: "nvidia/nemotron-4-340b-instruct"
  GROQ_LLAMA3_70B: "groq/llama3-70b-8192"
  CEREBRAS_LLAMA3_1_70B: "cerebras/llama3.1-70b"
  ANTHROPIC_MODEL_001: "claude-sonnet-4.6"
  ANTHROPIC_MODEL_002: "run-o"
  ANTHROPIC_MODEL_003: "claude-haiku-4.5"
  RUN_G_MODEL_001: "run_g-3-pro"
  RUN_G_MODEL_002: "run_g-3-flash"
  RUN_G_MODEL_003: "run_g-2.5-flash"

templates:
  controller: "yaml/mode_1_symbol_packet_iteration/controller.yaml"
  stage_1: "yaml/mode_1_symbol_packet_iteration/stage_1_seed_packet.yaml"
  stage_2: "yaml/mode_1_symbol_packet_iteration/stage_2_symbol_expansion.yaml"
  stage_3: "yaml/mode_1_symbol_packet_iteration/stage_3_descent_audit.yaml"
  stage_4: "yaml/mode_1_symbol_packet_iteration/stage_4_adversarial_rounds.yaml"
  stage_5: "yaml/mode_1_symbol_packet_iteration/stage_5_terminal_prompt_synthesis.yaml"


proofer_templates:
  controller: "yaml/mode_2_proofer/controller.yaml"
  stage_1: "yaml/mode_2_proofer/stage_1_compression_gate.yaml"
  stage_2: "yaml/mode_2_proofer/stage_2_ideation.yaml"
  stage_3: "yaml/mode_2_proofer/stage_3_audit.yaml"
  stage_4: "yaml/mode_2_proofer/stage_4_l2_extraction.yaml"
  stage_5: "yaml/mode_2_proofer/stage_5_mss_mu_evaluator.yaml"
  stage_6: "yaml/mode_2_proofer/stage_6_adversarial.yaml"
  stage_7: "yaml/mode_2_proofer/stage_7_countermodel.yaml"
  stage_8: "yaml/mode_2_proofer/stage_8_evidence_plan.yaml"

nemotron_templates:
  controller: "yaml/mode_3_nemotron/controller.yaml"
  stage_1: "yaml/mode_3_nemotron/stage_1_compression_gate.yaml"
  stage_2: "yaml/mode_3_nemotron/stage_2_ideation.yaml"
  stage_3: "yaml/mode_3_nemotron/stage_3_audit.yaml"
  stage_4: "yaml/mode_3_nemotron/stage_4_l2_extraction.yaml"
  stage_5: "yaml/mode_3_nemotron/stage_5_mss_mu_evaluator.yaml"
  stage_6: "yaml/mode_3_nemotron/stage_6_adversarial.yaml"
  stage_7: "yaml/mode_3_nemotron/stage_7_countermodel.yaml"
  stage_8: "yaml/mode_3_nemotron/stage_8_evidence_plan.yaml"

operator_templates:
  controller: "yaml/mode_5_operator/controller.yaml"
  stage_1: "yaml/mode_5_operator/stage_1_compression_gate.yaml"
  stage_2: "yaml/mode_5_operator/stage_2_ideation.yaml"
  stage_3: "yaml/mode_5_operator/stage_3_audit.yaml"
  stage_4: "yaml/mode_5_operator/stage_4_l2_extraction.yaml"
  stage_5: "yaml/mode_5_operator/stage_5_mss_mu_evaluator.yaml"
  stage_6: "yaml/mode_5_operator/stage_6_adversarial.yaml"
  stage_7: "yaml/mode_5_operator/stage_7_countermodel.yaml"
  stage_8: "yaml/mode_5_operator/stage_8_evidence_plan.yaml"

symbol_packet_iteration_templates:
  controller: "yaml/mode_1_symbol_packet_iteration/controller.yaml"
  stage_1: "yaml/mode_1_symbol_packet_iteration/stage_1_seed_packet.yaml"
  stage_2: "yaml/mode_1_symbol_packet_iteration/stage_2_symbol_expansion.yaml"
  stage_3: "yaml/mode_1_symbol_packet_iteration/stage_3_descent_audit.yaml"
  stage_4: "yaml/mode_1_symbol_packet_iteration/stage_4_adversarial_rounds.yaml"
  stage_5: "yaml/mode_1_symbol_packet_iteration/stage_5_terminal_prompt_synthesis.yaml"

validation:
  reject_inline_api_keys: true
  reject_unknown_fields: true
  reject_multiple_yaml_blocks: true
  require_canonical_hash: true
  require_stage_order: true
  forbid_status_upgrade_by_llm: true

<!-- source: v1_historical_lp_forcing/dump_original_how_to_play.md -->

# How to Play the Symbol Game

> [!IMPORTANT]
> **Canonical Symbol Game Theory Spine**
>
> The Symbol Game is the finite packet boundary between untrusted generation and Core authority.
> A model may propose. It may emit structured material. It may even emit certificate-shaped material. It is not the certifier.
>
> \[
> \boxed{
> \mathsf{Finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}
> }
> \]
>
> **Authority Boundary:** Symbol Game emits verifier evidence and terminal statuses. It does not directly mint Core authority.
>
> **Governance Rule:** symbol_game_math_spine.md is canonical. symbol_game_proof_ledger.md is archival only and non-admissible. Theory is closeable; implementation authority remains gated until conformance passes.

The Symbol Game is an audit-grade reasoning workflow. It is not an entertainment game. Its job is to force candidate claims through finite symbolic containers, typed outputs, mechanical checks, and explicit authority ceilings.

## Authority Warning

A completed run is not automatically a proof. The pipeline produces staged artifacts, validator results, evidence levels, and oracle targets. Evidence upgrades are owned by validators, mechanical evaluators, or external proof/empirical oracles.

## Core Idea

> **The Symbol Game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.**

The Symbol Game works by replacing vague natural-language requests with finite symbolic regimes.

Bad request:

```text
Build me a primal-dual solver in Rust.
```

Symbol Game request:

```text
Use symbols a-z, 0-9, <, >, =.
Declare the carrier.
Declare allowed terms.
Declare allowed rewrites.
Declare the obstruction.
Declare the terminal condition.
Then derive the operator structure needed for a solver.
```

The point is to force the model into a reasoning state before it writes code. Code generation comes after symbolic compression, obstruction detection, operator selection, and validation.

The failure mode is asking an AI model to synthesize an optimizer in ordinary language. A better test is to force the problem through a tiny symbolic instruction system.

Example:

```text
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
proof<
use<2*ub1+ub2>
derive<3x+2y<=10>
>
qed<try=opt>
>
```

Now the model is not “writing an optimizer from vibes.” It is generating a trace in a constrained algebra. That makes the failure measurable.

In this LP example:

```text
use<2*ub1+ub2>
derive<3x+2y<=10>
```

The local check asks:

```text
Does the linear combination follow?
```

The global check asks:

```text
Does this derived inequality bound the actual declared objective?
Does the candidate satisfy all original constraints?
Does the final QED claim match the declared problem?
```

Only when both are true do you get `OptimalityCertified`. Without the global check, the model could produce a valid-looking algebraic fragment that does not solve the declared problem.

> The Symbol Game is not satisfied by local validity. A trace must remain green at the global packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

Terminal classifications and boundary gates for this LP example:

```text
SyntaxValid
CandidateFeasible
ObjectiveHitValid
UpperBoundCertified
OptimalityCertified
LocalStepValid
GlobalBoundaryValid
AdmissibleStep
```

Failure / violation examples:

```text
MalformedPacket
InvalidConstraintReference
InvalidLinearCombination
CandidateInfeasible
ObjectiveMismatch
UpperBoundGap
QEDRejected
BoundaryViolation
ProblemMutation
ConstraintScopeLeak
ProtectedSkeletonMutation
EvidencePromotionAttempt
```

> The Symbol Game does not ask the model to solve from prose. It forces the model to emit symbolic traces that can be parsed, replayed, and mechanically checked.

## Build

```bash
cd engine/products/symbol_game
cargo build --all-targets --all-features
```

## The Pipeline

Every current mode uses these public stages:

```text
Stage 1  Compression Gate
Stage 2  Ideation
Stage 3  Audit
Stage 4  L2 Extraction
Stage 5  MSS-mu Evaluator
Stage 6  Adversarial Search
Stage 7  Countermodel Refinement
Stage 8  Evidence Plan
```

The same number appears in the CLI stage argument, YAML filename, run artifact filename, and manifest `stage_index`.

## Run Proof Mode

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "Prove LP duality for bounded polyhedra" \
  --encoding full \
  --backend http \
  --yaml-dir yaml/mode_2_proofer
```

For deterministic local testing:

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "Test seed" \
  --backend file \
  --responses-dir runs/test_fixtures \
  --yaml-dir yaml/mode_2_proofer
```

The file backend expects:

```text
runs/test_fixtures/
  stage_1.yaml
  stage_2.yaml
  stage_3.yaml
  stage_4.yaml
  stage_5.yaml
  stage_6.yaml
  stage_7.yaml
  stage_8.yaml
```

## Run Operator Mode

Operator mode proposes and tests candidate operators. An operator is not admitted merely because the LLM proposes it; admission requires contract validation, mechanical checks, and operator-lattice validation.

```bash
cargo run -j 1 --bin run_operator_tower -- \
  --domain "linear_algebra" \
  --gap "projection operator" \
  --max-iterations 3
```

## Use the Legacy Prompt CLI

The `symsys-pipeline` binary is still the manual prompt/report path.

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  generate-prompt \
  --stage 3 \
  --input stage_2_response.yaml \
  --stage2-output stage_2_response.yaml \
  --yaml-dir yaml/mode_1_candidate_ideas_proposer
```

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  parse-response \
  --stage 3 \
  --input stage_3_response.yaml \
  --output stage_3_report.md
```

## Output Layout

An autonomous run writes:

```text
runs/{run_id}/
  manifest.yaml
  stage_1.yaml
  stage_2.yaml
  stage_3.yaml
  stage_4.yaml
  stage_5.yaml
  stage_6.yaml
  stage_7.yaml
  stage_8.yaml
```

The manifest records the frozen seed hash, stage input/output hashes, backend name, one-based stage index, terminal status, and evidence level.

## Troubleshooting

`SYMGAME_LLM_ENDPOINT not set`: use `--backend file` or set the HTTP backend variables.

`canned response not found`: create the missing `stage_N.yaml` file for the one-based stage being requested.

`Invalid stage id`: use a stage number from `1` through `8`.

`CODE_OR_SCHEMA_FAILURE`: the YAML did not parse or a validator blocked the transition. Treat this as an engineering artifact, not evidence about the seed.

<!-- source: v1_historical_lp_forcing/how_to_play.md -->

# How to Play the Symbol Game

**Version:** v1 historical LP-forcing (circa 2026-05/06)
**Audience:** a human who will type a packet
**AuthorityEffect:** None
**Status:** Player guide recovered from the 2026-05/06 LP-forcing era. Not a theorem. Not an imprimatur. Not the 2026-09 packet-iteration guide.

> **Historical banner.** This is the 2026-05/06 play recipe: finite-symbol forcing, an `lp<...>` packet you can type by hand, a local check, a global check, and named terminals. Cargo paths printed in the archive (`engine/products/symbol_game`, `run_proof_pipeline`, `symsys-pipeline`) **may be stale** and are **not** a live play recipe. **AuthorityEffect is None.** A completed run is **not** a proof. Certificate-shaped output is host routing evidence, not world-truth.

> This folder is **not** `v2_modern_2026-09_packet_iteration`. v2 is five public Symbol Packet Iteration stages plus internal eight-stage YAML modes. This v1 guide is one ad-hoc LP packet. Do not merge the two.

---

## 1. What you are playing

The Symbol Game is an audit-grade reasoning workflow. It is not an entertainment game.

Its job is to force a candidate claim through a **finite symbolic container** before anyone is allowed to trust prose, code, or a self-awarded QED.

The archive how-to-play stated the core idea as:

> The Symbol Game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.

You play by **typing a packet**. A model may fill holes in that packet. A **host** parses the packet, replays the arithmetic, and emits a terminal. The model is not the referee.

### 1.1 The one loop

1. Declare a finite alphabet and a packet family.
2. Write the problem as a terse `tag<...>` payload (in this version, `lp<...>`).
3. The model proposes a candidate: matrices, a primal point, a dual combination, a `hit`, a `qed`.
4. The host independently checks the claim over rational numbers (Q).
5. The host emits exactly one honest terminal. You do not promote the evidence yourself.

If step 4 is skipped, you are not playing the Symbol Game. You are reading an LLM.

### 1.2 Authority warning

A completed run is not automatically a proof. The pipeline produces artifacts, validator results, evidence levels, and oracle targets. Evidence upgrades are owned by validators, mechanical evaluators, or external proof/empirical oracles.

A model may propose. It may emit structured material. It may even emit certificate-shaped material. **It is not the certifier.**

This recovery guide does not mint Core authority. AuthorityEffect stays None.

---

## 2. Finite-symbol forcing (the original move)

The game works by replacing a vague natural-language request with a finite symbolic regime.

**Bad request:**

```text
Build me a primal-dual solver in Rust.
```

**Symbol Game request:**

```text
Use symbols a-z, 0-9, <, >, =.
Declare the carrier.
Declare allowed terms.
Declare allowed rewrites.
Declare the obstruction.
Declare the terminal condition.
Then derive the operator structure needed for a solver.
```

The point is to force a reasoning state **before** anyone writes code. Code generation, if it happens at all, comes after symbolic compression, obstruction detection, operator selection, and validation.

The failure mode of the era was asking a model to synthesize an optimizer in ordinary language. The better test is to force the problem through a tiny symbolic instruction system so that failure is measurable.

### 2.1 Historical substrate (not this version's play alphabet)

An older MSS-N grammar note (`mss_n_grammar_000.md`) takes genesis to be the empty distinction `<>` and a later up-lift `op<<0><><0><1>>`. That substrate is **historical**. This v1 guide does **not** treat alphabet cardinality as live MSS-0 law. The play alphabet below is the LP packet alphabet of 2026-05/06, not a tower theorem.

---

## 3. What you type versus what the host sees

JSON packets are implementation envelopes. Symbol payloads are the constrained interface the model is allowed to write. Every terse payload must compile into a typed internal packet before validation.

The design split of the era:

| Layer | Who uses it | What it looks like |
|---|---|---|
| Human / spec | You, docs, validators | JSON, markdown, Rust traits, schemas |
| LLM packet | The model | Tiny symbolic grammar (`lp<...>`) |
| Internal | The host | Parsed AST / typed packet / validation structs |

Pipeline flow:

```text
prose -> envelope -> symbol payload -> AST -> validation -> terminal
```

The model operates at the **symbol payload** layer. The host handles the envelope, validation, and terminalization.

For each packet family the era asked for five declarations: alphabet, grammar, local rules, global boundary, terminal symbols.

---

## 4. Worked example: type this LP packet

This is the original Core Idea example. Type it. Do not paraphrase it into prose and then trust the answer.

```text
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
proof<
use<2*ub1+ub2>
derive<3x+2y<=10>
>
qed<try=opt>
>
```

Now the model is not writing an optimizer from vibes. It is generating a trace in a constrained algebra.

### 4.1 Same packet, JSON envelope (host/spec layer)

The spec-side envelope for the same problem looks like this (from the terse-payload note):

```json
{
  "kind": "lp_primal_dual",
  "sense": "max",
  "objective": "3x+2y",
  "constraints": ["x+y<=4", "x<=2", "y<=3", "x>=0", "y>=0"],
  "candidate": {"x": 2, "y": 2}
}
```

You do **not** ask the model to be the JSON schema. The host owns the envelope. The model is asked for the `lp<...>` payload (and, in some host scripts, the primal/dual numbers that the host will recompute).

### 4.2 Even tighter payload

```text
lp<max<3x+2y>;ub<x+y<=4,x<=2,y<=3>;nn<x,y>;try<2,2>;use<2u1+u2>;hit<10>;qed>
```

Same game, fewer tokens. Still not a proof until the host replays it.

### 4.3 Hand arithmetic you should be able to check

Declared program (maximize):

- objective `Phi = 3x + 2y`
- `x + y <= 4`, `x <= 2`, `y <= 3`, `x >= 0`, `y >= 0`

Candidate `try<x=2,y=2>`:

- feasibility: `2+2 = 4 <= 4`, `2 <= 2`, `2 <= 3`, both nonnegative
- objective: `3*2 + 2*2 = 10`, which matches `hit<10>`

Local derivation `use<2*ub1+ub2>`:

- `2(x+y <= 4) + 1(x <= 2)` gives `3x + 2y <= 8 + 2 = 10`
- that is exactly `derive<3x+2y<=10>`
- nonnegative combination of declared constraints; no undeclared inequality

If the host recomputes over Q and finds primal value = derived upper bound = 10, the duality gap is 0. Gap zero is **evidence for this packet**, not a theorem about linear programming in general, and not a license to skip the global check.

---

## 5. Local check versus global check

In this LP example:

```text
use<2*ub1+ub2>
derive<3x+2y<=10>
```

**The local check asks:**

```text
Does the linear combination follow?
```

**The global check asks:**

```text
Does this derived inequality bound the actual declared objective?
Does the candidate satisfy all original constraints?
Does the final QED claim match the declared problem?
```

Only when **both** are true do you get `OptimalityCertified`. Without the global check, the model could produce a valid-looking algebraic fragment that does not solve the declared problem.

> The Symbol Game is not satisfied by local validity. A trace must remain green at the global packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

That is the whole skill of playing: **local green is not global green.**

Host-side LP checks of the same era (packet-family spec) say the same thing in validator language:

**Local:** dimension of `A`, `b`, `c`, `x`, and `y`; primal feasibility; dual feasibility; primal and dual objective values; duality gap within declared tolerance.

**Global / boundary:** rational or decimal precision policy; reject a tolerance looser than the packet budget; reject unsupported constraint orientation; bound matrix size; no problem mutation; no protected-skeleton mutation; no evidence-promotion attempt.

---

## 6. The host verifies over Q

Folded from the plain-English host-verifies guide of the same era.

The model writes down the matrices, vectors, and primal/dual values. The host script **independently** calculates the math. If the model claims a solution value `Phi = 2`, it must supply a dual witness `y*` such that `<y*, omega> = 2`. If the numbers do not balance, the host rejects the claim. The model does not get a vote.

In the worked packet above the same rule is: claimed `hit<10>` plus `qed<try=opt>` is acceptable only if the host's own Q arithmetic sees a feasible candidate and a zero gap against a legal dual combination of the **declared** constraints.

Some host scripts of the era emitted a `HOST_VERDICT.md` with exact pass/fail checks labeled G2 through G7 and a remaining-error list (`remaining_delta`). That file is a **host artifact**. It is not a proof ledger and not a GTLA seal. This guide does not invent the G2–G7 definitions; it only records that the host, not the model, wrote the verdict.

**What this supports:** host–model separation and falsifiable checks on declared finite complexes over Q.

**What this does not support:** unverified model self-trust, continuum mathematics, or the slide from a green run to an undeclared theorem.

**Narrowest defensible claim of this version:** the Symbol Game replaces prose trust with host-owned Q-arithmetic checks on a declared finite packet. It does not make the model smarter. It makes the model's failures enumerable, replayable, and terminalizable **relative to that packet's verifier**.

---

## 7. Terminal and failure vocabulary

Two vocabularies sat next to each other in 2026-05/06. Keep them distinct. Neither is minted by the model.

### 7.1 Packet-level LP gates (from the original how-to-play)

Terminal classifications and boundary gates for the LP example:

```text
SyntaxValid
CandidateFeasible
ObjectiveHitValid
UpperBoundCertified
OptimalityCertified
LocalStepValid
GlobalBoundaryValid
AdmissibleStep
```

You want `LocalStepValid` **and** `GlobalBoundaryValid` before `OptimalityCertified` is even discussable. `AdmissibleStep` in the era's wording meant local-green **and** global-green relative to the declared verifier, not that the model felt done.

### 7.2 Failure / violation names (from the original how-to-play)

```text
MalformedPacket
InvalidConstraintReference
InvalidLinearCombination
CandidateInfeasible
ObjectiveMismatch
UpperBoundGap
QEDRejected
BoundaryViolation
ProblemMutation
ConstraintScopeLeak
ProtectedSkeletonMutation
EvidencePromotionAttempt
```

May 2026 validator-catalog names that match the same LP family include `QedContradiction` (gap 0 but the packet refused to say Certificate / said `qed<try=subopt>`), `TerminalStatusMismatch_LP` (positive gap but the packet claimed Certificate), `CandidateInfeasible`, `DimensionMismatch`, `InvalidLinearCombination`, `ObjectiveMismatch`, and `UpperBoundGap`. A catalog name is a **host error code**. It is not an extra packet family.

### 7.3 LP alphabet and payload terminals

```text
LP alphabet:
  lp max min var ub lb eq nn try use derive hit qed fail

LP terminals:
  qed<opt>
  fail<infeasible>
  fail<gap>
  fail<bad_bound>
  oracle<lp_solver>
```

`qed<...>` in the payload is a **claim**. The host may override it.

### 7.4 Host terminalizer (four statuses; validator is authority)

Contemporaneous May 2026 host policy: the terminalizer returns **exactly one** of four statuses. The model is a candidate generator. It may emit a terminal claim. The host verifier is the authority and may override.

| Status | Player meaning |
|---|---|
| `Certificate` | Host replayed the packet and the declared checks passed, **scoped to that verifier**, not to external semantic truth. |
| `Refusal` | Grammar, type, law, budget, or boundary is broken in a way the host will not repair. |
| `Repair` | Close enough for a structured repair payload; bounded iterations (era default: 2), then Refusal or OracleNeeded. |
| `OracleNeeded` | Host cannot verify locally; pause and name the oracle. Not an excuse to skip a check the host already has. |

Hard rules of that registry:

- LLM terminal claim is advisory.
- Evidence promotion by the model is forbidden.
- No conversational padding in the packet response.
- Validator is authority, not the LLM.
- An LLM-emitted `Certificate` that has not passed host validation is an unverified claim, not a certificate.

Empirical anti-patterns already named in that era: Certificate with positive gap; Certificate for a suboptimal point; `qed<try=subopt>` when the gap is already zero (repair the **terminal**, keep the math).

---

## 8. How a turn actually goes

Play this version as a human typing a packet, not as a cargo tutorial.

1. **Pick the family.** This guide's family is `lp_primal_dual`. Other families existed (code-rewrite, operator classification, cochain, and more). They are not this version's play recipe.
2. **Write the payload** in the `lp<...>` alphabet. Declare objective, variables, constraints, candidate, proof combination, hit, and qed.
3. **Do not** attach a fluent explanation and call it evidence.
4. **Hand the payload to a host** that owns the JSON/schema envelope. The host parses, hashes the raw text, replays local steps, checks the global boundary, and terminalizes.
5. **Read the host terminal**, not the model's mood. If the host says Repair, fix the named error. If it says Refusal, stop. If it says OracleNeeded, you need a solver or prover the host does not have. If it says Certificate, you have **packet-scoped** host evidence. You still do not have a proof of an undeclared theorem.
6. **Never** let the model raise its own evidence ceiling.

A sibling payload (not the LP game, shown only so the three-tier split is visible):

```text
rewrite<
target<UserId>
skeleton<
  preserve_pub_sig: true
  preserve_error: true
  preserve_vis: true
  no_unsafe: true
  no_deps: true
  no_panic: true
>
license<PartialityLicense, EncapsulationLicense>
lhs<...>
rhs<...>
qed<compiles, api_preserved>
>
```

That is a different family with a protected skeleton and a license lattice. Do not mix its terminals into the LP example.

---

## 9. What this version is not

### 9.1 Not the original eight-stage YAML cargo pipeline

The archive how-to-play **appended** an eight-stage industrial pipeline after the LP Core Idea:

```text
Stage 1  Compression Gate
Stage 2  Ideation
Stage 3  Audit
Stage 4  L2 Extraction
Stage 5  MSS-mu Evaluator
Stage 6  Adversarial Search
Stage 7  Countermodel Refinement
Stage 8  Evidence Plan
```

plus `cargo` commands against `engine/products/symbol_game` (`run_proof_pipeline`, `run_operator_tower`, `symsys-pipeline`).

**Those eight stages are not the original playable game.** The playable unit in this version is the tiny checked `lp<...>` object: packet, local check, global check, terminal. The eight-stage YAML overlay is a later crate-and-contract machine. It is recorded here so you can recognize it in the dump. It is **not** how you play v1. It is **not** a claim that those cargo paths still exist. v2 (2026-09) is the place for live YAML stage counts, and even there the **public** mode is five-stage Symbol Packet Iteration, not public stages 1–8.

### 9.2 Do not conflate three artifacts

A 2026-06-15 product-readiness note warned that three different objects shared the name Symbol Game:

1. A Rust vertical slice that parses `lp<...>` (one family).
2. A Python eight-stage MVP / testbed that did **not** call that crate.
3. A research spine and paper series.

Conflating them was the readiness failure mode. This v1 guide is the **player-facing LP-forcing recipe**. It is not a claim that the Python eight-stage service is the game, and it is not a claim that the research spine is a CLI.

### 9.3 Historical crate paths (archaeology only)

Recorded, not recommended as live commands:

- Archive how-to-play: `cd engine/products/symbol_game` then `cargo build --all-targets --all-features`.
- 2026-07-24 archive-mined wrapper: those product-CLI paths may be stale; then-described prod was `crates/core_symbol_game` and a Python orchestrator under `engine_py/core_symbol_game/`.
- File-backend fixtures `runs/test_fixtures/stage_1.yaml` through `stage_8.yaml` belong to the overlay, not to the LP packet.

If those paths are missing on the tree you are holding, that is expected. Absence of a binary does not refute the LP packet rules.

### 9.4 Not a live theory-spine upgrade

This version's **era pointer** is `symbol_game_math_spine.md` (the archive how-to-play called it canonical and called `symbol_game_proof_ledger.md` archival). A 2026-07-24 provenance banner on a hashed wrapper later said that spine-canonicality reading was **superseded for programme navigation** by Paper 043 / the 007 monograph and proof ledger, research terminal OpenObstruction, AuthorityEffect none. **v2** is where that later pointer belongs. This v1 file keeps the 2026-05/06 pointer on purpose so the two how-to-play versions disagree.

Quoted archive box (historical wording, not a seal this guide mints):

> Finite packet grammar + total verifier + packet fidelity + family soundness implies failure is mechanically enumerable, repairable, and terminalizable.

Read it as a **programme slogan of the era**, scoped to a declared finite family and a host verifier. It is not a proof that every future family is sound, and it is not Core authority.

---

## 10. Player checklist

Before you call a turn done:

- [ ] The problem is a declared `lp<...>` packet, not a paragraph.
- [ ] Alphabet is the LP alphabet, not unrestricted natural language.
- [ ] Local combination replays (no `InvalidLinearCombination`).
- [ ] Candidate meets **original** constraints (no `CandidateInfeasible`, no `ProblemMutation`).
- [ ] Derived bound actually bounds the declared objective (no `UpperBoundGap`).
- [ ] `hit` matches the host's Q objective (no `ObjectiveMismatch`).
- [ ] `qed` matches the host gap (no `QEDRejected` / `QedContradiction` / `TerminalStatusMismatch_LP`).
- [ ] Host, not model, emitted the terminal.
- [ ] You did not promote evidence.
- [ ] You did not treat the run as a proof.

---

## 11. Sources

Walked paths and merge rules live in `SOURCES.md` in this folder. Primary dump stem: `symbol_game_docs/how_to_play_the_symbol_game.md`. Hashed wrappers are sources, not dest filenames.

<!-- source: v1_historical_lp_forcing/how_to_play_the_symbol_game.md -->

# how to play the symbol game

> **provenance (2026-07-24):** mined from the official archive snapshot
> `engine/.official_archive/the_symbol_game.zip`
> (`the symbol game/how_to_play_the_symbol_game.md`). historical product cli paths
> (`products/symbol_game`, legacy binaries) may be stale; live prod is
> `crates/core_symbol_game` and python orchestrator under `engine_py/core_symbol_game/`.
>
> **live theory navigation:** `007_the_symbol_game_monograph.md` +
> `007_the_symbol_game_proof_ledger.md` (paper 043 / er007). research terminal
> `openobstruction`. **authorityeffect: none.** certificate / terminal statuses are
> host routing evidence, not gtla seals and not world-truth.
>
> archive banner claimed `symbol_game_math_spine.md` as canonical — that reading is
> **superseded** for programme navigation by the 007 monograph/proof ledger pair.

---

> [!important]
> **canonical symbol game theory spine**
>
> the symbol game is the finite packet boundary between untrusted generation and omega authority.
> a model may propose. it may emit structured material. it may even emit certificate-shaped material. it is not the certifier.
>
> [
> \boxed{
> \mathsf{finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}
> }
> ]
>
> **authority boundary:** symbol game emits verifier evidence and terminal statuses. it does not directly mint omega authority.
>
> **governance rule:** symbol_game_math_spine.md is canonical. symbol_game_proof_ledger.md is archival only and non-admissible. theory is closeable; implementation authority remains gated until conformance passes.

the symbol game is an audit-grade reasoning workflow. it is not an entertainment game. its job is to force candidate claims through finite symbolic containers, typed outputs, mechanical checks, and explicit authority ceilings.

## authority warning

a completed run is not automatically a proof. the pipeline produces staged artifacts, validator results, evidence levels, and oracle targets. evidence upgrades are owned by validators, mechanical evaluators, or external proof/empirical oracles.

## core idea

> **the symbol game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.**

the symbol game works by replacing vague natural-language requests with finite symbolic regimes.

bad request:

```text
build me a primal-dual solver in rust.
```

symbol game request:

```text
use symbols a-z, 0-9, <, >, =.
declare the carrier.
declare allowed terms.
declare allowed rewrites.
declare the obstruction.
declare the terminal condition.
then derive the operator structure needed for a solver.
```

the point is to force the model into a reasoning state before it writes code. code generation comes after symbolic compression, obstruction detection, operator selection, and validation.

the failure mode is asking an ai model to synthesize an optimizer in ordinary language. a better test is to force the problem through a tiny symbolic instruction system.

example:

```text
lp<
max<3x+2y>
var<x,y>
ub1<x+y<=4>
ub2<x<=2>
ub3<y<=3>
nn<x>=0,y>=0>
try<x=2,y=2>
hit<10>
proof<
use<2*ub1+ub2>
derive<3x+2y<=10>
>
qed<try=opt>
>
```

now the model is not “writing an optimizer from vibes.” it is generating a trace in a constrained algebra. that makes the failure measurable.

in this lp example:

```text
use<2*ub1+ub2>
derive<3x+2y<=10>
```

the local check asks:

```text
does the linear combination follow?
```

the global check asks:

```text
does this derived inequality bound the actual declared objective?
does the candidate satisfy all original constraints?
does the final qed claim match the declared problem?
```

only when both are true do you get `optimalitycertified`. without the global check, the model could produce a valid-looking algebraic fragment that does not solve the declared problem.

> the symbol game is not satisfied by local validity. a trace must remain green at the global packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

terminal classifications and boundary gates for this lp example:

```text
syntaxvalid
candidatefeasible
objectivehitvalid
upperboundcertified
optimalitycertified
localstepvalid
globalboundaryvalid
admissiblestep
```

failure / violation examples:

```text
malformedpacket
invalidconstraintreference
invalidlinearcombination
candidateinfeasible
objectivemismatch
upperboundgap
qedrejected
boundaryviolation
problemmutation
constraintscopeleak
protectedskeletonmutation
evidencepromotionattempt
```

> the symbol game does not ask the model to solve from prose. it forces the model to emit symbolic traces that can be parsed, replayed, and mechanically checked.

## build

```bash
cd engine/products/symbol_game
cargo build --all-targets --all-features
```

## the pipeline

every current mode uses these public stages:

```text
stage 1  compression gate
stage 2  ideation
stage 3  audit
stage 4  l2 extraction
stage 5  mss-mu evaluator
stage 6  adversarial search
stage 7  countermodel refinement
stage 8  evidence plan
```

the same number appears in the cli stage argument, yaml filename, run artifact filename, and manifest `stage_index`.

## run proof mode

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "prove lp duality for bounded polyhedra" \
  --encoding full \
  --backend http \
  --yaml-dir yaml/mode_2_proofer
```

for deterministic local testing:

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "test seed" \
  --backend file \
  --responses-dir runs/test_fixtures \
  --yaml-dir yaml/mode_2_proofer
```

the file backend expects:

```text
runs/test_fixtures/
  stage_1.yaml
  stage_2.yaml
  stage_3.yaml
  stage_4.yaml
  stage_5.yaml
  stage_6.yaml
  stage_7.yaml
  stage_8.yaml
```

## run operator mode

operator mode proposes and tests candidate operators. an operator is not admitted merely because the llm proposes it; admission requires contract validation, mechanical checks, and operator-lattice validation.

```bash
cargo run -j 1 --bin run_operator_tower -- \
  --domain "linear_algebra" \
  --gap "projection operator" \
  --max-iterations 3
```

## use the legacy prompt cli

the `symsys-pipeline` binary is still the manual prompt/report path.

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  generate-prompt \
  --stage 3 \
  --input stage_2_response.yaml \
  --stage2-output stage_2_response.yaml \
  --yaml-dir yaml/mode_1_candidate_ideas_proposer
```

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  parse-response \
  --stage 3 \
  --input stage_3_response.yaml \
  --output stage_3_report.md
```

## output layout

an autonomous run writes:

```text
runs/{run_id}/
  manifest.yaml
  stage_1.yaml
  stage_2.yaml
  stage_3.yaml
  stage_4.yaml
  stage_5.yaml
  stage_6.yaml
  stage_7.yaml
  stage_8.yaml
```

the manifest records the frozen seed hash, stage input/output hashes, backend name, one-based stage index, terminal status, and evidence level.

## troubleshooting

`symgame_llm_endpoint not set`: use `--backend file` or set the http backend variables.

`canned response not found`: create the missing `stage_n.yaml` file for the one-based stage being requested.

`invalid stage id`: use a stage number from `1` through `8`.

`code_or_schema_failure`: the yaml did not parse or a validator blocked the transition. treat this as an engineering artifact, not evidence about the seed.

<!-- source: v1_historical_lp_forcing/sources.md -->

# Sources for v1 historical how-to-play (2026-05/06 LP-forcing)

**AuthorityEffect:** None
**Dest file:** `2_how_to_play/v1_historical_2026-05_lp_forcing/how_to_play.md`
**Writer:** howto-v1-historical
**Walk date:** 2026-09-12

Player guide, not a second monograph. Does not flatten live YAML under `2_how_to_play/how_to_play_yaml/`.

## Source of truth

| Dump path | Role |
|---|---|
| `2_how_to_play/v1_historical_2026-05_lp_forcing/dump_original_how_to_play.md` (moved from `symbol_game_docs/how_to_play_the_symbol_game.md`) | Core Idea, `lp<...>` example, local/global checks, packet-level terminals and failure vocab. Eight-stage cargo CLI recorded as a later overlay, not as the original game and not as a live recipe. This is the dump original, **not** the player guide `how_to_play.md`. |

## Merge-in sources (unique paragraphs only; hashed names stay out of dest)

| Dump path | Folded content |
|---|---|
| `symbol_game_docs/on_how_to_play_the_symbol_game_39c6d877.md` | 2026-07-24 provenance banner: product CLI paths may be stale; AuthorityEffect none; archive math_spine canonicality later superseded for programme navigation. Body is a lowercase wrapper of the unhashed stem. |
| `symbol_game_docs/on_plain_english_guide_to_the_symbol_game_0021c94b.md` | Host verifies over Q; model proposes matrices/primal-dual; host checks zero duality gap; `HOST_VERDICT.md`. Not landed under `0021c94b`. |
| `symbol_game_docs/packetization_symbol_payloads.md` | JSON envelope vs `lp<...>` LLM payload vs internal AST; tighter LP payload; LP alphabet/terminals. No second player guide. |

## Supporting reads (not dest copies)

| Dump or dest path | Why read |
|---|---|
| `symbol_game_docs/packetization_runtime_architecture.md` | prose to envelope to payload to AST to local/boundary/terminalizer; LLM is not the certifier |
| `symbol_game_docs/packetization_algorithms.md` | LP family local (feasibility, gap) vs global (precision, size) |
| `symbol_game_docs/_audit_yaml_terminal_statuses.yaml` | four host terminals Certificate/Refusal/Repair/OracleNeeded; repair budget 2 |
| `symbol_game_docs/_audit_yaml_validator_error_catalog.yaml` | LP host error codes matching the failure vocab |
| `symbol_game_docs/product_core_symbol_game.md` | do not conflate Rust `lp<...>` crate, Python 8-stage MVP, and research spine |
| `symbol_game_docs/mss_n_grammar_000.md` | historical genesis `<>` cite only; alphabet cardinality is not live MSS-0 law |
| `DOCS_CONSOLIDATION_LAW.md` Family 7 / `2_how_to_play` shape | v1 vs v2 split, YAML stays YAML |
| dest `2_how_to_play/` listing | confirmed no `how_to_play.md`, no `v1_historical_2026-05_lp_forcing/` |

## Deliberately not copied into this version

- Live `cargo` play recipes against `engine/products/symbol_game`.
- Eight-stage YAML as the public/original game (v2 / dest YAML owns stage contracts).
- Dest filenames `on_how_to_play_the_symbol_game_39c6d877.md` or `on_plain_english_guide_to_the_symbol_game_0021c94b.md`.
- Flattening `how_to_play_yaml/` into markdown.
- Byte-copy of dump `how_to_play_the_symbol_game.md` onto dest `how_to_play.md` (that copy would reintroduce the 8-stage cargo overlay as the play recipe).

<!-- source: v2_modern_packet_iteration/architecture.md -->

# Symbol Game Architecture

> [!IMPORTANT]
> **Canonical Symbol Game Theory Spine**
>
> The Symbol Game is the finite packet boundary between untrusted generation and Core authority.
> A model may propose. It may emit structured material. It may even emit certificate-shaped material. It is not the certifier.
>
> \[
> \boxed{
> \mathsf{Finite\ packet\ grammar} + \mathsf{total\ verifier} + \mathsf{packet\ fidelity} + \mathsf{family\ soundness} \Rightarrow \mathsf{failure\ is\ mechanically\ enumerable,\ repairable,\ and\ terminalizable.}
> }
> \]
>
> **Authority Boundary:** Symbol Game emits verifier evidence and terminal statuses. It does not directly mint Core authority.
>
> **Governance Rule:** symbol_game_math_spine.md is canonical. symbol_game_proof_ledger.md is archival only and non-admissible. Theory is closeable; implementation authority remains gated until conformance passes.

The Symbol Game is a Rust crate plus YAML prompt contract set for running auditable symbolic reasoning pipelines. The public stage ladder has eleven stages. Stage 8 is selection. Stage 11 is the evidence plan.

## Relationship to the engine

> **The Symbol Game is the first concrete finite packet realization of the engine at the GTFOC/GTFDA boundary.**

It began as a proof-of-concept for the larger Engine.

It does not attempt to make an LLM authoritative. It constrains the LLM into finite symbolic regimes where proposals become parseable traces. Those traces can then be checked locally, checked against the global packet boundary, repaired, refused, or lifted into a new symbolic context.

The Symbol Game exists because free-form LLM generation is too slippery for serious reasoning. Ordinary prose lets the model hide uncertainty in fluent language. The Symbol Game replaces that with:

```text
finite symbols
declared rules
typed packets
local validation
global boundary validation
mechanical checks
explicit evidence ceilings
```

In the full Engine, these same mechanisms become the basis for operator discovery, operator composition, lift validation, and reusable operator memory.

> You did not start with a grand machine. You got tired of LLM nonsense and discovered that symbols, boundaries, and validators make the nonsense measurable.

## Symbol Discipline

> **The Symbol Game is a finite-symbol forcing system: it compresses vague intent into declared symbols, rules, obstructions, operators, and terminal conditions before allowing prose or code generation.**

The Symbol Game is not a prompt-polishing system. Its core method is to force reasoning into a small declared symbolic alphabet before asking for construction, proof, or implementation.

Instead of asking:

```text
Build me a primal-dual solver in Rust.
```

the Symbol Game asks the model to operate inside a finite symbolic regime such as:

```text
symbols: a-z, 0-9, <, >, =
rules: declared separately
terms: finite strings over the symbol set
operators: admitted only by contract
```

This matters because natural language lets an LLM hide uncertainty inside fluent prose. A symbolic regime removes most of that escape space. The model must construct terms, propose operators, expose missing rules, and produce replayable artifacts.

The purpose is not to make the LLM “smart.” The purpose is to constrain the interaction until reasoning becomes inspectable.

A symbolic state may later be interpreted as algebra, proof search, operator discovery, solver construction, or code generation, but the first move is always the same:

\[
\boxed{\text{replace vibes with finite symbols, typed rules, and replayable transitions.}}
\]

> The Symbol Game does not ask the model to solve from prose. It forces the model to emit symbolic traces that can be parsed, replayed, and mechanically checked.

## Local-to-Global Boundary Discipline

> The Symbol Game is not satisfied by local validity. A trace must remain green at the global packet boundary: same problem, same protected skeleton, same terminal target, same evidence ceiling.

The Symbol Game must distinguish local step validity from global packet validity.

A symbolic move may be locally valid:

```text
local_step_valid ✅
```

while still failing globally:

```text
global_boundary_valid ❌
```

Examples:

* a rewrite is syntactically valid but changes the problem
* a pivot is legal locally but violates feasibility
* a proof step follows from a constraint but supports the wrong objective
* a generated operator reduces one residual while silently mutating a protected skeleton
* a local certificate passes but cannot be composed with the whole run manifest

The Symbol Game therefore requires two gates:

```text
Local Gate:
  Is this step valid under the local symbolic rule?

Global Gate:
  Does this step preserve the declared problem packet, protected boundary, terminal target, and evidence ceiling?
```

A run may proceed only when both gates pass.

\[
\boxed{
\text{LocalGreen} \wedge \text{GlobalGreen}
\Rightarrow
\text{AdmissibleStep}
}
\]

\[
\boxed{
\text{LocalGreen} \wedge \neg\text{GlobalGreen}
\Rightarrow
\text{BoundaryViolation}
}
\]

### Token-Space Constraint

The Symbol Game constrains token space so the model has fewer ways to hide boundary violations in prose. Instead of:

```text
This suggests the solution is probably optimal...
```

it must emit something like:

```text
use<2*ub1+ub2>
derive<3x+2y<=10>
hit<10>
qed<try=opt>
```

Now the parser can ask:

```text
Does every symbol resolve?
Does every reference point to a declared packet field?
Does every local move preserve the global boundary?
Does the terminal claim follow?
```

> **Constrained symbols reduce expressive escape; local/global validation prevents fluent cheating.**

## Runtime Shape

```text
src/bin/
  run_proof_pipeline.rs     Mode 2 end-to-end proof pipeline
  run_operator_tower.rs     Mode 5 operator discovery
  run_genesis.rs            Mode 3 genesis/Nemotron workflow
  symproof.rs               interactive proof session

src/proof/
  proof_pipeline.rs         one-based Stage 1..8 orchestrator
  pipeline_run.rs           run manifest and stage records
  sn_encoder.rs             S(n) prompt context encoder

src/adapters/
  prompt_builder.rs         controller/template assembly
  prompt_router.rs          stage dependency routing
  parse_response.rs         stage response parsing/report handoff

src/generators/
  http_backend.rs           OpenAI-compatible HTTP backend
  file_backend.rs           canned stage_1.yaml..stage_8.yaml backend
  claude_backend.rs         file-exchange backend

src/evaluators, src/solvers, src/validators
  mechanical checks, scoring, schema validation, and authority gates
```

## YAML Contract Shape

Every active mode directory has the same stage inventory:

```text
controller.yaml
stage_1_compression_gate.yaml
stage_2_ideation.yaml
stage_3_audit.yaml
stage_4_l2_extraction.yaml
stage_5_mss_mu_evaluator.yaml
stage_6_adversarial.yaml
stage_7_countermodel.yaml
stage_8_evidence_plan.yaml
```

Mode-specific support files that are not stage templates live under `yaml/support/`.

## Stage Boundary Rule

The public stage ID, YAML filename, run artifact filename, CLI argument, manifest `stage_index`, and documentation name must agree. Zero-based public stage labels and split-stage aliases are not part of the live convention.

## S(n) Mechanics

`S(n)` is the symbolic context level tracked by the Symbol Game. It is separate from pipeline stage numbering.

> **Boundary rule:** `S(n)` is symbolic context level, not proof status, not evidence level, and not pipeline stage number. A pipeline may complete Stage 1 through Stage 8 without changing `S(n)`.

### Meaning

An `S(n)` state records:

* `level`: current symbolic level
* `generators`: declared symbols available at this level
* `terms`: constructed terms
* `obstructions`: unresolved failures or open classes
* `witnesses`: context witnesses that justify a lift

The pipeline may move through Stage 1 through Stage 8 without changing `S(n)`. A lift changes `S(n)` only when a validator or evaluator identifies missing structure that must be added.

### Encoding Modes

| Mode | Use |
| --- | --- |
| `full` | include the full S(n) state and prior outputs |
| `compressed` | include compact state counts and recent context |
| `adversarial` | encode the problem as an obstruction packet |

### Authority

S(n) encoding is a steering and provenance mechanism. It does not prove claims. The authority chain remains:

1. YAML and parser shape
2. validators and mechanical evaluators
3. external proof or empirical oracles

Stage 8 may propose what oracle is needed, but it cannot grant the oracle result itself.

## Symbol Game Modes

Modes change the domain interpretation of terms and contexts. They do not change the public stage convention.

### Active Modes

| Mode | Directory | Primary binary | Authority ceiling |
| --- | --- | --- | --- |
| Mode 1: Candidate Ideas | `yaml/mode_1_candidate_ideas_proposer` | `symsys-pipeline` | proposal and diagnostic only |
| Mode 2: Proofer | `yaml/mode_2_proofer` | `run_proof_pipeline`, `symproof` | theorem status only through external proof oracle |
| Mode 3: Nemotron/Genesis | `yaml/mode_3_nemotron` | `run_genesis` | empirical result only through benchmark/test harness |
| Mode 4: Writer/Poet/Author | pending | pending | editorial quality only through rubric |
| Mode 5: Operator Tower | `yaml/mode_5_operator` | `run_operator_tower` | admitted operator only through contract validation, mechanical checks, and operator-lattice validation |

## Operator Tower Boundary

Mode 5 may discover, test, and admit candidate operators, but the architecture document does not prove the operator-growth law.

The S(n) Generator Growth Law, minimal obstruction-separated operator tower, and operator compression theorem belong in the consolidated dependent spine:

```text
../math_spines/symbol_game_math_spine.md Part II
```

This architecture file only records where Mode 5 runs and what authority ceiling it has.

### Domain-wide Stage Table

| Stage | Template | Purpose |
| --- | --- | --- |
| 1 | `stage_1_compression_gate.yaml` | decide whether the seed can enter a finite grammar |
| 2 | `stage_2_ideation.yaml` | generate candidates within that grammar |
| 3 | `stage_3_audit.yaml` | audit candidates for drift, smuggling, and imported assumptions |
| 4 | `stage_4_l2_extraction.yaml` | convert prose candidates into typed finite structures |
| 5 | `stage_5_mss_mu_evaluator.yaml` | run or specify the mechanical MSS-mu classification contract |
| 6 | `stage_6_adversarial.yaml` | search for countermodels and separating contexts |
| 7 | `stage_7_countermodel.yaml` | refine or deepen countermodel findings |
| 8 | `stage_8_evidence_plan.yaml` | produce evaluator routing, oracle targets, and final ranking |

### Backend Matrix

| Backend | Configuration | Use |
| --- | --- | --- |
| `http` | `SYMGAME_LLM_ENDPOINT`, `SYMGAME_LLM_MODEL`, `SYMGAME_LLM_KEY` | local or cloud OpenAI-compatible APIs |
| `file` | `--responses-dir` with `stage_1.yaml` through `stage_8.yaml` | deterministic tests and replay |
| `claude` | `--exchange-dir` | file-exchange workflow |

### Evidence Levels

| Level | Meaning |
| --- | --- |
| F0 | conjecture or unsupported candidate |
| F1 | LLM-attested candidate after audit |
| F2 | mechanically checked result |
| F3 | formally proved by an external proof oracle |

No LLM stage can promote itself. Evidence upgrades are owned by validators, evaluators, or external oracles.

### AuthorityCeiling Reconciliation

Three definitions of `AuthorityCeiling` exist across the codebase. The canonical definition is from PO-CEIL-001 in `proof_obligations.md`:

| Canonical (PO-CEIL-001) | Runtime Architecture | Rust source (mode.rs) |
| :------------------------ | :--------------------- | :--------------------- |
| ShapeOnly | ShapeOnly | Diagnostic |
| LocalReplay | LocalReplay | BenchmarkHarness |
| BoundaryChecked | BoundaryChecked | ContractValidator |
| ExternalOracleRequired | ExternalOracleRequired | ProofAssistant |
| EmpiricalOracleRequired | EmpiricalOracleRequired | EditorialRubric |

The `mode.rs` enum conflates authority ceiling with operational mode. The canonical enum is the 5-level chain from PO-CEIL-001. Implementations must use this chain for ceiling comparisons and monotonicity checks. The `mode.rs` enum should be refactored to separate mode from ceiling in a future implementation sprint.

## Symbol Game Workflow

All current Symbol Game modes use the same public Stage 1 through Stage 8 convention.

| Stage | Key | Executor | Output |
| --- | --- | --- | --- |
| 1 | `compression_gate` | LLM | finite grammar, admission, or refusal |
| 2 | `ideation` | LLM | candidate derivations |
| 3 | `audit` | LLM | KEEP/MAYBE/KILL-style audit and provenance checks |
| 4 | `l2_extraction` | LLM | typed finite/L2 candidate files |
| 5 | `mss_mu_evaluator` | mechanical | Exact/Survivor/Open classification and witnesses |
| 6 | `adversarial` | LLM plus checks | attempted countermodels and drift findings |
| 7 | `countermodel_refinement` | LLM plus checks | refined countermodel search results |
| 8 | `evidence_plan` | LLM | evaluator/oracle plan and final ranking |

### Execution Path

1. A binary such as `run_proof_pipeline` receives a seed and selected backend.
2. The pipeline loads the selected mode directory from `yaml/`.
3. `controller.yaml` is prepended to the stage template.
4. Prior stage outputs are injected through canonical placeholders such as `{{STAGE_4_OUTPUT}}`.
5. The generator backend returns YAML, or the file backend reads `stage_N.yaml`.
6. Parsers and validators gate the output before the next stage.
7. `PipelineRun` records one-based `stage_index` values and `runs/{run_id}/stage_N.yaml` paths.

### Main Commands

```bash
cargo run -j 1 --bin run_proof_pipeline -- \
  --seed "Prove LP duality for bounded polyhedra" \
  --backend file \
  --responses-dir runs/test_fixtures
```

```bash
cargo run -j 1 --bin run_operator_tower -- \
  --domain "linear_algebra" \
  --gap "projection operator" \
  --max-iterations 3
```

```bash
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline -- \
  generate-prompt --stage 4 \
  --input stage_3_response.yaml \
  --stage3-output stage_3_response.yaml \
  --yaml-dir yaml/mode_2_proofer
```

### Resuming

`run_proof_pipeline --resume-from N` uses the public one-based stage number. Use `--resume-from 1` to start from the beginning.

## Packet Lifecycle

Every interaction follows this lifecycle:

```text
Seed → Parse → Local Validate → Global Boundary Check → Fidelity Check → Terminalize → [Operator Extract]
```

### 1. Seed Intake

A seed is a typed request: a natural-language prompt compiled into a finite typed schema with family, instance, carrier, constraints, protected boundary, terminal target, evidence ceiling, oracle policy, and allowed transforms.

### 2. Realization (Parse)

The realization functor `η_SG#` maps raw LLM output to `TypedCorePacket + F` (success or typed refusal). This is total-or-refusing, grammar-preserving, ceiling-preserving, and cannot create authority. See `../math_spines/symbol_game_math_spine.md` Part III "Realization Functor Boundary".

### 3. Local Validation

The local replay checker `L_Γ(x,P)` verifies every step uses an admitted local rule and every transition is replayable. Failure produces `LocalInvalid`.

### 4. Global Boundary Check

The global boundary verifier `V_Γ(x,P)` checks that the packet preserves the declared problem, protected skeleton, terminal target, evidence ceiling, and family invariants. A packet that is locally valid but globally invalid is a `BoundaryViolation`.

### 5. Fidelity Check

The fidelity predicate `F(s,P)` verifies task identity, constraint, protected boundary, terminal target, evidence ceiling, oracle policy, and allowed transform preservation between the seed and the packet. See `../math_spines/symbol_game_math_spine.md` Part III §1.4.

### 6. Terminalization

The terminalizer `τ_Γ` maps the combined validator reports to exactly one terminal status:

| Terminal | Meaning |
| :--------- | :-------- |
| Certificate | All checks passed within declared scope |
| Refusal | Grammar, type, law, budget, or boundary violation |
| Repair | Close enough for deterministic repair |
| OracleNeeded | Requires external prover/solver/oracle |

The concrete terminalizer policy table (first-match, 8 rows) is proved consistent in `../math_spines/symbol_game_math_spine.md` Part III §3.3.

### 7. Operator Extraction (Mode 5)

When a pipeline run resolves an obstruction, the resolution is classified into one of five operator classes (E/I/C/R/M) by the priority classifier. Admitted operators are stored in the operator registry for reuse.

## Operator Algebra

The Symbol Game produces a conditionally composable and compressible fixed-layer operator algebra. Full theory and proofs are in `../math_spines/symbol_game_math_spine.md` Part II §§3--11 and Part III §§5--6. Full inter-layer compression remains open.

### Five Classes

| Class | Action | Phi Effect | Role |
| :------ | :------- | :----------- | :----- |
| E (Exact Repair) | `x → x + d₀α` | Preserved | Gauge freedom |
| I (Quotient Isometry) | Permutes Q¹ | Preserved | Symmetry |
| C (Context Embedding) | `x → ρ(c)(x)` | May change | Diagnostic |
| R (Residual Projection) | `x → x - d₀α*` | Computes | Localization |
| M (Mutation) | Undeclared damage | Damaged | Refused |

### Composition and Compression

Admissible operators compose without producing mutations. Under declared rewrite table and deterministic TieR, any word in {E,I,C,R} compresses to canonical form `E? ∘ I? ∘ C? ∘ R?` of length ≤ 4. Key rules: E∘E=E, R∘R=R, R∘E=R, I∘E=E'∘I (with transport witness).

### Lift Boundary

A lift is forced when a context embedding produces a witness that no existing E or I can resolve. The five-class structure is invariant across lifts; only the carrier and operator instances change.

## Integration Surface

The Symbol Game integrates with `sentinel_ai` as an invisible validation pipeline. Full integration architecture is in `07_sentinel_ai_integration.md`.

### Data Flow

```text
User Prompt → [Intake] → [Packet Compiler] → [LLM Generator] → [Validator Pipeline]
                                                                     ↓
              User Response ← [Response Decoder] ← [Terminal Status] ← [Repair Loop?]
```

### Key Integration Points

| Component | Location | Role |
| :---------- | :--------- | :----- |
| Packet Compiler | symbol_game::adapters | Compiles prompts into constrained packets |
| Validator Pipeline | symbol_game::evaluators | Runs 8-stage validation |
| Operator Memory | symbol_game::lifts + ::policies | Stores/retrieves admitted operators |
| Immune System | symbol_game::health | Suppresses known-bad patterns |
| Response Decoder | sentinel_ai::decoders | Maps terminals to confidence labels |
| Ranking Graph | sentinel_ai::ranking | Routes by historical performance |

### Confidence Labels

The user sees confidence labels derived from terminal status and authority ceiling:

| Terminal + Ceiling | User Label |
| :------------------- | :----------- |
| Certificate + BoundaryChecked | Verified |
| Certificate + ShapeOnly | HighConfidence |
| Repair succeeded | BestEffort |
| OracleNeeded | CannotVerify |
| Refusal | Refused |

## Evidence Level Flow

Packets progress through evidence levels as they pass validation stages:

```text
F0 (conjecture) → F1 (LLM-attested, post-audit) → F2 (mechanically checked) → F3 (externally proved)
```

No pipeline stage can self-promote. Evidence upgrades require:

* F0→F1: Stage 3 audit pass
* F1→F2: Stage 5 MSS-mu mechanical check pass
* F2→F3: External proof oracle acceptance

The evidence ceiling declared by the seed caps the maximum achievable level.

<!-- source: v2_modern_packet_iteration/how_to_play.md -->

# How to Play the Symbol Game (v2 — Modern Packet Iteration, 2026-09)

**AuthorityEffect:** None  
**Policy:** SPK-002 (`symbol_packet_iteration.v0.2`)  
**Audience:** a human (or model) who will emit YAML packets into a host loop  
**Machine contracts:** `2_how_to_play/how_to_play_yaml/` (not this file)  
**Theory pointer:** Paper 043 — *The Symbol Game: Finite Packetization, LGGR, and the Authority Firewall*  
**Live crate:** `core_symbol_game`

This is a player guide. It is not a proof, not a certificate, and not Core authority. A finished run is staged YAML plus host terminals. Treat a completed run as a proof and you have already lost the game.

YAML stays YAML. Do not paste the stage templates into a chat and call that the contract. Play *over* the hashed files under `how_to_play_yaml/`.

---

## 0. What this version is

The modern public game is **Symbol Packet Iteration** under policy **SPK-002**.

You do not type a free-form essay and hope. You do not type an `lp<…>` trace and call it the whole game (that family still exists on the crate; it is not the public loop). You emit **one YAML artifact per stage**. The host parses it, checks the schema, checks local/global boundary fields, and either injects it into the next stage or stops with a typed refusal.

The loop is recursive on purpose. Stage 5 must synthesize a `next_prompt`. The public engine is built to produce the *next packet*, not a final answer you can frame on a wall.

**Authority warning.** A model may propose. It may emit certificate-shaped YAML. It is not the certifier. Evidence upgrades and terminal statuses are owned by the host (parser, evaluators, oracles). `AuthorityEffect` on this guide, on the SPK-002 controller, and on the dest crate bins is **None**.

---

## 1. Three disagreements with v1 (required)

v1 (historical LP-forcing, May 2026) and this file must not be paraphrases of each other. They disagree on the load-bearing knobs:

| Knob | v1 (historical) | v2 (this file) |
| --- | --- | --- |
| Public stage count | Eight public stages: Compression Gate through Evidence Plan | **Five** public stages under SPK-002: Seed Packet → Symbol Expansion → Descent Audit → Adversarial Rounds → Terminal Prompt Synthesis. Eight stages remain **internal** for Mode 2 (proofer) and Mode 5 (operator) |
| Theory-spine pointer | `symbol_game_math_spine.md` is canonical; the proof ledger is archival | **Paper 043** is the theory pointer (finite packetization, LGGR, authority firewall). math_spine is *not* canon for this version. dest papers/032 (PO-032) is a different dest monograph and is not this pointer |
| Live crate / CLI | `cd engine/products/symbol_game` then `run_proof_pipeline` / `run_operator_tower` / `symsys-pipeline` | Dest crate **`core_symbol_game`** (`code/rust/`). Current bins: `run_sg`, `core_symbol_admit`. The v1 cargo paths are not this crate's current bins |

If a document still says the public convention is Stage 1 Compression Gate through Stage 8 Evidence Plan, it is describing the **internal** 8-stage YAML (or the v1 architecture banner). It is not describing SPK-002 public play.

The historical 8-stage binaries (`run_proof_pipeline`, `run_operator_tower`, `symsys-pipeline`) and the path `engine/products/symbol_game` are the v1 architecture story. Do not treat them as live commands in this recovery tree.

---

## 2. Roles (who may do what)

| Role | May | May not |
| --- | --- | --- |
| You / the model | Propose YAML matching the stage schema; name ambiguities, attacks, next tests | Upgrade `evidence_level`; mint `Certificate`; edit templates after the seed is frozen; wrap YAML in markdown fences |
| Host (`core_symbol_game`) | Parse, refuse, replay, inject Stage N into Stage N+1, emit terminals | Treat producer `verified: true` as a certificate |
| YAML contracts | Define schemas, enums, stop conditions, preamble | Change mid-run (SGI-001: hash mismatch is `PROCESS_OBSTRUCTION`) |
| Paper 043 | State the finite-packet / LGGR / firewall claims this loop is playing under | Be replaced by a math_spine banner or by dest PO-032 inside a player guide |

Division of labor from the 2026-09 host contract (`symgam_new_intructions.md`, status **DRAFT DESIGN NOTE**, not doctrine):

- Outside parties may supply a challenge, adversarial attacks, and (if the host contract is complete) an outside bet.
- The run must not silently import an outside vocabulary, carrier, or calculus.
- Producer prose is testimony. A positive terminal is licensed only by host-side validation and replay.

Useful design rule, quoted as a play constraint not as metaphysics:

> An unpriced rewrite is a smuggled axiom.

---

## 3. The public board: five stages (SPK-002)

**Mode id:** `symbol_packet_iteration`  
**Controller:** `how_to_play_yaml/mode_1_symbol_packet_iteration/controller.yaml`  
**Config:** `how_to_play_yaml/symsys_config.yaml` (`mode: symbol_packet_iteration`, `max_round_count: 5`)  
**Backend runtime (from the controller):** `rust_crate: core_symbol_game`, `public_stage_count: 5`, `internal_stage_count: 8`

Every public artifact must carry:

- `derived_under_policy: SPK-002`
- `schema_version: symbol_packet_iteration.v0.2`
- YAML only — **markdown code blocks forbidden**
- a `boundary_check` with `local_valid`, `global_valid`, `boundary_violation`, and a `preserved` list
- iteration metadata (`run_id`, packet ids, `depth`, `max_depth: 5`)

Hard laws (controller; these are play rules, not slogans):

1. Packet shape forgets semantic truth. Packetization preserves declared fidelity and emits no authority.
2. Local green does not imply global green.
3. The model may propose but never certifies.
4. No stage self-promotes evidence.
5. Depth does not raise the expressive ceiling. Five recursive rounds are still the same grammar.

Stop conditions: `malformed_yaml`, `missing_required_field`, `forbidden_language_unscoped`, `terminal_prompt_missing`, `no_adversarial_rounds`.

Quality gates: schema valid; adversarial rounds complete; `next_prompt` present; forbidden language scoped. Failures are typed refusal or repair-required, not a prose apology.

`S(n)` is **symbolic context level**, not a pipeline stage number, not an evidence level, and not a proof status. Completing stages 1–5 does not lift `S(n)`.

The 38-token wire that the controller preamble still recites (a–z, 0–9, `<`, `>`, `<>`) is a **prompt-contract clause**. It is not live MSS-0 law. Alphabet-count minimality was withdrawn. Winning is not “I used 38 symbols.”

### Stage 1 — Seed Packet

**Files:** `stage_1_seed_packet.yaml`  
**Input:** raw user seed  
**Output:** `seed_packet`  
**Absorbs (internal names):** compression_gate  
**Families:** prompt_obstruction, claim_decomposition, json_schema

Your job: strip filler, name the question, type every seed claim with an evidence label, map vocabulary onto the allowed layers, and run a local/global boundary check *without mutating* the seed question or the policy boundary.

Allowed layers: `root_occurrence`, `representability`, `authority`, `repeatable_engagement`, `representation_layer`, `derived_structure`, `unknown`.

Seed evidence labels (stage schema): `F0`, `F1`, `DESIGN`, `CONJECTURE`, `OPEN`, `INTERPRETIVE`, `PROVEN_UNDER_ASSUMPTIONS`. Labeling a claim `PROVEN_UNDER_ASSUMPTIONS` does not make it proved. It records a claim type. The host still owns promotion.

Forbidden unscoped words include: supports, enforces, mathematically verifies, structurally, true intelligence, impossible, domain-wide, exact, perfectly, explicitly, by direct inspection, simply, merely, adversarial.

Packet id shape: `SPK-SEED-…`. Parent is null. Next is `SPK-EXP-…`. Depth 1 / 5.

If the seed is poetry with no mechanical equality test, you are not in public Mode 1 anymore — that refusal lives on the **internal** compression gate (Mode 2/5 Stage 1: `WORD_PROBLEM_UNDECIDABLE`). Public Stage 1 still discards narrative filler and must not smuggle a solved word-problem.

### Stage 2 — Symbol Expansion

**Files:** `stage_2_symbol_expansion.yaml`  
**Input:** seed packet  
**Output:** `symbol_expansion_packet`  
**Absorbs:** ideation, L2_extraction  
**Families:** typed_ast, operator_classification, cochain_obstruction, json_schema

Expand the seed into candidate **models** and **primitives**. Name hidden assumptions (target/source, codomain, observer, equality). Score `model_bias_risk`. List `missing_models`. Do not praise models. Do not claim completeness.

Each model carries feasibility (`High|Medium|Low`), an unresolved assumption, a hygiene audit, declared primitives, and hidden assumptions.

Depth 2 / 5. Next packet `SPK-AUD-…`.

### Stage 3 — Descent Audit

**Files:** `stage_3_descent_audit.yaml`  
**Input:** expansion packet  
**Output:** `descent_audit_packet`  
**Absorbs:** audit, MSS_mu_evaluator  
**Families:** evidence_routing, response_obstruction, cochain_obstruction

Audit against the three-layer ontology in the controller preamble:

- Layer 1: root occurrence (the obstruction itself, if admitted)
- Layer 2: representability (carrier, support, addressability)
- Layer 3: authority (witnessability, repeatability, terminals, preservation laws)

Do **not** use binary true/false as primitive status. Use exactly one of: `derived`, `presupposed_by_current_formalism`, `candidate_primitive`, `co_arising`, `representation_layer_only`, `authority_layer_condition`, `repeatable_engagement_condition`, `unknown`.

Emit `narrowest_defensible_thesis`, `evidence_scope.supports` / `does_not_support`, per-primitive descent paths, and a confidence block (`low|medium|high` plus reason and failure_mode). Confidence is not evidence.

Depth 3 / 5. Next packet `SPK-ADV-…`.

### Stage 4 — Adversarial Rounds

**Files:** `stage_4_adversarial_rounds.yaml`  
**Input:** descent audit  
**Output:** `adversarial_rounds_packet`  
**Absorbs:** adversarial, countermodel_refinement  
**Families:** claim_decomposition, response_obstruction, response_repair

Six **mandatory** rounds. Missing Round F is a host refusal (`symbol_packet_iteration_e2e` names `round_f_depth_expressivity`).

| Round | Attack |
| --- | --- |
| A Formalism | Smuggled carrier, type, witness, codomain, equality, observer |
| B Authority | Terminal/proved talk without a descent path |
| C Prompt-bias | Framing, over-description, emotional tilt |
| D Product | Does this help someone write Lean or Rust? |
| E Next-prompt | Strategic pivot; required next test |
| F Depth/expressivity | New structure, or more wrapping at the same `S(n)`? What lift, if any, is *required* (not licensed)? |

Every round: `attack`, `severity` (`P0|P1|P2|P3`), `survives_attack` (`true|false|partial`), plus the round's extra fields (obligations, unverified claims, biases, user_value, required_next_test, required_lift).

A required lift in Round F is a **trigger**, not a license. Writing `S(n)→S(n+1)` in YAML does not lift anything.

Depth 4 / 5.

### Stage 5 — Terminal Prompt Synthesis

**Files:** `stage_5_terminal_prompt_synthesis.yaml`  
**Input:** seed + audit + adversarial packets  
**Output:** `terminal_symbol_packet`  
**Absorbs:** evidence_plan  
**Families:** prompt_rewrite, evidence_routing, json_schema

Assemble one machine-consumable packet. Keep rounds A–F nested (do not flatten). Carry `self_critique` (strongest objection, strongest repair, remaining open problem, false-authority risks). Emit `next_prompt` and `next_tests`.

Stage-5 schema ceilings the **model** may fill:

- `evidence_level: F0|F1` only
- `authority_ceiling: ShapeOnly|LocalReplay|BoundaryChecked` only
- `terminal_status` from the *synthesis* enum: `continue`, `refined`, `blocked`, `refused`, `no_rule`, `budget_unknown`, `ready_for_mechanization`, `ready_for_paper_patch`

The dest e2e runner **refuses**:

- `derived_under_policy: SPK-001` (must be SPK-002)
- missing Round F
- `evidence_level: F2` (self-promotion)
- `authority_ceiling: EmpiricalOracleRequired` (self-promotion)

So: F2 and F3 exist on the public ladder as *host* grades. You do not type them in Stage 5. `EmpiricalOracleRequired` exists on the controller ceiling list as a *named later need*. You do not assign it to yourself. If you need an external checker, the honest packet move is a host `OracleNeeded` / synthesis `ready_for_mechanization`, not a self-written empirical ceiling.

Depth 5 / 5. `next_prompt` is the next seed if the host continues (`max_round_count: 5`).

---

## 4. How to play one public round

1. **Freeze.** Hash the seed and every template you will use (`controller.yaml`, five stage files, `symsys_config.yaml`, integrity contract). After this point, editing a template is `PROCESS_OBSTRUCTION` (SGI-001). Humans do not inject candidates after the seed.
2. **Pick the public mode.** `symbol_packet_iteration` / SPK-002. Do not start in `mode_1_candidate_ideas_proposer` and call it v2 Mode 1 — that directory is **SPK-001** eight-stage.
3. **Host prepends** `controller.yaml` to Stage 1.
4. **You emit YAML only** matching `response_schema`. No markdown fences. No second YAML document. No unknown fields (`symsys_config.yaml` validation flags).
5. **Host validates** before Stage 2. Malformed output stops the run (`CODE_OR_SCHEMA_FAILURE` if the parser itself breaks; realization refusal if policy/schema fails).
6. Repeat through Stage 5. Stage N+1 input = Stage N output + frozen templates + frozen controller. Nothing else.
7. Read `next_prompt`. Either halt on a host terminal or feed it back as the next seed, incrementing depth, until `max_depth` / `max_round_count`.
8. **Do not** upgrade evidence in prose, by multi-model agreement, or by “the five stages completed.”

Replay rule: Stage transitions must be reproducible from the frozen inputs. Side-channel paste from a chat window is contamination.

---

## 5. Evidence levels (public F0–F3)

Public SPK-002 controller lists `F0`–`F3`. Internal 8-stage controllers also mention `F4` (independently reproduced). F4 is an **evaluator-scope cap** on the internal evidence planner, not a public SPK-002 self-grade.

| Level | Meaning (8-stage controller wording) | Who may assign it |
| --- | --- | --- |
| F0 | Unverified idea | Default on ideation / seed |
| F1 | Internally consistent | Audit-shaped host acceptance of packet consistency; Stage 5 may *claim* F0 or F1 only |
| F2 | Structurally validated | Mechanical evaluator / host — **not** Stage 5 YAML |
| F3 | Mechanically verified within verification scope | Formal/runtime oracle named by an evidence plan — **not** the LLM |
| F4 (internal only) | Independently reproduced | Independent reproduction oracle (O5). Not a public SPK-002 field |

Evaluator scope (internal controllers; still the right play discipline):

- `cargo test` promotes implementation behavior, not mathematical truth.
- A computer-algebra check promotes symbolic computation, not empirical reality.
- Lean/Coq/Isabelle promote theorem validity relative to stated axioms.
- Reference checks support provenance, not proof.
- Confidence scores are not evidence.

Internal Stage 8 evaluator kinds and caps:

| Kind | Role | Cap |
| --- | --- | --- |
| O0 | No evaluator | F0 only |
| O1 | Reference / provenance | at most F1 |
| O2 | Runtime implementation test | implementation evidence only |
| O3 | Symbolic computation | symbolic-computation evidence only |
| O4 | Formal proof | formal-theorem evidence relative to stated axioms |
| O5 | Independent reproduction | reproduction evidence (the F4 slot on the internal ladder) |

An evidence plan **names** an evaluator. It does not run the oracle and it does not license a lift.

Authority ceilings (controller enum): `ShapeOnly`, `LocalReplay`, `BoundaryChecked`, `ExternalOracleRequired`, `EmpiricalOracleRequired`.

`core_symbol_admit` admits only `cochain_obstruction` and `code_rewrite` onto a **ShapeOnly** receipt with `authority_effect: None`, and refuses trailing prose / self-certification. That bin is not the five-stage loop; it is a ShapeOnly admission gate.

---

## 6. Terminals (do not mix the enums)

There are several terminal vocabularies. Mixing them is how players launder a Continue into a Certificate.

### 6.1 Host packet terminals (SPK-002 controller)

These are the public play terminals this guide must teach:

| Terminal | Meaning |
| --- | --- |
| **Certificate** | Host checks passed **within declared scope**. Not Core authority. Not a theorem of Paper 043 merely because the YAML parsed |
| **Refusal** | Grammar, type, law, budget, or boundary violation |
| **Repair** | Close enough for a deterministic repair; not a silent success |
| **OracleNeeded** | An external prover/solver/oracle is required; the model does not become that oracle |
| **Continue** | Loop: consume `next_prompt`; depth remaining |
| BudgetUnknown | Finite search ended before exhaustion |
| NoRule | No admitted rule covers the move |

`core_symbol_admit` requested-terminal subset is Certificate / Refusal / Repair / OracleNeeded (no Continue). Continue belongs to the SPK-002 iteration loop.

### 6.2 Stage-5 synthesis field

The YAML key `terminal_status` in Stage 5 is a **synthesis label** (`continue|refined|blocked|refused|…`). Filling `ready_for_paper_patch` does not patch the paper. Filling `continue` does not force the host to Continue.

### 6.3 Process-integrity terminals (SGI-001)

`symbol_game_integrity_contract.yaml` (`contract_id: SGI-001`) is about whether the *run* is evidence at all:

- `CANDIDATES_GENERATED` — F0 candidates for downstream audit
- `THEORY_STRAIN_DETECTED` — tension, not refutation
- `THEORY_REFUTATION_CANDIDATE` — a specific testable “the theory is wrong” claim (the schema must allow this; suppressing it is itself obstruction)
- `PROCESS_OBSTRUCTION` — mid-run patch, human candidate injection, prompt/schema bias; **debugging artifact only**
- `CODE_OR_SCHEMA_FAILURE` — CLI/parser/template failure
- `LIFT_REQUIRED` — missing certified structure; specifies what is missing
- `BUDGET_UNKNOWN` / `REFUSED` — valid process outputs with reasons

SGI-001 valid clean outcomes are only: (1) theory strain or refutation candidate, (2) candidate idea with required tests (F0, named evaluator, named falsifier), (3) typed process/code/schema failure. Anything else is noise. Discard it.

Anti-rabbit rule: no physics-group / cosmology / consciousness / speculative-bridge realization targets in the core spec. Those belong in a separate realization ledger, not in a winning packet.

### 6.4 Host-enforced FW-* (2026-09 overlay)

From `symgam_new_intructions.md` (draft; host must actually parse and replay or this is theatre):

| Code | Meaning |
| --- | --- |
| FW-MOVE | Unlisted rewrite, missing soundness basis, or out-of-scope application |
| FW-CARRIER | Undeclared member, codepoint mismatch, digest mismatch |
| FW-OP | Undeclared operation verb |
| FW-REPLAY | Positive terminal depends on a row the host did not re-derive |
| FW-SCOPE | Bounded result promoted beyond declared carrier or bound |
| FW-LEAD | Pre-registration leaks the expected result into the run |
| FW-CHAIN | A prior receipt treated as stronger than its own scope |

A producer-authored `verified: true` is not a certificate. Receipts are dual-column: `producer_claimed_valid` versus `host_rederived`.

Closed op set in that draft glyph calculus: `PROVE`, `SHOW`, `DECIDE`, `EXHAUST`, `REDUCE`, `LAND`, `PIN`, `REFUSE`, `OPEN`. Every ledger row begins with exactly one declared op. A declared instance does not license a general rewrite theorem.

Required prompt surfaces in that draft (textual compliance is not enforcement): `[SYSTEM]`, `[K: CARRIER]`, `[VOCABULARY]`, `[GLYPH CALCULUS]`, `[LAWS / AXIOMS]`, `[REFUSALS]`, `[D: ACTIVE DEMAND]`, `[TAU]`.

This overlay does **not** make a language model deterministic, alter attention, or turn tokens into a physical object. If a packet claims that, refuse it.

---

## 7. Packet families (public registry)

`packet_family_registry.yaml` (sources tagged 040c; terminals Certificate / Refusal / Repair / OracleNeeded, json_schema Certificate / Refusal):

| Family | Stages |
| --- | --- |
| prompt_obstruction | 1, 4 |
| claim_decomposition | 1, 3, 4 |
| evidence_routing | 3, 5 |
| prompt_rewrite | 5 |
| response_obstruction | 3, 4 |
| json_schema | 1–5 |

A family name in the registry does not make a future family sound. Finite grammar is not automatic soundness.

The dest crate still knows an `lp<…>` grammar (`run_sg parse` / `run_sg solve`) and a code-rewrite family. Those are **family drivers**, not the public five-stage SPK-002 board. v1 taught LP-forcing as the core idea. v2 does not.

---

## 8. Internal eight-stage modes (not public SPK-002)

`internal_stage_count: 8` on the SPK-002 controller is real. It is **not** the public numbering.

Live dest YAML:

| Mode | Directory | Public? | What you are doing |
| --- | --- | --- | --- |
| Symbol packet iteration | `how_to_play_yaml/mode_1_symbol_packet_iteration/` | **Yes — 5 stages, SPK-002** | Recursive YAML packet loop |
| Proofer | `how_to_play_yaml/mode_2_proofer/` | No — internal 8 | Finite-grammar theorem *attempts*; external proof oracle owns theorem status |
| Operator | `how_to_play_yaml/mode_5_operator/` | No — internal 8 | Fill an operator lattice; admission only after contract + mechanical checks |
| Candidate-ideas proposer | `2_how_to_play/mode_1_candidate_ideas_proposer/` | No — **SPK-001** 8-stage leftover | Do not call this v2 Mode 1 |
| Nemotron/genesis | `symsys_config.yaml` lists `nemotron_templates` | Dest tree has **support/** overlays only, no `mode_3_nemotron/` stage YAML | Not a playable public mode in this dest |

Controller preambles are prepended to every internal stage. Mode 2 includes OP-semantics and MSS-μ kernel text. Mode 5's main controller is shorter; the MSS-μ kernel also lives at `support/mode_5_operator/mss_mu_controller.yaml`.

OP is a Layer-1 **syntactic** binary operator. Mapping it to arithmetic, tensor, boundary, causality, optimization, or physics requires an explicit interpretation license. Unlicensed mapping is operator overloading — kill it at audit.

### Internal stages 1–8 (how to play them)

Think DAG, not chat. Packetization exists to force claims through finite grammar, typed extraction, witness-bearing trichotomy, and oracle-scoped promotion. LLMs propose. They do not green-light.

**Stage 1 — Compression gate.** No quotient until the word problem is finite and equality is mechanically testable. Poetic or unbounded input: `gate_status: REFUSED`, reason `WORD_PROBLEM_UNDECIDABLE`. Mode 2 frames this as axioms for a proof attempt. Mode 5 frames it as an operator-trait contract (hidden carrier growth, side effects → refuse).

**Stage 2 — Ideation.** Mode 2: 5–7 candidates, all F0, at least two surprising, at least two implementable without an LLM, at least one that weakens the seed. Mode 5: **exactly three** operator implementation candidates (`d_0` conservative baseline, then two more), aimed at deterministic trait impls — still F0.

**Stage 3 — Audit.** Route each candidate: `ESCALATE_TO_LEVEL2` / `HOLD_AS_IDEA` / `KILL`. Hunt imported priors, semantic drift, scalarization, OP overloading, cycle/face smuggling, numeric-label smuggling, evidence smuggling (agreement, elegance, compression, analogy, confidence). **Cannot raise evidence level.**

**Stage 4 — L2 extraction.** Prose → typed finite objects (`T`, `~`, `ρ`, `d0`, `d1`, licenses) or refuse. Extraction cannot produce F2/F3/F4 by itself. Classify imported assumptions (`DECLARED`, `REQUIRED_FOR_TEST`, `AMBIGUOUS`, `HALLUCINATED_PRIOR`, and the `*_PRIOR` tags in the YAML). Name the narrowest evaluator O0–O5.

**Stage 5 — MSS-μ evaluator.** Classify each class in `Q = T / ~`:

| Label | Meaning | Required witness |
| --- | --- | --- |
| Ex (exact) | `e_t` in im(d0) | C0 linear combination; `d1_image` empty |
| Surv (survivor) | closed and not exact | empty `d1_image`; not in im(d0) |
| Open | `d1(e_t) ≠ 0` | nonempty `d1_image` |

A context witness `w = (x, y, c)` with `x ~ y` but `ρ(c,x) ≁ ρ(c,y)` is a **lift trigger**, not a licensed lift. A survivor without that witness stays `StabilizedSurvivor`, not `LiftCandidate`.

Chain lock: if `d0` exists, `d1 ∘ d0 = 0` (F2 in the original kernel text; weighted forms appear in Mode 2 Stage 5). Failure: `RefusalCertificate` reason `CHAIN_FAIL`. Also `SEPARABILITY_FAIL`, `OBSERVER_FAIL` as written in the evaluator template.

Declare gauges `phi_value` (distance to repair) and `gamma_value` (closure mass). Declaring them is not computing them; the host must re-derive if a stronger terminal depends on them.

**Stage 6 — Adversarial / separating context.** Search for `w = (x,y,c)` against all declared `ρ`. Verdicts: `SURVIVES` / `DRIFT_DOWNGRADE` / `REPAIR_PROPOSED` / `KILLED`. A proposed repair edge is not authorized by being written down. Quotient-separability justification is required to *propose* it; licensing is still later.

**Stage 7 — Countermodel refinement.** Non-promotional. Preserve, downgrade, or kill. `NO_COUNTERMODEL_FOUND` is not evidence of truth. Do not invent a countermodel to look busy.

**Stage 8 — Evidence plan.** Name O0–O5 evaluators, rank by **implementation usefulness not truth**, emit `CANDIDATE_RANK_MATRIX`. A lift may be *proposed* here (`lift_contract` fields `w, E, m, F, U, iota, pi`). It is licensed only after evaluator/checker validation. Stage 8 does not license lifts alone.

Support files (`paper_refinement.yaml`, `poison_corpus.yaml`) are not extra public stages. Paper refinement is a compression/evidence-extraction overlay: do not upgrade status; do not treat compression as correctness.

Mode 3 templates in `symsys_config.yaml` point at `yaml/mode_3_nemotron/…`, which is **not** present as stage YAML in dest `how_to_play_yaml/` (only `support/mode_3_nemotron/`). Do not invent a playable Mode 3 from the config keys.

---

## 9. Local green is not global green

Every public stage carries:

```
boundary_check:
  local_valid: true|false
  global_valid: true|false
  boundary_violation: true|false
  preserved:
    - seed_question
    - policy_boundary
    - evidence_ceiling
    - terminal_target
    - allowed_transforms
```

Play meaning:

- Local: this step follows an admitted local rule.
- Global: the declared problem, protected skeleton, terminal target, evidence ceiling, and policy boundary did not mutate.

LocalGreen and not GlobalGreen is a **boundary violation**, not a Certificate with a footnote. Fluent YAML that changes the question is a fail, same as a pivot that walks off the feasible set in the old LP family.

Packetization is a partial map. Two worlds can share a packet shape and disagree on unencoded semantic truth. Do not decode “the YAML looks right” as “the claim is true.”

---

## 10. What you actually run in this dest tree

Live crate: `code/rust/` package **`core_symbol_game`**.

Current bins (read from dest sources; these replace v1's `cd engine/products/symbol_game` story):

**Parse / solve an LP or code-rewrite family (not the five-stage loop):**

```
cargo run -p core_symbol_game --bin run_sg -- parse
cargo run -p core_symbol_game --bin run_sg -- solve --fixture <path> --budget 2
```

`run_sg solve` is a budgeted propose/validate/repair loop over a declared `lp<…>` or code-rewrite seed. The host decides each candidate. Default repair budget 2. `--live` needs the crate `live` feature. Firewall: prints evidence and a typed terminal; mints no authority.

**ShapeOnly admission of one cochain_obstruction packet and one code_rewrite packet:**

```
cargo run -p core_symbol_game --bin core_symbol_admit -- --proposal PATH [--receipt PATH]
```

Refuses self-certification, trailing prose, and missing families. Receipt `authority_effect` is `None`. Ceiling is ShapeOnly.

**Public five-stage SPK-002 loop (what this guide is for):** dest tests pin `SymbolPacketIterationRunner` over inlined SPK-002 YAML:

```
cargo test -p core_symbol_game --test symbol_packet_iteration_e2e
```

That test is the dest proof that the public loop is five stages, that SPK-001 is refused, that Round F is required, and that F2 / EmpiricalOracleRequired self-promotion is refused. It is not a theorem of the seed you typed.

Do **not** run the v1 commands as if they were dest-current:

```
cd engine/products/symbol_game
cargo run -j 1 --bin run_proof_pipeline …
cargo run -j 1 --bin run_operator_tower …
cargo run -j 1 --bin symsys-pipeline --features legacy-pipeline …
```

Those lines are how v1 taught the eight-stage crate layout. This crate's `Cargo.toml` does not ship those bins. Internal 8-stage **YAML** is still dest-present for Mode 2/5; the historical orchestrator binaries are not what `core_symbol_game` currently exports.

`symsys_config.yaml` still names models and template paths. Treat it as the contract map (`templates` = five public stages; `proofer_templates` / `operator_templates` = internal eight). It does not authorize mid-run model shopping as evidence promotion (`forbid_status_upgrade_by_llm: true`).

---

## 11. Worked miniature (public Stage 1 skeleton)

This is a shape to play into, not a Certificate. Copy the real schema from `stage_1_seed_packet.yaml`. Values here are illustrative F0 testimony.

```
derived_under_policy: SPK-002
schema_version: symbol_packet_iteration.v0.2
stage_id: stage_1_seed_packet
packet_id: SPK-SEED-example
parent_packet_id: null
seed_question: Does local YAML validity preserve the declared seed question across one SPK-002 round?
policy_boundary: SPK-002
boundary_check:
  local_valid: true
  global_valid: true
  boundary_violation: false
  preserved:
    - seed_question
    - policy_boundary
    - evidence_ceiling
    - terminal_target
    - allowed_transforms
raw_input_summary: Player asked whether a locally valid packet can still violate the seed.
discarded_prose:
  - Please prove my engine is generally intelligent.
ambiguities:
  - globally valid is a host field; the model filling true does not make it true.
seed_claims:
  - claim: Packet shape does not preserve unencoded semantic truth.
    apparent_evidence_level: F0
vocabulary:
  - term: local_valid
    definition: Step follows an admitted local rule under the stage schema.
    level: representability
  - term: Certificate
    definition: Host terminal after replay; not model-authored success.
    level: authority
iteration:
  run_id: example
  parent_packet_id: null
  current_packet_id: SPK-SEED-example
  next_packet_id: SPK-EXP-example
  depth: 1
  max_depth: 5
```

A later Stage 5 that sets `evidence_level: F2` on this claim is an automatic loss: the dest runner treats that as self-promotion.

The 2026-09 draft also shows a *different* miniature: a five-element carrier cycle, `successor^17(alpha)`, host-rederived `17 mod 5 = 2`, land on `gamma`, terminal `evidence_only`. That is a glyph-calculus receipt example. It is not an SPK-002 five-stage artifact, and it does not speak to how the model represented the arithmetic internally.

---

## 12. How you lose (and how you do not win)

**Losses (host should stop you):**

- Markdown fences around the YAML
- `derived_under_policy` not `SPK-002`
- Missing required adversarial round, especially F
- Missing `next_prompt` at Stage 5
- Self-assigned F2/F3 or EmpiricalOracleRequired
- Mid-run template edit or human candidate injection (SGI-001)
- Treating `|Σ|=38` as a theorem or a Certificate reason
- Treating `NO_COUNTERMODEL_FOUND` or five completed stages as proof
- Treating Stage 8 `lift_contract.licensed: true` as a licensed lift
- Importing continuum physics / Lie / geometry without a mapping license from declared primitives (and SGI-001 still wants those realizations out of the core spec)
- Producer-only `verified: true`
- Calling the internal 8-stage DAG the public game
- Running v1 cargo paths and reporting dest-green

**Non-wins (the run may be clean and still not a proof):**

- `Certificate` inside declared scope (ShapeOnly / LocalReplay / BoundaryChecked)
- `Continue` with a tighter `next_prompt`
- `OracleNeeded` with a named O4/O5 evaluator
- `THEORY_REFUTATION_CANDIDATE` that is specific and testable
- `REFUSED` / `CHAIN_FAIL` with a witness — honest terminals are the point

Paper 043 (and the LGGR firewall it carries) is why a locally pretty packet still cannot hide a collapsed representation. This guide does not restate that monograph. It tells you not to play as if math_spine were still the canon pointer and not to play as if eight public YAML stages were the modern board. It does not point at dest Paper 032 / PO-032.

---

## 13. Pointers (read these; do not flatten them)

| Need | Where |
| --- | --- |
| Public 5-stage schemas | `2_how_to_play/how_to_play_yaml/mode_1_symbol_packet_iteration/` |
| Internal 8-stage proofer | `…/mode_2_proofer/` |
| Internal 8-stage operator | `…/mode_5_operator/` |
| Integrity / run manifest | `…/symbol_game_integrity_contract.yaml` |
| Template map / max rounds | `…/symsys_config.yaml` |
| Host overlay (draft) | dump `symgam_new_intructions.md`; dest synthesis in historical Doc 05 and brief 20 |
| Theory spine for v2 | Paper 043, not math_spine, not dest PO-032 |
| v1 player guide | `2_how_to_play/v1_historical_2026-05_lp_forcing/how_to_play.md` (separate version; do not merge) |

`AuthorityEffect: None.`

<!-- source: v2_modern_packet_iteration/packetization_9_stages_mss_mu.md -->

# Why packetization exists -- 9 stages (MSS-μ)

**AuthorityEffect:** None  

## Canon path

`engine/crates/symbol_game/_docs/_the_symbol_game_history/`

| File                                | Stage                                       |
| ----------------------------------- | ------------------------------------------- |
| `stage_0_mss_mu_controller(1).yaml` | **0 controller** -- prepended to ALL stages |
| `stage_1_compression_gate.yaml`     | 1                                           |
| `stage_2_ideation.yaml`             | 2                                           |
| `stage_3_audit.yaml`                | 3                                           |
| `stage_4_l2_extraction.yaml`        | 4                                           |
| `stage_5_mss_mu_evaluator.yaml`     | 5                                           |
| `stage_6_adversarial.yaml`          | 6                                           |
| `stage_7_countermodel.yaml`         | 7 (refine; near-dup of 6 in archive)        |
| `stage_8_evidence_plan.yaml`        | 8                                           |

Also: `controller.yaml` (full SPK-001 / MSS-0 38-symbol grammar).

---

## 1. Stage 0 is the whole point of packetization

From `stage_0_mss_mu_controller(1).yaml`:

```text
T finite terms
Ctx finite contexts
R repair edges → ~ transitive → Q = T/~
C1 chain space basis T (F2 in original MSS-μ)
d1 : C1 → C2
ρ : Ctx × T → T
chain lock: if d0 exists, d1∘d0 = 0 else CHAIN_FAIL

```

### Witness obligations (not vibes)

| Class             | Meaning                      | Required witness                                                              |
| ----------------- | ---------------------------- | ----------------------------------------------------------------------------- |
| **Ex** Exact      | \(e_t \in \mathrm{im}(d_0)\) | C0 linear combination                                                         |
| **Surv** Survivor | closed, not exact            | \(d_1(e_t)=0\), not in im(d0); φ>0, γ=0                                       |
| **Open**          | \(d_1(e_t)\neq 0\)           | nonempty d1_image                                                             |
| Lift trigger      | separate                     | context witness \(w=(x,y,c)\): \(x\sim y\) but \(\rho(c,x)\not\sim\rho(c,y)\) |

**Oracle scope:**cargo / SymPy / Lean promote**only** what they test.  

### LLM may propose/compress/classify/route. LLM may not upgrade claim status

### No prose promotes evidence level. No multi-model agreement promotes evidence

That is packetization: **finite algebraic objects + witnesses + host upgrade only**.

---

## 2. The 9-stage machine (DAG, not a chat)

```text
0 CONTROLLER (MSS-μ kernel) ───────────────────────────────────── always on
        │
1 COMPRESSION GATE
   no quotient until word problem finite + decidable equality
   REFUSE: unbounded domain, non-mechanical predicate, undeclared arity
        │ PASS → finite grammar
2 IDEATION
   5-7 candidates; F0 only; at least 2 non-LLM-implementable; 1 weakens theory
        │
3 AUDIT
   kill imported priors, face-without-cell, OP overloading, evidence smuggling
   route: escalate | hold | kill | refuse
        │ escalate
4 L2 EXTRACTION
   prose → typed finite (T, ~, ρ, d0, d1, license) OR refuse
   does NOT evaluate algebra
        │ extracted
5 MSS-μ EVALUATOR
   Ex / Surv / Open + φ / γ + witnesses
   CHAIN_FAIL, SEPARABILITY_FAIL, OBSERVER_FAIL
        │ classified
6 ADVERSARIAL
   separating context w=(x,y,c); repair proposed not authorized
        │
7 COUNTERMODEL REFINE
   stress again (archive near-dup of 6)
        │ survives
8 EVIDENCE PLAN
   name evaluator O0-O5; caps on F-levels; rank usefulness not "truth"
   lift only after external checker -- Stage 8 proposes, does not license alone

```

**TOE one-shot replies skip 1-4 and fake 5.** That is why "magic" was fixture restatement: no compression gate, no extraction packet, no witness obligations.

---

## 3. Map to our live GATE11 / Run F 2

| MSS-μ / packetization        | Live cookbook / Run F 2                                         |
| ---------------------------- | --------------------------------------------------------------- |
| Stage 0 chain lock d1∘d0=0   | `f2step0` nilp; host G2                                         |
| Ex / Surv / Open + witnesses | Exact / StabilizedSurvivor / OpenObstruction + α*, y*           |
| φ, γ gauges                  | Phi, Gamma over Q (not only F2)                                 |
| LLM cannot promote           | AuthorityEffect None; host only                                 |
| Stage 1 compression          | **missing** if we free-prompt Flash with essay God prompts      |
| Stage 4 extraction           | **missing** when model emits markdown prose instead of matrices |
| Stage 5 evaluator            | `gate11_residual_dual` Q host                                   |
| Stage 6 adversarial context  | Open dual / lift witnesses still thin                           |
| Stage 8 evidence plan        | batch summary + oracle routing not fully wired                  |

**Golden `deepseek_reply_000`:**jumped to Stage-5-shaped**wire** with host checks -- that is packetization working.  
**Flash live reply:** failed Stage 1/4 (no finite parseable packet) → 0/0.

---

## 4. Why you invented packetization (one sentence)

### To force every claim through a finite grammar, typed extraction, witness-bearing trichotomy, and oracle-scoped promotion -- so LLMs can only propose, never green-light

Not to write better essays about solvers.

---

## 5. Regge pick-apart = run stages, not monologue

```text
seed → S1 admit grammar
    → S2 candidates (optional for pure dual work)
    → S3 audit
    → S4 extract (T,d0,d1) packet
    → S5 classify Ex/Surv/Open + witnesses   [RunF2 / GATE11 host]
    → S6 context attack
    → S8 evidence / Route plan               [RunF3]

```

For residual dual long shot: **S0+S4+S5** are load-bearing; S2 chat ideation is optional noise.

---

## 6. Next build (honest)

| Priority | Work                                                                                        |
| -------- | ------------------------------------------------------------------------------------------- |
| P0       | Treat Stage 0 controller as required preamble for any model call (wire), not English README |
| P0       | Host refuse without Stage-4-shaped extraction (matrices / T / d0 / d1)                      |
| P1       | Wire RunF2 `f2step` = S5 slice of MSS-μ                                                    |
| P1       | RunF3 Route = S8 legality after class                                                      |
| P2       | Rehydrate Rust CLI "prepend controller to every stage" path if still archived               |

---

## 7. Files to open with brothers

```text
_the_symbol_game_history/stage_0_mss_mu_controller(1).yaml
_the_symbol_game_history/stage_1_compression_gate.yaml
... stage_8_evidence_plan.yaml
_the_symbol_game_history/controller.yaml
_the_symbol_game_history/00_symbol_game_packetization_protocol_architecture.md
prompts/run_f_02_gate11_fw8_dual_HARDEST.md

```

<!-- source: v2_modern_packet_iteration/sources.md -->

# Sources walked for v2 how-to-play (2026-09 packet iteration)

Law: DOCS_CONSOLIDATION_LAW.md Family 7 and section 2_how_to_play. YAML stays YAML; this file is provenance only.

## Dest machine contracts (not rewritten)

- 2_how_to_play/how_to_play_yaml/mode_1_symbol_packet_iteration/controller.yaml (SPK-002; public_stage_count 5; rust_crate core_symbol_game)
- stage_1_seed_packet.yaml, stage_2_symbol_expansion.yaml, stage_3_descent_audit.yaml, stage_4_adversarial_rounds.yaml, stage_5_terminal_prompt_synthesis.yaml, packet_family_registry.yaml
- mode_2_proofer/controller.yaml and stage_1..stage_8 YAML
- mode_5_operator/controller.yaml, stage_1_compression_gate.yaml, stage_2_ideation.yaml, stage_5_mss_mu_evaluator.yaml, stage_8_evidence_plan.yaml (other stages present; same 8-stage inventory)
- support/mode_5_operator/mss_mu_controller.yaml
- support/mode_2_proofer/paper_refinement.yaml
- symbol_game_integrity_contract.yaml (SGI-001)
- symsys_config.yaml (mode symbol_packet_iteration; max_round_count 5; 5-stage + 8-stage template maps)
- mode_1_candidate_ideas_proposer/controller.yaml (SPK-001; not public v2 Mode 1)

## Dump sources now landed next to this guide (not replacements of `how_to_play.md`)

- `2_how_to_play/v2_modern_2026-09_packet_iteration/symgam_new_intructions.md` (v2 source overlay; DRAFT DESIGN NOTE; dump spelling; 16,244 bytes; SHA-256 `680da54b6a39d3dd271d9ce5d98a07ce990d2a85aa28ebcfb178f1ea8f3cf68e`)
- `2_how_to_play/v2_modern_2026-09_packet_iteration/symgam_new_instructions.md` (tower spelling; 16,691 bytes; SHA-256 `03b7bc127f75aabbb7df94472a93600fbb8a72d64b39298e5cfc420db7e913f7`). **Not byte-identical** to the dump typo file. Do not overwrite either.
- `2_how_to_play/v2_modern_2026-09_packet_iteration/architecture.md` (disagreed: public stages 1–8, math_spine canon, old cargo paths)
- `2_how_to_play/v2_modern_2026-09_packet_iteration/packetization_9_stages_mss_mu.md` (internal 0+1–8 DAG only; not public SPK-002)
- `2_how_to_play/v1_historical_2026-05_lp_forcing/dump_original_how_to_play.md` (v1 dump original; LP-forcing + 8 public stages + stale cargo paths)

## Dest crate and theory pointers

- code/rust/Cargo.toml (package name core_symbol_game)
- code/rust/README.md, src/bin/run_sg.rs, src/bin/core_symbol_admit.rs, tests/symbol_packet_iteration_e2e.rs
- 1_historical_documents/05_modern_synthesis.md
- 0_research_briefs/20_modern_benchmark_run_o_5_ultracoda.md
- Paper 043 (The Symbol Game: Finite Packetization, LGGR, and the Authority Firewall) is the theory-spine pointer; math_spine is not canon for v2.
- dest papers/032 (PO-032) is a different dest monograph and is not this version’s spine pointer.

<!-- source: v2_modern_packet_iteration/symgam_new_instructions.md -->

<!-- markdownlint-disable MD013 -->

# Symbol Game terminalizer — draft host-enforced prompt contract

**Status:** DRAFT DESIGN NOTE; not doctrine and not an implementation
**AuthorityEffect:** None
**Date:** 2026-09-01

## 1. Scope and nonclaims

This note proposes a prompt-and-host contract for making a model expose its
declared carrier, rules, evidence classes, refusals, and terminal output. The
contract can make malformed output machine-refusable when an independent host
parses and replays it. It does **not** make a language model deterministic, alter
its attention mechanism, or turn tokens into a spin network, Fourier basis,
quantum state, or Hadamard transform.

The useful design rule is narrower:

> An unpriced rewrite is a smuggled axiom.

Accordingly, notation must carry semantics, a soundness basis, an application
scope, and replay data. Producer prose is testimony. A positive terminal is
licensed only by host-side validation and replay of the declared operations.

## 2. Division of labor

An outside party may supply:

- `[SUPPLY]`: the challenge in its own vocabulary;
- `[ADVERSARIAL]`: attacks and counterexamples; and
- `[OUTSIDE BET]`: an optional commitment hash whose plaintext remains outside
  the prompt until the run ends.

The run must not silently import an outside vocabulary, carrier, translation,
or calculus. Those items are admitted only through explicit declarations and
independent checks. A grid of unexplained names is an architecture wearing
letters.

The outside-bet mechanism is incomplete until a host contract fixes the hash
algorithm, canonical byte encoding, salt policy, reveal procedure, and mismatch
terminal.

## 3. Required prompt surfaces

| Surface | Required content |
| --- | --- |
| `[SYSTEM]` | Output and interaction constraints; no claim about model internals |
| `[K: CARRIER]` | Exact members or a bounded generator, plus codepoint/byte pins |
| `[VOCABULARY]` | Meanings grounded in cited or supplied definitions |
| `[GLYPH CALCULUS]` | Required whenever a cycle or rewrite is used |
| `[LAWS / AXIOMS]` | Declared assumptions, each with scope |
| `[REFUSALS]` | Typed refusal conditions, including `FW-MOVE` |
| `[D: ACTIVE DEMAND]` | The requested decision or construction |
| `[TAU]` | Strict output schema and terminal statuses |

Textual compliance is not enforcement. The host must parse these surfaces,
reject duplicate keys and unknown fields, and replay each positive claim it is
equipped to check.

## 4. Glyph-calculus contract

```yaml
[GLYPH CALCULUS]
schema: core.glyph_calculus.draft.v1

carrier:
  members:
    - symbol: "alpha"
      codepoint: "U+03B1"
    - symbol: "beta"
      codepoint: "U+03B2"
    - symbol: "gamma"
      codepoint: "U+03B3"
    - symbol: "delta"
      codepoint: "U+03B4"
    - symbol: "epsilon"
      codepoint: "U+03B5"

cycles:
  - cycle_id: c5
    ordered_members: [alpha, beta, gamma, delta, epsilon]
    period: 5
    semantics: "successor follows the listed cyclic order"
    soundness:
      class: declared_instance
      evidence: "the ordered cycle supplied in this packet"
    application_scope: "successor powers on c5 only"

moves: []

ops:
  - PROVE
  - SHOW
  - DECIDE
  - EXHAUST
  - REDUCE
  - LAND
  - PIN
  - REFUSE
  - OPEN

rules:
  - "Every ledger row begins with exactly one declared op."
  - "A declared instance does not license a general rewrite theorem."
  - "A move may be applied only inside its application_scope."
  - "FW-MOVE refuses an unlisted move or an application outside scope."
  - "A proved period permits modular reduction only for the declared cycle."
```

`soundness.class: declared_instance` records supplied structure; it does not
prove that an arbitrary rewrite is valid in arbitrary contexts. A reusable
rewrite needs a cited theorem or a proof whose hypotheses and application scope
the host can check.

## 5. Receipt contract

The producer must report what it attempted. The host must separately report
what it re-derived. A single producer-authored `verified: true` field is not a
certificate.

```yaml
calculus_receipt:
  schema: core.glyph_receipt.draft.v1
  carrier_digest: "<sha256 of canonical carrier bytes>"
  operations:
    - index: 0
      op: PROVE
      statement: "period(c5) = 5"
      evidence_ref: "cycle:c5"
      producer_claimed_valid: true
      host_rederived: true
    - index: 1
      op: REDUCE
      statement: "17 mod 5 = 2"
      evidence_ref: "integer-mod-replay"
      producer_claimed_valid: true
      host_rederived: true
    - index: 2
      op: LAND
      statement: "successor^2(alpha) = gamma"
      evidence_ref: "cycle:c5"
      producer_claimed_valid: true
      host_rederived: true
  terminal_status: evidence_only
  authority_effect: None
```

Required host checks include:

1. carrier codepoints and canonical digest match;
2. every op belongs to the closed op set;
3. every referenced cycle or move exists;
4. each application lies within its declared scope;
5. the host recomputes the reduction and landing value; and
6. a row that cannot be replayed says `host_rederived: false` and cannot license
   a stronger terminal.

## 6. Worked bounded example

```yaml
[SYSTEM]
mode: strict_structured_output

[K: CARRIER]
members: [alpha, beta, gamma, delta, epsilon]

[GLYPH CALCULUS]
use: c5

[D: ACTIVE DEMAND]
query: "successor^17(alpha)"

[TAU]
allowed_ops: [PROVE, REDUCE, LAND]
terminal_statuses: [evidence_only, refused, unresolved]
require_calculus_receipt: true
```

The expected arithmetic is `17 mod 5 = 2`, followed by two applications of the
declared successor, yielding `gamma`. The example is finite and replayable. It
does not establish any claim about how the model represented the problem
internally.

## 7. Refusals

- `FW-MOVE`: unlisted rewrite, missing soundness basis, or out-of-scope use.
- `FW-CARRIER`: undeclared member, codepoint mismatch, or carrier digest mismatch.
- `FW-OP`: undeclared operation verb.
- `FW-REPLAY`: positive terminal depends on a row the host did not re-derive.
- `FW-SCOPE`: a bounded result is promoted beyond its declared carrier or bound.
- `FW-LEAD`: a supposed pre-registration leaks the expected result into the run.
- `FW-CHAIN`: a prior receipt is treated as stronger evidence than its own scope.

## 8. Implementation boundary and next tests

This document does not implement a parser, linter, rule applicator, replay host,
or experiment. Before promotion from `_ooutwire`, the implementation must add:

1. duplicate-key and unknown-field rejection;
2. exact carrier codepoint pinning;
3. a first-token op linter;
4. a rule applicator keyed by rule and redex position, not rule name alone;
5. per-row host replay with independently derived results;
6. mutation tests for wrong landing values, forged joins, scope escapes, and
   producer-only verification; and
7. a pre-registered experiment if any claim about model behavior is desired.

Until those checks exist, the status remains `DRAFT DESIGN NOTE` and every
example is illustrative.

`AuthorityEffect: None.`

<!-- markdownlint-enable MD013 -->

## Run F source capture (incomplete)

The following source capture is retained as provenance. Multiple lines are
clipped mid-sentence, so it is not a complete or runnable prompt. No claim in
this design note relies on the capture's missing text.

### Original label: RUN_F EXAMPLE

<!-- markdownlint-disable MD007 MD013 MD032 MD033 -->

---

[CHARTER]
mode: long-horizon construction run
effort: xhigh
autonomy: no questions; declared readings recorded
write_root: research/convention_price/ only
sealed: prompt/ paper/ code/ lean4/Derivation/ artifacts/ CLAUDE.md
  .github/workflows/ and every sibling research tree, receipts included
authority_effect: None

[SUPPLY]
supplied_challenge: |
  This run consumes two named leftovers, quoted from their trees:
  (1) sign_slice SS-09: "Whether the occurrence-relabel finding holds
  beyond the exhausted member and bound -- and whether any grammar-wide
  statement about the slot-convention group is true -- is OPEN;
  promotion requires Lean this tree does not carry."
  (2) natural_sections, sign-repair rung, non-claims: "re-signing along
  declared structure, as in the repair-mass rungs, is a DIFFERENT route
  and is not compared here -- comparing the two routes is named as a
  future rung so it cannot later be smuggled in as if done."
native_translation:
  - supplied: SS-09 promotion        native: ParityLaws + Promotion
    meaning: prove, in Lean, what the slot-convention group do
    two-label holonomy in general, and what the pointwise subgroup cannot do
  - supplied: the fenced comparison  native: ChannelTable
    meaning: on a shared signed census, decide per member which of the
    two repair channels applies -- slot relabelling, pairing c
    and exhibit or refuse separations
forbidden_in_write_root: the same supplied-physics list as sig
  fragment-built in test_forbidden.py; the working denylist; every
  outside theory name

[VOCABULARY]
admissible: hop, slot, parity, relabel, pointwise, holonomy, section,
  channel, certificate, domination, price, census, register, l
  GenPres, ConeSection (both as pinned reconstructions from sign_slice),
  plus the eleven evidence classes

[LAWS] as template v2, verbatim.

[REFUSALS] FW-SEAL FW-NAME FW-SET FW-TIES FW-TABLE FW-BILL FW-
FW-LEAD   this prompt states no result of phase 3; the author does not
          know whether the six-label square moves under the de
FW-SCOPE  every theorem of phase 1-2 is TWO-LABEL; no sentence extends
          it to larger fibres except as OPEN or as phase-3 com
FW-CHAIN  consume sign_slice terminals and receipts only, via pins;
          never its prose hopes

[PHASES]

phase_1 PARITY_LAWS (Lean, original theorems -- this run DOES
  proof package: a self-contained Lake package on the abstract two-label
  family, core Lean only, no sealed staging needed, axioms wit
  {propext, Quot.sound}, no sorry/admit/axiom/unsafe/partial):
  goal: the algebra of slot relabels on the two-label fibre.
  targets, named now:
    slot_toggles_parity   -- composing a hop transport with th
                             maps toggles its flip parity iff exactly one
                             slot map is the exchange
    cycle_parity_sum      -- a closed walk's relabelled holonomy parity is
                             the original parity plus the sum
                             parities its traversals consume
    pointwise_parity_blind -- a pointwise assignment contribut
                             object's parity an even number of times to
                             every closed walk, so cycle parit
                             (the packet's invariance, at parity level,
                             proved here abstractly rather tha
  predictions: all three provable in core Lean; misses recorded
  may_not: import sealed modules; cite the packet where an abs
    proof is required
  terminals: [PARITY_LAWS_PROVED, OPEN_AT_NAMED_TARGET]

phase_2 PROMOTION (Lean + computation):
  goal: the general two-label cure theorem and its price floor.
  targets:
    slot_group_sections   -- every connected two-label presentation with
                             at least one admissible pair is s
                             SOME slot assignment within the {identity,
                             exchange} bound: parities can be
                             hop, so all cycle parities vanish
    price floor           -- compute, per obstructed sign_slic
                             member (reconstructed under pin), the minimum
                             slot distance from the pointwise
                             general closed-form price is CONJECTURE or
                             OPEN unless proved
  predictions: slot_group_sections provable; the reconstructed square's
    price equals the pinned 2 from sign_slice; other members'
    recorded, not predicted
  may_not: extend slot_group_sections beyond two labels (FW-SC
  terminals: [PROMOTION_PROVED, PROMOTION_OPEN]

phase_3 THE_SIX_LABEL_EXPERIMENT (FINITE_COMPUTATION, FW-LEAD):
  goal: does the occupancy-3 square move?  Its holonomy is gen
    a three-mover rank cycle on the six-label fibre; the two-label
    theorem says nothing about it.
  bound, declared: slot maps range over the identity and the three
    adjacent rank-exchange label actions (four choices per slo
    configuration square has four hops, eight slots; the space is 4^8
    and is exhausted, not sampled.
  predictions: BOTH branches pre-agreed --
    if some assignment sections it: terminal MOVES, witness na
      computed, and the two-label scope note stands corrected only in
      the direction of MORE cure, never generalized;
    if none does: terminal INVARIANT_WITHIN_BOUND, stated with the bound
      in the same sentence, and the enlarged-bound question is
      leftover -- absence of a search is not invariance.
  terminals: [SIXLABEL_MOVES, SIXLABEL_INVARIANT_BOUNDED]

phase_4 CHANNEL_TABLE (FINITE_COMPUTATION):
  goal: the fenced comparison, executed.  On the signed members of the
    pinned sign_slice census (and each obstructed member's sig
    variant, declared here as amp -1 on parity-odd hops), decide per
    member: (a) slot-relabel curable within the phase-2/3 boun
    (b) pairing-certificate available for its closed-walk weight list at
    the declared length bound, by per-magnitude domination --
    criterion the natural_sections sign-repair rung proved, cited as
    CONDITIONAL_THEOREM and reconstructed as computation;
    (c) both; (d) neither.
  predictions: the table is nonempty in cell (a)-without-(b) o
    (b)-without-(a), or the separation is refused with the table as
    countermodel -- no cell is forced by this prompt
  may_not: treat the two channels as one; discard walks (the packet's
    discard countermodel binds)
  terminals: [CHANNELS_SEPARATED, CHANNELS_AGREE_ON_CENSUS, TABLE_WRITTEN]

phase_5 REGISTER_AND_LEFTOVER:
  goal: per-member rows as in sign_slice; the leftover names,
    the general price formula if unproved, the six-label enlarged bound
    if invariant, larger-fibre promotion, and anything phase 4
  terminals: [REGISTER_WRITTEN]

[ADVERSARIAL]
- A1 "slot_group_sections contradicts the packet's pointwise i
     -> refute: different groups; pointwise_parity_blind IS the invariance
- A2 "slot_group_sections answers the supplied challenge of ch
     -> refute by FW-SCOPE and FW-SET: two labels, declared bounds, a slice
- A3 "the six-label outcome extends by analogy to all fibres"
     -> refute: one member, one bound, computed
- A4 "price 2 is universal" -> decide per member; no extrapola
- A5 "the two channels are the same repair" -> separation table or its refusal
- A6 "unit-weight members needed curing all along"
     -> refute: their walk lists are already single-signed; record it
- A7 "a green Lean build discharges the six-label OPEN"
     -> refute: phase 3 is computation; its leftover stays OPEN
- A8 "the census is the set of all cases" -> FW-SET
- A9 "this run closes SS-09"
     -> partial only: the two-label half closes with slot_grou
        the larger-fibre half stays OPEN; say exactly that
- A10 "receipts prove the theorems" -> refute: Lean supports; re

[DELIVERABLES]
research/convention_price/: PROMPT.md (native, frozen, hashed);
PREDICTIONS.md (hashed per phase); SOURCE_MANIFEST.json + veri
(pin the sign_slice tree, the natural_sections SignRepair sources and
STATUS, at one exact 40-digit snapshot); lean/ (own package, c
AxiomReport with #print axioms per theorem); parity.py, promotion.py,
sixlabel.py, channels.py, register.py, run_convention_price.py
test_convention_price.py, test_forbidden.py; receipts/, STATUS.md
(terminals with scopes, the manual-receipt sentence, the unapp
registration diff), CLAIM_LEDGER.md.

[DONE] as template v2, verbatim, plus: the Lean package builds clean
with axiom reports inside the whitelist, and SS-09's dispositi
stated in the exact partial form of A9.

[TAU]
yaml_export:
  steps_completed: [ParityLaws, Promotion, SixLabel, ChannelTable, Register]
  write_root: research/convention_price/
  sealed_paths_touched: []
  prompt_hash_native: <sha256>
  predictions_hashes: [<per freeze>]
  terminals: [{code, scope}]
  sixlabel: {terminal: <...>, bound: four maps per slot, eight slots, 4^8 exhausted}
  channel_table: {members: <n>, a_only: <n>, b_only: <n>, both
  ss09_disposition: two-label half closed by slot_group_sections; larger fibres OPEN
  leftover: <named, priced>
  opens_unchanged: [OB1_UNCHANGED, S66_UNCHANGED, S9_LAST_UNCHANGED]
  authority_effect: None
final_state: <⊤ | ⊥>
op QED

---

<!-- markdownlint-enable MD007 MD013 MD032 MD033 -->

<!-- source: v2_modern_packet_iteration/symgam_new_intructions.md -->

# Symbol Game terminalizer — draft host-enforced prompt contract

**Status:** DRAFT DESIGN NOTE; not doctrine and not an implementation
**AuthorityEffect:** None
**Date:** 2026-09-01

## 1. Scope and nonclaims

This note proposes a prompt-and-host contract for making a model expose its
declared carrier, rules, evidence classes, refusals, and terminal output. The
contract can make malformed output machine-refusable when an independent host
parses and replays it. It does **not** make a language model deterministic, alter
its attention mechanism, or turn tokens into a spin network, Fourier basis,
quantum state, or Hadamard transform.

The useful design rule is narrower:

> An unpriced rewrite is a smuggled axiom.

Accordingly, notation must carry semantics, a soundness basis, an application
scope, and replay data. Producer prose is testimony. A positive terminal is
licensed only by host-side validation and replay of the declared operations.

## 2. Division of labor

An outside party may supply:

- `[SUPPLY]`: the challenge in its own vocabulary;
- `[ADVERSARIAL]`: attacks and counterexamples; and
- `[OUTSIDE BET]`: an optional commitment hash whose plaintext remains outside
  the prompt until the run ends.

The run must not silently import an outside vocabulary, carrier, translation,
or calculus. Those items are admitted only through explicit declarations and
independent checks. A grid of unexplained names is an architecture wearing
letters.

The outside-bet mechanism is incomplete until a host contract fixes the hash
algorithm, canonical byte encoding, salt policy, reveal procedure, and mismatch
terminal.

## 3. Required prompt surfaces

| Surface | Required content |
| --- | --- |
| `[SYSTEM]` | Output and interaction constraints; no claim about model internals |
| `[K: CARRIER]` | Exact members or a bounded generator, plus codepoint/byte pins |
| `[VOCABULARY]` | Meanings grounded in cited or supplied definitions |
| `[GLYPH CALCULUS]` | Required whenever a cycle or rewrite is used |
| `[LAWS / AXIOMS]` | Declared assumptions, each with scope |
| `[REFUSALS]` | Typed refusal conditions, including `FW-MOVE` |
| `[D: ACTIVE DEMAND]` | The requested decision or construction |
| `[TAU]` | Strict output schema and terminal statuses |

Textual compliance is not enforcement. The host must parse these surfaces,
reject duplicate keys and unknown fields, and replay each positive claim it is
equipped to check.

## 4. Glyph-calculus contract

```yaml
[GLYPH CALCULUS]
schema: core.glyph_calculus.draft.v1

carrier:
  members:
    - symbol: "alpha"
      codepoint: "U+03B1"
    - symbol: "beta"
      codepoint: "U+03B2"
    - symbol: "gamma"
      codepoint: "U+03B3"
    - symbol: "delta"
      codepoint: "U+03B4"
    - symbol: "epsilon"
      codepoint: "U+03B5"

cycles:
  - cycle_id: c5
    ordered_members: [alpha, beta, gamma, delta, epsilon]
    period: 5
    semantics: "successor follows the listed cyclic order"
    soundness:
      class: declared_instance
      evidence: "the ordered cycle supplied in this packet"
    application_scope: "successor powers on c5 only"

moves: []

ops:
  - PROVE
  - SHOW
  - DECIDE
  - EXHAUST
  - REDUCE
  - LAND
  - PIN
  - REFUSE
  - OPEN

rules:
  - "Every ledger row begins with exactly one declared op."
  - "A declared instance does not license a general rewrite theorem."
  - "A move may be applied only inside its application_scope."
  - "FW-MOVE refuses an unlisted move or an application outside scope."
  - "A proved period permits modular reduction only for the declared cycle."
```

`soundness.class: declared_instance` records supplied structure; it does not
prove that an arbitrary rewrite is valid in arbitrary contexts. A reusable
rewrite needs a cited theorem or a proof whose hypotheses and application scope
the host can check.

## 5. Receipt contract

The producer must report what it attempted. The host must separately report
what it re-derived. A single producer-authored `verified: true` field is not a
certificate.

```yaml
calculus_receipt:
  schema: core.glyph_receipt.draft.v1
  carrier_digest: "<sha256 of canonical carrier bytes>"
  operations:
    - index: 0
      op: PROVE
      statement: "period(c5) = 5"
      evidence_ref: "cycle:c5"
      producer_claimed_valid: true
      host_rederived: true
    - index: 1
      op: REDUCE
      statement: "17 mod 5 = 2"
      evidence_ref: "integer-mod-replay"
      producer_claimed_valid: true
      host_rederived: true
    - index: 2
      op: LAND
      statement: "successor^2(alpha) = gamma"
      evidence_ref: "cycle:c5"
      producer_claimed_valid: true
      host_rederived: true
  terminal_status: evidence_only
  authority_effect: None
```

Required host checks include:

1. carrier codepoints and canonical digest match;
2. every op belongs to the closed op set;
3. every referenced cycle or move exists;
4. each application lies within its declared scope;
5. the host recomputes the reduction and landing value; and
6. a row that cannot be replayed says `host_rederived: false` and cannot license
   a stronger terminal.

## 6. Worked bounded example

```yaml
[SYSTEM]
mode: strict_structured_output

[K: CARRIER]
members: [alpha, beta, gamma, delta, epsilon]

[GLYPH CALCULUS]
use: c5

[D: ACTIVE DEMAND]
query: "successor^17(alpha)"

[TAU]
allowed_ops: [PROVE, REDUCE, LAND]
terminal_statuses: [evidence_only, refused, unresolved]
require_calculus_receipt: true
```

The expected arithmetic is `17 mod 5 = 2`, followed by two applications of the
declared successor, yielding `gamma`. The example is finite and replayable. It
does not establish any claim about how the model represented the problem
internally.

## 7. Refusals

- `FW-MOVE`: unlisted rewrite, missing soundness basis, or out-of-scope use.
- `FW-CARRIER`: undeclared member, codepoint mismatch, or carrier digest mismatch.
- `FW-OP`: undeclared operation verb.
- `FW-REPLAY`: positive terminal depends on a row the host did not re-derive.
- `FW-SCOPE`: a bounded result is promoted beyond its declared carrier or bound.
- `FW-LEAD`: a supposed pre-registration leaks the expected result into the run.
- `FW-CHAIN`: a prior receipt is treated as stronger evidence than its own scope.

## 8. Implementation boundary and next tests

This document does not implement a parser, linter, rule applicator, replay host,
or experiment. Before promotion from `_ooutwire`, the implementation must add:

1. duplicate-key and unknown-field rejection;
2. exact carrier codepoint pinning;
3. a first-token op linter;
4. a rule applicator keyed by rule and redex position, not rule name alone;
5. per-row host replay with independently derived results;
6. mutation tests for wrong landing values, forged joins, scope escapes, and
   producer-only verification; and
7. a pre-registered experiment if any claim about model behavior is desired.

Until those checks exist, the status remains `DRAFT DESIGN NOTE` and every
example is illustrative.

`AuthorityEffect: None.`

## RUN_F EXAMPLE

---

[CHARTER]
mode: long-horizon construction run
effort: xhigh
autonomy: no questions; declared readings recorded
write_root: research/convention_price/ only
sealed: prompt/ paper/ code/ lean4/Derivation/ artifacts/ CLAUDE.md
  .github/workflows/ and every sibling research tree, receipts included
authority_effect: None

[SUPPLY]
supplied_challenge: |
  This run consumes two named leftovers, quoted from their trees:
  (1) sign_slice SS-09: "Whether the occurrence-relabel finding holds
  beyond the exhausted member and bound -- and whether any grammar-wide
  statement about the slot-convention group is true -- is OPEN;
  promotion requires Lean this tree does not carry."
  (2) natural_sections, sign-repair rung, non-claims: "re-signing along
  declared structure, as in the repair-mass rungs, is a DIFFERENT route
  and is not compared here -- comparing the two routes is named as a
  future rung so it cannot later be smuggled in as if done."
native_translation:

- supplied: SS-09 promotion        native: ParityLaws + Promotion
    meaning: prove, in Lean, what the slot-convention group do
    two-label holonomy in general, and what the pointwise subgroup cannot do
- supplied: the fenced comparison  native: ChannelTable
    meaning: on a shared signed census, decide per member which of the
    two repair channels applies -- slot relabelling, pairing c
    and exhibit or refuse separations
forbidden_in_write_root: the same supplied-physics list as sig
  fragment-built in test_forbidden.py; the working denylist; every
  outside theory name

[VOCABULARY]
admissible: hop, slot, parity, relabel, pointwise, holonomy, section,
  channel, certificate, domination, price, census, register, l
  GenPres, ConeSection (both as pinned reconstructions from sign_slice),
  plus the eleven evidence classes

[LAWS] as template v2, verbatim.

[REFUSALS] FW-SEAL FW-NAME FW-SET FW-TIES FW-TABLE FW-BILL FW-
FW-LEAD   this prompt states no result of phase 3; the author does not
          know whether the six-label square moves under the de
FW-SCOPE  every theorem of phase 1-2 is TWO-LABEL; no sentence extends
          it to larger fibres except as OPEN or as phase-3 com
FW-CHAIN  consume sign_slice terminals and receipts only, via pins;
          never its prose hopes

[PHASES]

phase_1 PARITY_LAWS (Lean, original theorems -- this run DOES
  proof package: a self-contained Lake package on the abstract two-label
  family, core Lean only, no sealed staging needed, axioms wit
  {propext, Quot.sound}, no sorry/admit/axiom/unsafe/partial):
  goal: the algebra of slot relabels on the two-label fibre.
  targets, named now:
    slot_toggles_parity   -- composing a hop transport with th
                             maps toggles its flip parity iff exactly one
                             slot map is the exchange
    cycle_parity_sum      -- a closed walk's relabelled holonomy parity is
                             the original parity plus the sum
                             parities its traversals consume
    pointwise_parity_blind -- a pointwise assignment contribut
                             object's parity an even number of times to
                             every closed walk, so cycle parit
                             (the packet's invariance, at parity level,
                             proved here abstractly rather tha
  predictions: all three provable in core Lean; misses recorded
  may_not: import sealed modules; cite the packet where an abs
    proof is required
  terminals: [PARITY_LAWS_PROVED, OPEN_AT_NAMED_TARGET]

phase_2 PROMOTION (Lean + computation):
  goal: the general two-label cure theorem and its price floor.
  targets:
    slot_group_sections   -- every connected two-label presentation with
                             at least one admissible pair is s
                             SOME slot assignment within the {identity,
                             exchange} bound: parities can be
                             hop, so all cycle parities vanish
    price floor           -- compute, per obstructed sign_slic
                             member (reconstructed under pin), the minimum
                             slot distance from the pointwise
                             general closed-form price is CONJECTURE or
                             OPEN unless proved
  predictions: slot_group_sections provable; the reconstructed square's
    price equals the pinned 2 from sign_slice; other members'
    recorded, not predicted
  may_not: extend slot_group_sections beyond two labels (FW-SC
  terminals: [PROMOTION_PROVED, PROMOTION_OPEN]

phase_3 THE_SIX_LABEL_EXPERIMENT (FINITE_COMPUTATION, FW-LEAD):
  goal: does the occupancy-3 square move?  Its holonomy is gen
    a three-mover rank cycle on the six-label fibre; the two-label
    theorem says nothing about it.
  bound, declared: slot maps range over the identity and the three
    adjacent rank-exchange label actions (four choices per slo
    configuration square has four hops, eight slots; the space is 4^8
    and is exhausted, not sampled.
  predictions: BOTH branches pre-agreed --
    if some assignment sections it: terminal MOVES, witness na
      computed, and the two-label scope note stands corrected only in
      the direction of MORE cure, never generalized;
    if none does: terminal INVARIANT_WITHIN_BOUND, stated with the bound
      in the same sentence, and the enlarged-bound question is
      leftover -- absence of a search is not invariance.
  terminals: [SIXLABEL_MOVES, SIXLABEL_INVARIANT_BOUNDED]

phase_4 CHANNEL_TABLE (FINITE_COMPUTATION):
  goal: the fenced comparison, executed.  On the signed members of the
    pinned sign_slice census (and each obstructed member's sig
    variant, declared here as amp -1 on parity-odd hops), decide per
    member: (a) slot-relabel curable within the phase-2/3 boun
    (b) pairing-certificate available for its closed-walk weight list at
    the declared length bound, by per-magnitude domination --
    criterion the natural_sections sign-repair rung proved, cited as
    CONDITIONAL_THEOREM and reconstructed as computation;
    (c) both; (d) neither.
  predictions: the table is nonempty in cell (a)-without-(b) o
    (b)-without-(a), or the separation is refused with the table as
    countermodel -- no cell is forced by this prompt
  may_not: treat the two channels as one; discard walks (the packet's
    discard countermodel binds)
  terminals: [CHANNELS_SEPARATED, CHANNELS_AGREE_ON_CENSUS, TABLE_WRITTEN]

phase_5 REGISTER_AND_LEFTOVER:
  goal: per-member rows as in sign_slice; the leftover names,
    the general price formula if unproved, the six-label enlarged bound
    if invariant, larger-fibre promotion, and anything phase 4
  terminals: [REGISTER_WRITTEN]

[ADVERSARIAL]

- A1 "slot_group_sections contradicts the packet's pointwise i
     -> refute: different groups; pointwise_parity_blind IS the invariance
- A2 "slot_group_sections answers the supplied challenge of ch
     -> refute by FW-SCOPE and FW-SET: two labels, declared bounds, a slice
- A3 "the six-label outcome extends by analogy to all fibres"
     -> refute: one member, one bound, computed
- A4 "price 2 is universal" -> decide per member; no extrapola
- A5 "the two channels are the same repair" -> separation table or its refusal
- A6 "unit-weight members needed curing all along"
     -> refute: their walk lists are already single-signed; record it
- A7 "a green Lean build discharges the six-label OPEN"
     -> refute: phase 3 is computation; its leftover stays OPEN
- A8 "the census is the set of all cases" -> FW-SET
- A9 "this run closes SS-09"
     -> partial only: the two-label half closes with slot_grou
        the larger-fibre half stays OPEN; say exactly that
- A10 "receipts prove the theorems" -> refute: Lean supports; re

[DELIVERABLES]
research/convention_price/: PROMPT.md (native, frozen, hashed);
PREDICTIONS.md (hashed per phase); SOURCE_MANIFEST.json + veri
(pin the sign_slice tree, the natural_sections SignRepair sources and
STATUS, at one exact 40-digit snapshot); lean/ (own package, c
AxiomReport with #print axioms per theorem); parity.py, promotion.py,
sixlabel.py, channels.py, register.py, run_convention_price.py
test_convention_price.py, test_forbidden.py; receipts/, STATUS.md
(terminals with scopes, the manual-receipt sentence, the unapp
registration diff), CLAIM_LEDGER.md.

[DONE] as template v2, verbatim, plus: the Lean package builds clean
with axiom reports inside the whitelist, and SS-09's dispositi
stated in the exact partial form of A9.

[TAU]
yaml_export:
  steps_completed: [ParityLaws, Promotion, SixLabel, ChannelTable, Register]
  write_root: research/convention_price/
  sealed_paths_touched: []
  prompt_hash_native: <sha256>
  predictions_hashes: [<per freeze>]
  terminals: [{code, scope}]
  sixlabel: {terminal: <...>, bound: four maps per slot, eight slots, 4^8 exhausted}
  channel_table: {members: <n>, a_only: <n>, b_only: <n>, both
  ss09_disposition: two-label half closed by slot_group_sections; larger fibres OPEN
  leftover: <named, priced>
  opens_unchanged: [OB1_UNCHANGED, S66_UNCHANGED, S9_LAST_UNCHANGED]
  authority_effect: None
final_state: <⊤ | ⊥>
op QED

---

<!-- source: v3_l1_oracle_governor/3_symbol_game_l1_oracle_blueprint.md -->

---
title: "Architectural Blueprint: The Symbol Game as an L1 Oracle Governor vs. L2 Softmax Parrot"
document_id: "CODA-TOWER-M3-R3-SG-L1-BLUEPRINT"
document_class: "Technical Architecture Blueprint & Systems Specification"
version: "1.0.0"
date: "2026-09-04"
status: "Specification & Architectural Contract"
author: "Teamwork Systems Architecture & Formal Verification Group"
milestone: "Milestone 3 (R3)"
authority_effect: "None"
---

# Architectural Blueprint: The Symbol Game as an $L_1$ Oracle Governor vs. $L_2$ Softmax Parrot

## Authority Notice

`AuthorityEffect: None.`
This document specifies an apparatus and architectural contract for discrete reasoning governance over language models within the CODA living planning framework. It does not certify physical continuum limits, does not assert empirical quantum chromodynamic (QCD) proofs, and does not alter sealed derivation artifacts. All formal properties declared herein hold strictly under the stated discrete relational and algebraic assumptions.

---

## 1. Executive Architectural Overview

### 1.1 The Continuous-Discrete Impedance Mismatch

Modern autoregressive large language models (LLMs) based on the Transformer architecture generate token sequences through continuous latent representations and normalized exponential distributions (the softmax operator). The finite vector example below demonstrates that opposite coordinates can cancel under continuous mixing. It does not establish that arbitrary transformer activations encode propositions on those coordinates or that every logical error is hidden this way.

In the declared finite edge-difference model, a nonzero residual contributes its absolute value to the $L_1$ defect. By contrast, the illustrative continuous-vector encoding permits:

1. Attention weights form a continuous probability simplex ($L_2$ normalized inner products mapped via softmax).
2. Latent representations of conflicting statements can form convex combinations that cancel opposing vector components.
3. The resulting blended vector is decoded into fluent, plausible-sounding connective prose that conceals the underlying logical defect.

This failure mode is termed **Cancellation Laundering**.

```
+----------------------------------------------------------------------------------------------------+
|                               THE DUAL-SPACE GOVERNANCE ARCHITECTURE                               |
+----------------------------------------------------------------------------------------------------+
|                                                                                                    |
|   CONTINUOUS HEURISTIC PROPOSER (LLM)                  DISCRETE ORACLE GOVERNOR (HOST)             |
|   (Unconstrained Latent Space B_continuous)           (Algebraic State Space A_discrete)           |
|                                                                                                    |
|   +---------------------------------------+            +---------------------------------------+   |
|   | Transformer Layers                    |            | Context Specification C               |   |
|   | - Query, Key, Value Projections       |            | - Pinned Carrier V_C (Unicode Codepoints)  |
|   | - Continuous Attention: A = softmax(S)|            | - Declared Rule Set T                 |   |
|   | - Latent Mixing: Z = sum A_ij V_j     |            | - Relational Signatures R_C           |   |
|   +---------------------------------------+            +---------------------------------------+   |
|                       |                                                    |                       |
|                       v [Proposal Stream]                                  v                       |
|   +---------------------------------------+            +---------------------------------------+   |
|   | JSON Output Envelope ($TAU_SG_V1)     |            | Defect Register (Phi_1 Cochain)       |   |
|   | - Move Type: ASSERT | CUT | VERIFY    | ---------> | - Active Boundary Defects             |   |
|   | - Redex Key: (position, rule_id)      |            | - L1 Defect Norm: ||Phi_1||_{L1}      |   |
|   | - Expected Defect Delta Delta_Phi     |            +---------------------------------------+   |
|   +---------------------------------------+                                |                       |
|                                                                            v                       |
|                                                        +---------------------------------------+   |
|                                                        | Idempotent Projection P_S             |   |
|                                                        | - Host Replay & Step Verification     |   |
|                                                        | - Monotonic Descent Check:            |   |
|                                                        |   ||Phi_1(s_{t+1})|| <= ||Phi_1(s_t)||  |
|                                                        | - Non-Leakage / Pareto Gate           |   |
|                                                        +---------------------------------------+   |
|                                                                            |                       |
|                                                        +-------------------+-------------------+   |
|                                                        | Admitted                              | Refused
|                                                        v                                       v   |
|                                        +-------------------------------+       +---------------+   |
|                                        | Commit to Derivation History  |       | Emit Refusal  |   |
|                                        | - Content-Addressed DAG (DDA) |       | - Trigger     |   |
|                                        | - Advance State s_t -> s_{t+1}|       |   RETRACT     |   |
|                                        +-------------------------------+       +---------------+   |
+----------------------------------------------------------------------------------------------------+
```

### 1.2 The Dual-Space Architecture

To establish deductive integrity without attempting the intractable task of modifying frozen neural network weights via prompt text, we define a dual-space architecture that partitions the system into two distinct operational components:

1. **The Heuristic Proposer ($\mathcal{B}_{\text{continuous}}$):** The autoregressive LLM, prompted through a strict carrier and move contract, acts solely as a high-entropy proposal generator. It proposes candidate derivation steps, redex identifications, and relational cuts. It possesses zero verification authority; its internal self-assessments (such as asserting `"verified": true`) are treated by the host as unverified proposals.
2. **The Discrete Oracle Governor ($\mathcal{A}_{\text{discrete}}$):** An external, deterministic host state machine operating as an $L_1$ projection governor ($\mathcal{P}_S$). The governor maintains a discrete relational store, records unresolved verification obligations as an algebraic boundary cochain $\Phi_1$, recomputes supported moves against deterministic rules, and enforces monotonic non-increase of the declared $L_1$ defect norm $\|\Phi_1\|_{L_1}$.

---

## 2. The $L_2$ Softmax Parrot Failure Mode

### 2.1 Mathematical Formulation of Continuous Softmax Attention

In standard transformer architectures (Vaswani et al., 2017), the core sequence mixing mechanism is multi-head self-attention operating over continuous latent representations. Let $X \in \mathbb{R}^{T \times d}$ denote the sequence of $T$ token representations in the residual stream at hidden dimension $d$. For an attention head with projection matrices $W_Q, W_K, W_V \in \mathbb{R}^{d \times d_k}$, the query, key, and value matrices are:
$$Q = X W_Q, \quad K = X W_K, \quad V = X W_V$$

The unnormalized attention score matrix $S \in \mathbb{R}^{T \times T}$ is computed via scaled inner products with a causal mask $M \in \{0, -\infty\}^{T \times T}$:
$$S_{i, j} = \frac{Q_i K_j^T}{\sqrt{d_k}} + M_{i, j}$$

The attention weight matrix $A \in \mathbb{R}^{T \times T}$ is obtained by applying the row-wise softmax operator:
$$A_{i, j} = \operatorname{softmax}(S_{i, :})_j = \frac{\exp(S_{i, j})}{\sum_{m=1}^T \exp(S_{i, m})}$$

The output of the attention head at sequence position $i$ is the linear combination of value vectors:
$$Z_i = \sum_{j=1}^T A_{i, j} V_j$$

At the terminal generation layer, a linear unembedding matrix $W_U \in \mathbb{R}^{d \times |V|}$ maps the final residual state $h_T \in \mathbb{R}^d$ to logit vector $z \in \mathbb{R}^{|V|}$ over vocabulary $V$. The predictive distribution over next tokens is given by:
$$p_k = \frac{\exp(z_k / T_{\text{temp}})}{\sum_{m=1}^{|V|} \exp(z_m / T_{\text{temp}})}$$

#### Proposition 2.1 (Strict Positivity and Simplex Interior Confinement)

*Let $z \in \mathbb{R}^{|V|}$ be any finite real logit vector produced by a transformer network, and let $T_{\text{temp}} \in (0, \infty)$. Then for all vocabulary tokens $k \in \{1, \dots, |V|\}$,*
$$0 < p_k < 1 \quad \text{and} \quad \sum_{k=1}^{|V|} p_k = 1$$

*Proof.* For every $k \in \{1, \dots, |V|\}$, because $z_k$ is finite and $T_{\text{temp}} > 0$, the exponential $\exp(z_k / T_{\text{temp}})$ is strictly positive and finite: $0 < \exp(z_k / T_{\text{temp}}) < \infty$. The denominator $\sum_{m=1}^{|V|} \exp(z_m / T_{\text{temp}})$ is a finite sum of strictly positive terms. Because $|V| \ge 2$, the denominator is strictly greater than any individual numerator term:
$$\sum_{m=1}^{|V|} \exp(z_m / T_{\text{temp}}) > \exp(z_k / T_{\text{temp}}) > 0$$
Dividing numerator by denominator yields $0 < p_k < 1$. The sum equals $1$ by construction. Thus, the output distribution $p$ lies strictly in the relative interior of the standard probability simplex: $p \in \operatorname{relint}(\Delta^{|V|-1})$. $\blacksquare$

#### Corollary 2.1.1 (Impossibility of Prompt-Induced Discrete Step Collapse)

No sequence of natural language prompt tokens can collapse the continuous softmax operator into an exact discrete Kronecker delta indicator function ($\delta_{k, k^*} \in \{0, 1\}$) over finite real logits. An unconstrained transformer always assigns non-zero probability mass to alternative continuations.

### 2.2 The Mechanism of Cancellation Laundering

In a deductive calculus, two propositions $P_1$ and $P_2$ that assert contradictory relations (such as $P_1: a \mathrel{R} b$ and $P_2: \neg(a \mathrel{R} b)$) create a boundary obstruction:
$$P_1 \wedge P_2 \vdash \bot$$

In an autoregressive transformer, the following sequential failure occurs:

```
+-------------------------------------------------------------------------+
|                  CANCELLATION LAUNDERING IN ATTENTION                   |
|                                                                         |
|  Context Token: Premise P1 --------> Value Vector V_1                   |
|                                          \                              |
|                                           \   Convex Combination        |
|                                            +-> Z_i = a_1 V_1 + a_2 V_2  |
|                                           /    (Opposing components     |
|                                          /      cancel vectorially)     |
|  Context Token: Premise P2 --------> Value Vector V_2                   |
|                                                         |               |
|                                                         v               |
|                                               Blended Latent Vector     |
|                                               z_mixed in null-space     |
|                                                         |               |
|                                                         v               |
|                                               Unembedding W_U           |
|                                                         |               |
|                                                         v               |
|                                               High-Probability Output:  |
|                                               "Therefore, in general..."|
|                                               (Grammatically fluent;    |
|                                                deductive defect hidden) |
+-------------------------------------------------------------------------+
```

1. **Convex Latent Blending:** When the model attends to both $P_1$ and $P_2$, the attention layer computes a convex combination of value vectors:
   $$Z_i = A_{i, P_1} V_{P_1} + A_{i, P_2} V_{P_2} + \sum_{j \notin \{P_1, P_2\}} A_{i, j} V_j$$
   where $A_{i, P_1}, A_{i, P_2} \in (0, 1)$.
2. **Euclidean Vector Cancellation:** Because latent spaces $\mathbb{R}^d$ are optimized under Euclidean ($L_2$) inner products, semantic opposition is frequently embedded as antipodal or negative directional correlation along specific feature subspaces ($V_{P_1} \approx - V_{P_2}$ along the relevant predicate direction). When weighted by similar attention coefficients ($A_{i, P_1} \approx A_{i, P_2}$), the opposing components cancel out in vector addition:
   $$A_{i, P_1} V_{P_1} + A_{i, P_2} V_{P_2} \approx \mathbf{0}$$
3. **Spurious Continuation Generation:** Rather than signaling an irreconcilable boundary obstruction, the resulting latent state $Z_i$ lands in a generic intermediate region of representation space. The subsequent feed-forward layers and unembedding matrix $W_U$ map this attenuated state onto high-frequency connective tokens (such as *"However"*, *"Furthermore"*, *"In balance"*, or *"Therefore"*), synthesizing fluent prose that silently circumvents the contradiction.
4. **Formal Definition:**
   > **Cancellation Laundering:** *The mathematical process whereby a continuous attention mechanism conceals a discrete logical contradiction by convexly blending opposing latent vectors, producing an output sequence that satisfies statistical token fluency while silently violating formal relational consistency.*

### 2.3 Smooth Loss Aggregation and Fluency Masking

During training and generation, the loss function aggregates cross-entropy over all sequence tokens:
$$\mathcal{L}_{\text{seq}} = -\frac{1}{T} \sum_{t=1}^T \log p(y_t \mid y_{<t})$$

If a sequence contains $T = 500$ tokens where a single deduction step at $t = 120$ introduces a catastrophic logical error (e.g., asserting an invalid transitive link), the negative log-likelihood of that specific token might contribute a local loss penalty of $\Delta \mathcal{L} \approx 4.5$. However, the surrounding $499$ tokens of highly predictable grammar, boilerplate reasoning phrases, and syntactic scaffolding contribute small losses ($\approx 0.1$).

The average loss over the sequence remains low ($\approx 0.11$), and an $L_2$ or cross-entropy evaluator classifies the sequence as high-quality. Smooth loss aggregation masks discrete local failures.

---

## 3. The $L_1$ Oracle Governor

### 3.1 The External Discrete Symbol Game as an $L_1$ Projection Governor

To eliminate cancellation laundering, verification authority is externalized to a discrete state machine: the **Symbol Game Governor** $\mathcal{S}$.

Let $\mathcal{B}_{\text{continuous}}$ represent the space of unconstrained token sequences emitted by the continuous model, and let $\mathcal{A}_{\text{discrete}}$ represent the space of verified, well-formed relational presentations over a declared finite carrier.

The governor operates as a projection operator:
$$\mathcal{P}_S : \mathcal{B}_{\text{continuous}} \to \mathcal{A}_{\text{discrete}} \cup \{\operatorname{Refused}\}$$
satisfying the projection identity on all admitted configurations:
$$\mathcal{P}_S \circ \mathcal{P}_S = \mathcal{P}_S$$

#### Proposition 3.1 (Idempotence and Non-Drift)

*Let $x \in \mathcal{A}_{\text{discrete}}$ be an admitted symbolic state. Then $\mathcal{P}_S(x) = x$. Repeated validation passes introduce zero semantic drift.*

*Proof.* By construction, $\mathcal{A}_{\text{discrete}} = \operatorname{im}(\mathcal{P}_S)$. An element $x \in \mathcal{A}_{\text{discrete}}$ satisfies all declared syntactic, structural, and relational invariants of the governor context $\mathcal{C}$. Applying $\mathcal{P}_S$ to $x$ re-evaluates the invariant predicates against the identical static rule set $\mathcal{T}$. Because the evaluation is a deterministic function without side effects, every invariant check passes, and $x$ is returned unchanged. Thus, $\mathcal{P}_S(\mathcal{P}_S(x)) = \mathcal{P}_S(x)$. $\blacksquare$

#### Decoding Logit Masking vs. True Verification

It is vital to distinguish between two mechanisms often conflated in literature:

1. **Local Logit Masking (Carrier Projection):** Setting non-carrier token logits to $-\infty$ prior to softmax:
   $$(P_{\text{mask}} z)_k = \begin{cases} z_k & \text{if token } k \in \mathcal{V}_{\text{allowed}} \\ -\infty & \text{otherwise} \end{cases}$$
   This acts as a projection on token syntax, ensuring the emitted string belongs to the regular grammar $\mathcal{V}_{\text{allowed}}^*$.
2. **Host-Side Oracle Verification:** Logit masking enforces syntactic support constraints, but provides no assurance of semantic truth. A model with constrained decoding can emit syntactically valid falsehoods. True governance requires host-side recomputation of derivation steps, where producer claims are verified by independent replay.

### 3.2 Boundary Obstruction Cochains and the $L_1$ Defect Norm

We model reasoning state verification in analogy with algebraic topology and simplicial cochain complexes. Let $G = (V, E)$ be a finite relational graph representing entities and relations.

```
       C_1 (1-Chains: Relations/Cuts)  --------\partial_1------->  C_0 (0-Chains: Vertices/Marks)
                     |                                                           |
                     |  Stokes Nilpotence: \partial_0 \circ \partial_1 = 0       |
                     v                                                           v
       C^1 (1-Cochains: Edge Defects)  <-------d_0 (Coboundary)---  C^0 (0-Cochains: Potentials)
```

Let $Q_C = \{q_1, q_2, \dots, q_m\}$ be a finite set of declared verification obligations for context $C$. For a candidate presentation $x$, the host evaluation map is:
$$\operatorname{check}_C : Q_C \times X_C \to \{\operatorname{Pass}\} \cup \{\operatorname{Fail}(w) : w \in \mathcal{W}\} \cup \{\operatorname{Unknown}(r) : r \in \mathcal{R}\}$$

The **Defect Register** (primary obstruction cochain) $\Phi_1(x)$ is the formal sum of witnessed failures:
$$\Phi_1(x) = \sum_{i : \operatorname{check}_C(q_i, x) = \operatorname{Fail}(w_i)} w_i \cdot q_i^*$$
where $q_i^*$ is the dual basis element corresponding to obligation $q_i$, and $w_i \in \mathbb{N}_{\ge 1}$ is the integer defect weight.

We define the **$L_1$ Defect Norm** as the sum of defect magnitudes:
$$\|\Phi_1(x)\|_{L_1} = \sum_{i=1}^m |w_i| \cdot \mathbf{1}[\operatorname{check}_C(q_i, x) = \operatorname{Fail}(w_i)]$$

#### Contrast: $L_1$ Discrete Metric vs. $L_2$ Continuous Loss

- **$L_2$ Loss Geometry ($\sqrt{\sum e_i^2}$):** In an $L_2$ metric space, error coordinates are coupled via spherical level sets. An increase in error on obligation $q_1$ from $0$ to $\epsilon$ can be compensated by a small decrease on obligation $q_2$, maintaining an equal or lower norm. This geometric property enables cancellation laundering.
- **$L_1$ Defect Geometry ($\sum |d_i|$):** In the discrete $L_1$ metric space, error coordinates are strictly orthogonal and separable. The level sets are cross-polytopes (hyper-octahedra). A defect on obligation $q_1$ contributes an independent, non-zero integer mass $|w_1| \ge 1$. It cannot be mitigated, cancelled, or hidden by progress on $q_2$.

### 3.3 Strict Monotonic Descent Requirement

Every valid deductive transition $\tau : s_t \to s_{t+1}$ evaluated by the governor must satisfy the following criteria:

1. **Weak Descent:**
   $$\|\Phi_1(s_{t+1})\|_{L_1} \le \|\Phi_1(s_t)\|_{L_1}$$
2. **Defect-Targeted Descent:** When a step purports to resolve a specific defect $q_{\text{target}} \in \operatorname{supp}(\Phi_1(s_t))$, the step must achieve strict decrease on that defect:
   $$\operatorname{check}_C(q_{\text{target}}, s_{t+1}) = \operatorname{Pass}$$
   yielding $\|\Phi_1(s_{t+1})\|_{L_1} < \|\Phi_1(s_t)\|_{L_1}$.
3. **Invariance of Protected Boundary Conditions (No Defect Leakage):**
   $$\operatorname{supp}(\Phi_1(s_{t+1})) \subseteq \operatorname{supp}(\Phi_1(s_t)) \setminus \{q_{\text{target}}\}$$
   No obligation that previously evaluated to $\operatorname{Pass}$ may transition to $\operatorname{Fail}$. If resolving $q_{\text{target}}$ introduces a new defect $q_{\text{new}}$, the transition violates the Pareto boundary condition and is immediately refused.
4. **Idempotent Stationary Transitions:** Steps that do not target defect resolution (such as structural equivalence adjustments modulo $\operatorname{Aut}$) must maintain exact invariant equality:
   $$\|\Phi_1(s_{t+1})\|_{L_1} = \|\Phi_1(s_t)\|_{L_1} \quad \text{and} \quad \operatorname{supp}(\Phi_1(s_{t+1})) = \operatorname{supp}(\Phi_1(s_t))$$

### 3.4 The Domain-of-Quantification Rule

A primary vector for subtle reasoning corruption in language models is ungrounded exhaustive quantification over all domain elements (claiming *"for all elements $x$, property $P(x)$ holds"* by checking only a selective, hallucinated subset of elements).

To ensure formal soundness, the governor enforces the **Domain-of-Quantification Rule**:
> **Domain-of-Quantification Rule:** *The governor must never evaluate an all-quantified ($\forall$) condition over a domain supplied or filtered by the claimant LLM. The governor must independently construct the domain of quantification directly from its verified relational store $\mathcal{R}_{\text{active}}$ and execute exhaustive bounded iteration over every member. Candidate domain lists provided in model output envelopes are admitted only as unverified advisory proposals and are discarded during host recomputation.*

---

## 4. Prompt Harness & State Machine Schema

### 4.1 State Machine Formal Schema

The external Symbol Game Governor operates as a discrete transition system:
$$\mathcal{M} = (\mathcal{S}, \Sigma_{\text{moves}}, \to, \mathcal{S}_0, \mathcal{S}_{\text{accept}}, \mathcal{S}_{\text{refuse}})$$

#### The 5-Tuple State Representation

A state $S \in \mathcal{S}$ is defined as a 5-tuple:
$$S = (\mathcal{C}, \mathcal{R}_{\text{active}}, \mathcal{D}_{\text{register}}, \mathcal{H}_{\text{trace}}, \mathcal{I}_{\text{invariants}})$$

1. **Context Specification $\mathcal{C}$:**
   - `carrier_symbols`: A finite set of admitted symbol tokens $V_C = \{s_1, \dots, s_n\}$, each bound to an exact Unicode codepoint (e.g., `U+0061` for `a`).
   - `carrier_digest`: SHA-256 digest of the canonical carrier bytes. When the host pins and compares it across turns, a mismatch detects carrier drift; the digest alone does not make producer-supplied state immutable.
   - `relation_signatures`: Declared predicate arities and typed domains (e.g., $\operatorname{edge} \subseteq V_C \times V_C$).
   - `licensed_rules`: Finite set of rewrite and inference rules $\mathcal{T} = \{r_1, \dots, r_k\}$.
2. **Active Relations $\mathcal{R}_{\text{active}}$:**
   - The set of currently active, verified ground relational tuples (e.g., $\{\operatorname{edge}(a, b), \operatorname{edge}(b, c)\}$).
3. **Defect Register $\mathcal{D}_{\text{register}}$:**
   - A mapping from declared obligations to their three-valued verification status:
     $$\mathcal{D}_{\text{register}} : Q_C \to \{\operatorname{Pass}\} \cup \{\operatorname{Fail}(w)\} \cup \{\operatorname{Unknown}(r)\}$$
   - Encodes the primary obstruction cochain $\Phi_1$.
4. **Derivation History $\mathcal{H}_{\text{trace}}$ (Proof-Relevant DDA Ledger):**
   - An append-only, content-addressed sequence of execution steps:
     $$e_t = \langle \operatorname{step\_id}, \operatorname{parent\_id}, \operatorname{move\_type}, \operatorname{rule\_id}, \operatorname{redex\_pos}, \operatorname{payload}, \Delta \Phi_1, \operatorname{step\_digest} \rangle$$
   - Keyed by exact redex position $(p, \rho)$ rather than rule name $\rho$ alone, ensuring total determinism.
5. **Protected Invariants $\mathcal{I}_{\text{invariants}}$:**
   - Closed set of integrity predicates that must hold globally across all transitions (e.g., irreflexivity: $\forall x, \neg \operatorname{edge}(x, x)$; acyclicity; arity bounds).

### 4.2 Vocabulary of Admissible Moves

Transitions in the state machine are restricted to a closed alphabet of four core operations:

| Move | Formal Signature | Preconditions | State Transformation | Post-Condition Check |
|---|---|---|---|---|
| **`ASSERT`** | $\operatorname{Assert}(p, \text{evidence\_id})$ | $p$ is well-formed over $V_C$; $\text{evidence\_id}$ resolves in trusted premise store. | $\mathcal{R}_{\text{active}} \gets \mathcal{R}_{\text{active}} \cup \{p\}$ | Verify no invariant in $\mathcal{I}$ is broken; recompute $\mathcal{D}_{\text{register}}$. |
| **`CUT`** | $\operatorname{Cut}(r, p, q_{\text{target}})$ | Rule $r \in \mathcal{T}$ matches redex at position $p$ in $\mathcal{R}_{\text{active}}$; $q_{\text{target}} \in \operatorname{supp}(\Phi_1)$. | $\mathcal{R}_{\text{active}} \gets (\mathcal{R}_{\text{active}} \setminus \operatorname{redex}) \cup \operatorname{apply}(r, \operatorname{redex})$ | Strict monotonic descent: $\|\Phi_1(S_{t+1})\|_{L_1} < \|\Phi_1(S_t)\|_{L_1}$; zero new defects. |
| **`VERIFY`** | $\operatorname{Verify}(q_i)$ | Obligation $q_i \in Q_C$. | Host executes mechanical verification check $\operatorname{check}_C(q_i, \mathcal{R}_{\text{active}})$. | Updates $\mathcal{D}_{\text{register}}[q_i]$ with host-computed status. |
| **`RETRACT`** | $\operatorname{Retract}(\operatorname{step\_id}, \text{reason})$ | Target step exists in $\mathcal{H}_{\text{trace}}$. | Reverts state to snapshot prior to $\operatorname{step\_id}$; marks subtree as failed path. | Restores ancestor state; increments exhaustion branch counter. |

### 4.3 Structural Exhaustion and Backtracking Protocols

When a proposed reasoning branch encounters a state where no licensed rule can reduce $\|\Phi_1\|_{L_1}$ without violating an invariant, the system has reached a local dead-end. The governor manages this state through an explicit backtracking protocol:

```
                          +-------------------------------+
                          |     Active Defect Present     |
                          |      ||Phi_1||_{L1} > 0       |
                          +-------------------------------+
                                          |
                                          v
                          +-------------------------------+
                          | LLM Proposes Next Move (TAU)  |
                          +-------------------------------+
                                          |
                                          v
                          +-------------------------------+
                          | Host Verification Gate (P_S)  |
                          | - Redex Check at (p, rho)     |
                          | - Monotonic Descent Check     |
                          | - Invariant Preservation      |
                          +-------------------------------+
                                          |
                      +-------------------+-------------------+
                      | Move Valid                            | Invalid / Increase
                      v                                       v
        +---------------------------+           +---------------------------+
        | Commit Step to H_trace    |           | Refuse Move (FW-REPLAY)   |
        | State Advances s_t->s_t+1 |           | Retract to Parent State   |
        +---------------------------+           +---------------------------+
                      |                                       |
                      v                                       v
        +---------------------------+           +---------------------------+
        | Is ||Phi_1||_{L1} == 0 ?  |           | Are Candidates Remaining? |
        +---------------------------+           +---------------------------+
               |             |                                |             |
           Yes |          No |                            Yes |          No |
               v             v                                v             v
        +-------------+ +-----------+                  +-------------+ +-------------+
        | State       | | Continue  |                  | Try Next    | | Issue R1    |
        | ACCEPTED    | | Deduction |                  | Candidate   | | Exhaustion  |
        +-------------+ +-----------+                  | Branch      | | Certificate |
                                                       +-------------+ +-------------+
                                                                              |
                                                                              v
                                                                       +-------------+
                                                                       | R2 License  |
                                                                       | Gate        |
                                                                       +-------------+
```

#### Priority Law: Rule 1 (Repair) vs. Rule 2 (Extension)

The governor enforces strict operational priority between same-context repair and context enlargement:

- **Rule 1 (R1 - Same-Context Repair):** The governor requires all reasoning attempts to resolve active defects within the declared context $\mathcal{C}$ using licensed repair rules.
- **Rule 2 (R2 - Context Augmentation):** Context enlargement (adding carrier elements, attaching higher simplex cells $\Delta^k$, or introducing external axioms) is prohibited until an **R1 Structural Exhaustion Certificate** is produced.
- **Priority Law 3 ("Failure to find a repair is not exhaustion"):** The model cannot request context extension solely because its search heuristic failed. An R1 structural exhaustion certificate requires explicit host-recomputed verification that every path in the forward reachability graph $\operatorname{Reach}_C(S_0)$ terminates in a dead-end.

### 4.4 Concrete Prompt Harness & JSON Schema ($TAU_SG_V1$)

To operate an LLM under this governor, the interaction harness provides five explicit surfaces on every turn, and constrains the output using JSON Schema:

#### Interaction Turn Prompt Structure

```markdown
[SYSTEM: GOVERNOR CONTRACT]
AuthorityEffect: None.
Role: Relational Transition Proposer.
Output Format: Strict JSON conforming to Schema $TAU_SG_V1.
Verification: The host oracle recomputes every redex application. Unbacked claims are refused.

[K: CARRIER SPECIFICATION]
CarrierID: C_FINITE_TRIANGLE_01
CarrierDigest: SHA256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
Members: [
  {"symbol": "a", "codepoint": "U+0061"},
  {"symbol": "b", "codepoint": "U+0062"},
  {"symbol": "c", "codepoint": "U+0063"}
]

[ACTIVE RELATIONAL STATE]
Current State ID: step_003
Verified Relations: [
  {"id": "r1", "pred": "edge", "args": ["a", "b"]},
  {"id": "r2", "pred": "edge", "args": ["b", "c"]}
]

[DEFECT REGISTER]
Active Defects (Norm = 1): [
  {
    "obligation_id": "q_transitive_closure",
    "status": "Fail",
    "witness": "missing_edge(a, c)",
    "target_defect_id": "defect_001",
    "weight": 1
  }
]

[ALLOWED MOVES]
1. CUT: rule_transitive_cut(edge(X, Y), edge(Y, Z)) -> edge(X, Z)
2. RETRACT: step_id
```

#### JSON Output Schema ($TAU_SG_V1$)

```json
{
  "$schema": "http://json-schema.org/draft-07/schema#",
  "title": "TauSymbolGameMoveProposal_V1",
  "type": "object",
  "required": [
    "step_id",
    "parent_step_id",
    "move_type",
    "move_parameters",
    "expected_defect_delta"
  ],
  "additionalProperties": false,
  "properties": {
    "step_id": {
      "type": "string",
      "pattern": "^step_[0-9]{3,6}$"
    },
    "parent_step_id": {
      "type": "string",
      "pattern": "^step_[0-9]{3,6}$"
    },
    "move_type": {
      "type": "string",
      "enum": ["ASSERT", "CUT", "VERIFY", "RETRACT"]
    },
    "move_parameters": {
      "type": "object",
      "required": ["rule_id", "redex_position", "input_relation_ids", "produced_relation"],
      "additionalProperties": false,
      "properties": {
        "rule_id": {"type": "string"},
        "redex_position": {
          "type": "integer",
          "minimum": 0,
          "description": "Exact 0-indexed position of matching redex to guarantee deterministic application."
        },
        "input_relation_ids": {
          "type": "array",
          "items": {"type": "string"}
        },
        "produced_relation": {
          "type": "object",
          "required": ["pred", "args"],
          "additionalProperties": false,
          "properties": {
            "pred": {"type": "string"},
            "args": {
              "type": "array",
              "items": {"type": "string"}
            }
          }
        }
      }
    },
    "expected_defect_delta": {
      "type": "object",
      "required": ["target_defect_id", "projected_norm"],
      "additionalProperties": false,
      "properties": {
        "target_defect_id": {"type": "string"},
        "projected_norm": {
          "type": "integer",
          "minimum": 0
        }
      }
    }
  }
}
```

### 4.5 The Seven-Code Refusal Taxonomy

When a proposed step fails verification, the governor emits a typed refusal record. The refusal taxonomy is partitioned by host enforcement capability:

| Code | Name | Enforcement Stage | Trigger Condition | Host Action |
|---|---|---|---|---|
| `FW-CARRIER` | Carrier Violation | DECODE / PARSE | Emitted token contains a symbol outside pinned carrier $V_C$. | Logit mask at decode; parse-time rejection if bypass occurs. |
| `FW-OP` | Illegal Operation | PARSE | Move verb not in closed vocabulary (`ASSERT`, `CUT`, `VERIFY`, `RETRACT`). | JSON Schema rejection. |
| `FW-MOVE` | Invalid Redex | REPLAY | Proposed rule $r$ does not match redex at position $p$. | Host returns mismatch report; proposal discarded. |
| `FW-SCOPE` | Scope Breach | REPLAY | All-quantifier ($\forall$) evaluated over unverified or model-filtered domain. | Host enforces Domain-of-Quantification Rule; replaces with full carrier. |
| `FW-CHAIN` | Non-Monotonic Step | REPLAY | Transition yields $\|\Phi_1(S_{t+1})\|_{L_1} > \|\Phi_1(S_t)\|_{L_1}$ or introduces new defect. | Refuses transition; protects boundary invariant. |
| `FW-REPLAY` | Replay Divergence | REPLAY | Host recomputation of rule output does not match producer's claimed `produced_relation`. | Producer output discarded; divergence logged in audit trace. |
| `FW-LEAD` | Uncertified Exhaustion | REPLAY | Producer attempts context enlargement (Rule 2) without verified R1 exhaustion certificate. | Halts execution; demands explicit branch enumeration or retraction. |

---

## 5. Efficacy & Theoretical Limits

### 5.1 Expressivity and Auditability Gains

Operating an LLM under the $L_1$ Symbol Game Governor provides distinct architectural properties:

1. **Deterministic Linear-Time Replay:** By keying derivation steps by exact redex location $(p, \rho)$, host verification is a total deterministic function executing in linear time $\mathcal{O}(|l| + |s|)$ relative to term size.
2. **Unsigned Aggregation of Declared Residuals:** Because the defect register uses the $L_1$ norm ($\sum |w_i|$), opposite residual coordinates contribute positively to the current total rather than canceling by sign. The implemented CUT rule constrains only total non-increase; it does not require every coordinate to decrease, and it does not identify arbitrary logical contradiction.
3. **Content-Addressed Audit Trails:** The prototype records supported trace nodes as SHA-256 content addresses over canonical node data and ordered parents and verifies parent closure, hashes, edge projection, and acyclicity. This detects trace tampering inside the declared format; it is neither a digital signature nor evidence of semantic truth.

### 5.2 Fundamental Theoretical Limits

While the $L_1$ governor exposes opposite residuals in the declared finite encoding, it is bounded by strict mathematical limits:

#### 1. State Space Explosion

The host's capacity to certify Rule 1 structural exhaustion depends on traversing the forward reachability set:
$$\operatorname{Reach}_C(S_0) = \operatorname{lfp} \mathcal{X} . \left( \{S_0\} \cup \{\operatorname{apply}(r, s) : s \in \mathcal{X}, r \in \mathcal{T}\} \right)$$

For a relational system with $N$ carrier symbols, relations of arity $k$, and rule branching factor $b$, the worst-case size of $\operatorname{Reach}_C(S_0)$ scales exponentially with search depth $d$:
$$|\operatorname{Reach}_C(S_0)| \in \mathcal{O}(b^d)$$

When resource budgets impose a depth limit $d_{\max}$, the governor can only compute bounded reachability $\operatorname{Reach}_C^{\le d_{\max}}(S_0)$. Failing to find a solution within a depth-bounded search does not establish structural exhaustion.

#### 2. Undecidability of Semantic Reflection and Conservativity

When extending the Symbol Game from finite propositional relations to first-order relational structures with function symbols or unbounded context expansion (Rule 2):

- **Semantic Reflection (Conservativity):** Deciding whether a theory extension $C \subset C'$ is conservative ($C' \vdash \phi \iff C \vdash \phi$ for all $\phi \in \mathcal{L}_C$) is undecidable in general first-order logic (Rice's Theorem / Tarski's Undefinability).
- **Knuth-Bendix Non-Termination:** Attempting to complete a set of relational rewrite rules via Knuth-Bendix completion to obtain a convergent rewrite system can diverge into an infinite sequence of critical pairs.
- **Word Problem:** By the Novikov-Boone theorem, the word problem for finitely presented semigroups and groups is undecidable; verifying whether two relational expressions reduce to an identical normal form is non-computable in the general infinite case.

#### 3. The Semantic Grounding Boundary

The Symbol Game Governor is an internal deductive consistency verifier over declared symbolic presentations. It has no autonomous access to empirical reality:

- **Syntax vs. Grounding:** The governor verifies that `edge(a, b)` and `edge(b, c)` yield `edge(a, c)` according to rule $r_{\text{trans}}$. It cannot verify whether entity $a$ in the physical world bears relation `edge` to entity $b$.
- **Premise Dependence:** If false or contradictory premises are injected into the root state with status `declared`, the governor will faithfully preserve and propagate the errors through valid deduction steps. The governor ensures deductive validity ($\Gamma \vdash \psi$), not empirical truth.

#### 4. Locally-Masked Decoding Distortion

Applying step-wise grammar-constrained decoding (masking invalid token logits to $-\infty$ at each generation step) does **not** sample from the true conditional distribution $P(\text{string} \mid \text{string} \in \mathcal{L})$:

- Local logit masking eliminates dead-end paths only after the token prefix has already committed to them, transferring probability mass onto surviving siblings.
- This creates a systematic sampling distortion, over-weighting prefixes that happen to have large volumes of invalid continuation mass.
- While the emitted output is guaranteed to be syntactically well-formed, its distribution is skewed away from the base model's unconstrained conditional distribution.

---

## 6. Claim Hygiene Ledger

The following four-point summary defines the formal claim boundary for this architectural blueprint, in compliance with the Claim Hygiene Rule:

### 1. What this architecture supports:

- It supports a formal mathematical model demonstrating how continuous softmax attention over $L_2$ probability simplices permits convex combinations of contradictory latent vectors, producing cancellation laundering.
- It supports the formal specification of an external discrete projection governor $\mathcal{P}_S$ with verified idempotence ($\mathcal{P}_S^2 = \mathcal{P}_S$) on admitted relational presentations.
- It supports an algebraic cochain defect formulation $\Phi_1$ and $L_1$ defect norm $\|\Phi_1\|_{L_1}$ whose implemented CUT checks enforce monotonic defect non-increase on the declared finite edge surface.
- It supports a concrete 5-tuple state machine schema, a 4-move closed vocabulary (`ASSERT`, `CUT`, `VERIFY`, `RETRACT`), and a host-recomputed verification protocol that eliminates reliance on producer self-attestation.

### 2. What this architecture does not support:

- It does not support any claim that prompt wording alone can alter the internal continuous attention mechanisms or weight matrices of neural language models.
- It does not support any claim that grammar-constrained decoding ensures empirical truth, physical validity, or semantic grounding.
- It does not support a general decision procedure for the termination or confluence of arbitrary relational rewrite systems, which remains undecidable in the general case.
- It does not support any claim of physical quantum chromodynamics or continuum field limits from discrete combinatorial complexes.

### 3. The narrowest defensible claim:

Within the implemented finite edge-difference model, host recomputation, declared-carrier checks, monotonic $L_1$ defect-norm checks, and redex-keyed replay refuse unsupported moves and expose nonzero coboundary residuals. This is a syntactic consistency result for the declared model, not a general detector of logical contradiction or semantic truth.

### 4. The next test needed:

An executable Python prototype implementing the arity rewrite engine, the $L_1$ governor, and a cycle-consistency benchmark demonstrating the positive rejection of an $L_2$ cancellation error under pytest with $\ge 90\%$ statement and branch coverage.

---

## 7. Document Provenance & Citations

- **Sealed Derivation Reference:** Tag `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17).
- **Core Repository Sources:**
  - `coda_all_universe/1_the_tower/3_observer_and_symbol_game/06_observer_treatise.md`
  - `coda_all_universe/1_the_tower/3_observer_and_symbol_game/07_symbol_game_fermion_sign.md`
  - `_ooutwire/symbol_game_review_20260901_run_o_5_ultracoda/theory_research_20260901/01_fields/LLM_attention_and_parsing.md`
  - `_ooutwire/symbol_game_review_20260901_run_o_5_ultracoda/theory_research_20260901/01_fields/OE_symbol_game_engine.md`
  - `_ooutwire/symbol_game_review_20260901_run_o_5_ultracoda/symgam_full_review_run_o_5_ultracode.md`
- **External Literature:**
  - Elhage, N., et al. (2021). *A Mathematical Framework for Transformer Circuits*. Anthropic Research.
  - Huet, G. (1980). *Confluent Reductions: Abstract Properties and Applications to Term Rewriting Systems*. Journal of the ACM, 27(4), 797-821.
  - Knuth, D. E., & Bendix, P. B. (1970). *Simple Word Problems in Algebraic Systems*. Computational Problems in Abstract Algebra, 263-297.
  - Newman, M. H. A. (1942). *On Theories with a Combinatorial Definition of "Equivalence"*. Annals of Mathematics, 43(2), 223-243.
  - Vaswani, A., et al. (2017). *Attention Is All You Need*. Advances in Neural Information Processing Systems, 30.
  - Willard, B. T., & Louf, R. (2023). *Efficient Guided Generation for Large Language Models*. arXiv:2307.09702.

<!-- source: v3_l1_oracle_governor/how_to_play.md -->

# How to Play the Symbol Game (v3 — L1 Oracle Governor, 2026-09)

**AuthorityEffect:** None  
**Audience:** a human who will drive an untrusted model as a *proposer* against an external discrete host  
**Theory pointer:** tower blueprint `CODA-TOWER-M3-R3-SG-L1-BLUEPRINT` plus `07_symbol_game_fermion_sign.md`  
**Machine source (not this file):** `3_symbol_game_l1_oracle_blueprint.md` in this folder  
**Live governor code in this recovery tree:** **not shipped.** `core_engine_README.md` names `l1_symbol_game_governor.py`; that file is absent from the tower ingest.

This is a player guide. It is not a proof, not a certificate, and not Core authority. A finished run is a host-replayed trace plus typed refusals. Treat a completed run as a proof and you have already lost the game.

Do not merge this file with v1 (`lp<…>` packets) or v2 (SPK-002 YAML stages). They disagree on the board.

---

## 0. What this version is

v3 is the **dual-space** game:

- The language model is a continuous heuristic proposer. It emits structured *moves*. It has zero verification authority. A producer field `"verified": true` is testimony, not a certificate.
- The host is a discrete oracle governor. It owns the carrier, the active relations, the defect register, and the append-only trace. It recomputes every admitted step.

The failure mode this version is built to stop is **cancellation laundering**: fluent token sequences that hide a discrete contradiction by blending opposing latent vectors (or by averaging a local logical error into a low sequence loss). The host does not “fix attention.” Prompt text cannot collapse softmax to a Kronecker delta over finite real logits. Play as if that corollary is load-bearing.

Useful design rule, quoted as a play constraint:

> An unpriced rewrite is a smuggled axiom.

---

## 1. Three disagreements with v1 and v2 (required)

| Knob | v1 (LP-forcing) | v2 (packet iteration) | v3 (this file) |
|---|---|---|---|
| Public board | One ad-hoc `lp<…>` packet plus local/global check | Five public YAML stages (SPK-002); eight stages internal | Dual-space state machine. Moves: `ASSERT`, `CUT`, `VERIFY`, `RETRACT` |
| Theory-spine pointer | `symbol_game_math_spine.md` (historical) | Paper 043 | Tower blueprint `CODA-TOWER-M3-R3-SG-L1-BLUEPRINT` and the fermion-sign S(N) governor note |
| What runs | Dump cargo `engine/products/symbol_game` (do not claim live) | dest crate `core_symbol_game` | Specified host governor. Named Python **not in this ingest** |
| Defect | Zero duality gap over Q | Packet-iteration terminals (Certificate, Refusal, Repair, OracleNeeded, Continue) | Integer $L_1$ defect cochain $\|\Phi_1\|_{L_1}$; weak/strict descent; no new defects |

If a document still says “type `lp<max<3x+2y>…>`” it is v1. If it says “emit one YAML artifact per SPK-002 stage” it is v2. If it says “propose `ASSERT`/`CUT`/`VERIFY` against a host that owns $\Phi_1$” it is this file.

---

## 2. Roles (who may do what)

| Role | May | May not |
|---|---|---|
| You / the model | Propose a JSON envelope (`$TAU_SG_V1`) naming a move, a redex key `(position, rule_id)`, and an *expected* defect delta | Upgrade evidence; mint Certificate; supply the domain of a $\forall$ that the host will trust; edit the carrier after it is pinned |
| Host governor $\mathcal{P}_S$ | Parse, refuse, replay the redex, recompute $\Phi_1$, commit to the content-addressed trace, or retract | Treat producer self-assessment as verification; mask logits and call that a proof |
| Blueprint | Specify the dual-space contract | Ship the missing `l1_symbol_game_governor.py` |
| Fermion-sign note | Name $ARA$/$ARB$ holonomy on a **finite game graph** as a decidable $\mathbb{Z}_2$ property | Claim neural nets possess spacetime spinors |

Logit masking (setting non-carrier tokens to $-\infty$) is **syntax**. Host replay is **verification**. Do not conflate them.

---

## 3. The board: a 5-tuple state

A playable state is

$$S = (\mathcal{C},\; \mathcal{R}_{\mathrm{active}},\; \mathcal{D}_{\mathrm{register}},\; \mathcal{H}_{\mathrm{trace}},\; \mathcal{I}_{\mathrm{invariants}})$$

1. **Context $\mathcal{C}$.** Finite carrier, each symbol pinned to a Unicode codepoint; SHA-256 of canonical carrier bytes; declared relation signatures; finite licensed rule set $\mathcal{T}$.
2. **Active relations $\mathcal{R}_{\mathrm{active}}$.** Ground tuples the host has already admitted (example: $\{\mathrm{edge}(a,b),\mathrm{edge}(b,c)\}$).
3. **Defect register $\mathcal{D}_{\mathrm{register}}$.** Each declared obligation is `Pass`, `Fail(w)`, or `Unknown(r)`. This *is* the obstruction cochain $\Phi_1$.
4. **Trace $\mathcal{H}_{\mathrm{trace}}$.** Append-only, content-addressed steps keyed by redex position $(p,\rho)$, not by rule name alone.
5. **Invariants $\mathcal{I}$.** Global predicates (example: irreflexivity $\forall x,\neg\mathrm{edge}(x,x)$) that a legal move may not break.

The $L_1$ defect norm is the sum of integer fail-weights. Progress on obligation $q_2$ **cannot** cancel a fail on $q_1$. That is the whole point relative to $L_2$ sequence loss.

---

## 4. How you move

Every turn the model emits one JSON object conforming to `$TAU_SG_V1`. The host ignores prose outside that object.

| Move | You are asking the host to | Host will refuse unless |
|---|---|---|
| `ASSERT` | Admit a well-formed ground atom over the pinned carrier | The atom is well-typed, evidence_id resolves in the *host* premise store, and no invariant breaks |
| `CUT` | Apply licensed rule $r$ at redex $p$ targeting defect $q$ | $r\in\mathcal{T}$, the redex actually matches at $p$, $q$ is currently in $\mathrm{supp}(\Phi_1)$, $\|\Phi_1\|$ **strictly decreases**, and no new defect appears |
| `VERIFY` | Recompute obligation $q_i$ | $q_i$ is in the declared obligation set. The host iterates the domain from **its** store, not from your candidate list |
| `RETRACT` | Roll back to the snapshot before `step_id` | That step exists. The subtree is marked failed. Exhaustion counters increment |

**Domain-of-quantification rule.** If you write “for all $x$, $P(x)$”, the host must **not** quantify over a domain you supplied. It rebuilds the domain from $\mathcal{R}_{\mathrm{active}}$ and checks every member. Your domain list is advisory and discarded.

**Priority law (R1 before R2).** Same-context repair is mandatory while $\|\Phi_1\|_{L_1}>0$. Context enlargement (new carrier points, extra axioms, higher simplices) is prohibited until the host itself certifies **R1 structural exhaustion**: every path in the forward reachability graph is a dead end. “The model got stuck” is not exhaustion.

---

## 5. A first turn (shape, not a live binary)

Pin a carrier. Example from the blueprint (digest shown is a placeholder empty-hash in the source; the host must recompute the real digest of *your* canonical bytes):

```text
[K: CARRIER]
Members:
  - {symbol: a, codepoint: U+0061}
  - {symbol: b, codepoint: U+0062}
  - {symbol: c, codepoint: U+0063}
```

Then propose a move, not an essay:

```json
{
  "schema": "TAU_SG_V1",
  "move_type": "ASSERT",
  "redex_key": {"position": "e0", "rule_id": "premise"},
  "payload": {"atom": "edge(a,b)"},
  "expected_delta_phi": 0
}
```

The host:

1. Parses. Unknown fields and duplicate keys are refusals.
2. Replays the atom against $\mathcal{C}$ and $\mathcal{I}$.
3. Recomputes $\Phi_1$. Your `expected_delta_phi` is a claim, not an update.
4. Either commits a traced step or emits a typed refusal (`FW-MOVE`, `FW-CARRIER`, `FW-REPLAY`, …) and, if needed, `RETRACT`.

You do not “win” when the model sounds sure. You stop when the host reports $\|\Phi_1\|_{L_1}=0$ (accepted presentation) or issues an R1 exhaustion certificate (no licensed repair left). Either terminal is **host-owned**.

---

## 6. What “fermionic” means at this table

The fermion-sign note identifies $ARA$ (reflexive loop, holonomy $+1$) with a bosonic *mnemonic* and $ARB$ (irreflexive cut, holonomy $-1$) with a fermionic *mnemonic*, and says that on a **finite game graph** the product of edge signs around a cycle is computable.

Play with the note’s own hygiene, not with physics slogans:

- Supported: per-defect $L_1$ accounting so a $-1$ and a $+1$ cannot silently cancel.
- Not supported: “the network has spin.”
- Narrowest playable claim: hide cancellation and the host will not admit the step.

The counterparty stress-test in `sources/tower_3_07/` is in force: evocative labels are not a QFT.

---

## 7. Non-claims

- This guide does not collapse softmax. Corollary 2.1.1 of the blueprint is the opposite.
- This guide does not ship `l1_symbol_game_governor.py`.
- YAML SPK-002 stages are v2, not this board.
- `lp<…>` packets are v1, not this board.
- Alphabet cardinality is not live MSS-0 law.
- A completed Symbol Game run is not a proof.
- dest Paper 032 / PO-032 is not this version’s spine pointer. Paper 043 remains v2’s spine pointer, not v3’s.
- AuthorityEffect remains None.

<!-- source: v3_l1_oracle_governor/sources.md -->

# Sources walked for v3 how-to-play (2026-09 L1 oracle governor)

Law: tower ingest plan; `DOCS_CONSOLIDATION_LAW.md` Family 7 for v1/v2. This version is a **new** play apparatus. Do not merge with v1 or v2.

AuthorityEffect: None. Provenance only. A completed run is not a proof.

## Primary source (copied beside this guide; not `how_to_play.md`)

- `3_symbol_game_l1_oracle_blueprint.md` — tower `3_07_sn_arity_and_symmetry/3_symbol_game_l1_oracle_blueprint.md` (document id `CODA-TOWER-M3-R3-SG-L1-BLUEPRINT`, 2026-09-04). Writer-create `how_to_play.md` is a player guide over this contract. Do not rename the blueprint to `how_to_play.md`.

## Load-bearing premises (historical sources, not this folder)

- `1_historical_documents/sources/tower_3_07/1_sn_arity_and_distinction_taxonomy.md` — S(n) prior to physics.
- `1_historical_documents/sources/tower_3_07/2_counterparty_adversarial_stress_test.md` — invalidation boundary for the L1-governor claim and for fermionic/bosonic mnemonics.
- `1_historical_documents/sources/tower_3_02/07_symbol_game_fermion_sign.md` — S(N) as L1 governor; claim hygiene forbids ANN-as-spinor physics.
- dest `_images/10_symbol_game_llm_governor.svg` — dual-space schematic.

## Host-prompt overlay (v2 folder; hash-distinct from the dump typo)

- `2_how_to_play/v2_modern_2026-09_packet_iteration/symgam_new_instructions.md` (tower spelling, 16,691 bytes, SHA-256 `03b7bc127f75aabbb7df94472a93600fbb8a72d64b39298e5cfc420db7e913f7`).
- dest dump file `symgam_new_intructions.md` (16,244 bytes, SHA-256 `680da54b6a39d3dd271d9ce5d98a07ce990d2a85aa28ebcfb178f1ea8f3cf68e`) is **not** this file. Keep both.

## Named and missing

- `core_engine_README.md` names `l1_symbol_game_governor.py`. That module is **not in this ingest**. v3 specifies the governor; it does not ship the Python.

## Disagreement with v1 and v2 (required)

See `2_how_to_play/README.md`. v3 is dual-space ASSERT/CUT/VERIFY (plus RETRACT) under `‖Φ₁‖_{L1}` descent, not an `lp<…>` packet and not SPK-002 five-stage YAML.
