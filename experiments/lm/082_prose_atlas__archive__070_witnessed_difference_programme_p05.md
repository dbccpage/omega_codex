# prose bundle for atlas/archive/070_witnessed_difference_programme

Part 5. Unique sources: 72.

## `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/090_mutation_recovery_and_scope.ipynb`

- original: `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/090_mutation_recovery_and_scope.ipynb`
- sha256: `99b5f851105c131c21ad82fc86464344c62bb0d7c91e965f4e138a03b887f110`
- words: 809

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "6ef5ecd2bc54",
   "metadata": {},
   "source": [
    "# 09. Mutation recovery, evidence composition, and terminal scope\n",
    "\n",
    "**Level:** Deep expert\n",
    "\n",
    "**Prerequisites:** All earlier lessons; familiarity with test oracles and content hashes.\n",
    "\n",
    "**Canonical claim anchors:** `WDP-CH00-N03`, `WDP-CH20-N01`, `WDP-CH22-C01`\n",
    "\n",
    "## Learning objectives\n",
    "\n",
    "- explain copy-on-write mutation testing and pristine-source recovery\n",
    "- distinguish a killed mutant from proof of general correctness\n",
    "- compose Python, notebook, Lean, and prose evidence without collapsing them\n",
    "\n",
    "Work top-to-bottom. Predict each worked result before executing it, then use\n",
    "the exercise to test whether you can separate the finite result from its scope\n",
    "boundary.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "a41b7983b4f6",
   "metadata": {},
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "\n",
    "start = Path.cwd().resolve()\n",
    "root = next((candidate for candidate in (start, *start.parents)\n",
    "             if (candidate / 'pyproject.toml').is_file()\n",
    "             and (candidate / 'code' / 'witnessed_difference').is_dir()), None)\n",
    "if root is None:\n",
    "    raise RuntimeError('could not locate the self-contained paper package')\n",
    "sys.path.insert(0, str(root / 'code'))\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "701fe9cdccb8",
   "metadata": {},
   "source": [
    "## Idea: attack the finite contract, then restore custody\n",
    "\n",
    "The package's mutation gate copies a source tree into scratch space, applies one\n",
    "named textual change, imports from that mutant copy, and runs the contract tests\n",
    "expected to fail. After every mutant it removes scratch state and verifies\n",
    "that the pristine source-tree digest is unchanged. A killed mutant demonstrates\n",
    "that a particular injected defect was detected by particular tests.\n",
    "\n",
    "It does **not** prove absence of all defects. Mutation evidence, branch\n",
    "coverage, notebook replay, Lean elaboration, and prose review answer different\n",
    "questions and must remain separately reported.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "cf81c2efecf4",
   "metadata": {},
   "source": [
    "## Visual checkpoint\n",
    "\n",
    "This lesson uses printed exact data rather than a diagram. Read each returned\n",
    "status and refusal as part of the result; do not reduce the cell to its final\n",
    "number.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "7b39521d3954",
   "metadata": {},
   "source": [
    "## Derivation\n",
    "\n",
    "Let `H(S)` be the canonical source-tree hash and `M_i` a declared copy-on-write\n",
    "mutation. The recovery invariant is `H(S_before) = H(S_after)`; the kill\n",
    "condition is a nonzero test result from the mutant import path with the expected\n",
    "contract node IDs implicated. Neither condition licenses replacing the source\n",
    "claim ledger with a single green badge.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "ac5c72523396",
   "metadata": {},
   "outputs": [],
   "source": [
    "import hashlib\n",
    "from witnessed_difference.notebook_support import display_json\n",
    "\n",
    "pristine = b'def authority_effect(): return \"None\"\\n'\n",
    "mutant = pristine.replace(b'\"None\"', b'\"Promote\"')\n",
    "restored = bytes(pristine)\n",
    "digest = lambda payload: hashlib.sha256(payload).hexdigest()\n",
    "print(display_json({\n",
    "    'copy_on_write': pristine != mutant,\n",
    "    'mutant_digest_differs': digest(pristine) != digest(mutant),\n",
    "    'pristine_recovered': digest(pristine) == digest(restored),\n",
    "    'source_digest': digest(pristine),\n",
    "}))\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "ed4529c4582a",
   "metadata": {},
   "source": [
    "## Read the result\n",
    "\n",
    "The in-memory mutant differs and the restored bytes match the pristine digest.\n",
    "This tiny cell illustrates the custody invariant only. The release mutation\n",
    "receipt is produced by `scripts/check_mutations.py`, which executes named real\n",
    "contract tests against each scratch copy.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "37e4fcf0a754",
   "metadata": {},
   "outputs": [],
   "source": [
    "evidence_layers = (\n",
    "    ('prose', 'claim meaning and scope'),\n",
    "    ('python', 'finite executable witness and refusal behavior'),\n",
    "    ('notebook', 'pedagogical replay in two working directories'),\n",
    "    ('lean', 'elaboration and axiom report for mapped declarations'),\n",
    "    ('mutation', 'sensitivity to named injected defects'),\n",
    ")\n",
    "for layer, role in evidence_layers:\n",
    "    print(f'{layer:8s} -> {role}')\n",
    "print('No layer silently promotes another.')\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "b21811a9baeb",
   "metadata": {},
   "source": [
    "## Exercise\n",
    "\n",
    "Write a review decision for this hypothetical state: 100% of the declared\n",
    "mutants were killed, notebook replay is deterministic, but one canonical claim\n",
    "is still marked `OPEN_CLAIM`. May the release receipt promote it to an\n",
    "established theorem? Give the evidence-type reason, not just yes/no.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "1da7e88f5977",
   "metadata": {
    "tags": [
     "solution"
    ]
   },
   "outputs": [],
   "source": [
    "decision = {\n",
    "    'promote_open_claim': False,\n",
    "    'reason': 'mutation and replay receipts test executable contracts; they do not discharge an open mathematical obligation',\n",
    "    'next_action': 'retain OPEN_CLAIM until evidence of the declared theorem type exists',\n",
    "    'authority_effect': 'None',\n",
    "}\n",
    "print(display_json(decision))\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "af3c172c7ce9",
   "metadata": {},
   "source": [
    "## Scope check\n",
    "\n",
    "The terminal lesson demonstrates finite custody and evidence separation.\n",
    "It does not claim flawless software, complete mathematics, publication,\n",
    "physical confirmation, or authority. **AuthorityEffect: None.**\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "42ef6ee10d47",
   "metadata": {},
   "source": [
    "## Continue the learning path\n",
    "\n",
    "- Previous: [Relative claim status and canonical receipts](080_claim_status_and_receipts.ipynb)\n",
    "- Index: [Notebook curriculum](README.md)\n",
    "- Next: terminal lesson\n"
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
   "version": "3.11"
  },
  "wdp": {
   "authority_effect": "None",
   "claim_ids": [
    "WDP-CH00-N03",
    "WDP-CH20-N01",
    "WDP-CH22-C01"
   ],
   "curriculum_index": 9,
   "level": "Deep expert",
   "receipt_claim_ids": []
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/README.md`

- original: `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/README.md`
- sha256: `d6ff056b9b936bd7078eab54b5d14cc151a6855f2423c64ccd18270bf308b68f`
- words: 414

```markdown
# Witnessed Difference notebook curriculum

This is the executable learning path for the canonical monograph. Start at
`000` and follow the numeric sequence: later lessons reuse names and distinctions
introduced earlier. The ten core lessons listed below are output-free and are executed
twice by the replay gate—once from the paper root and once from this directory.

The first notebook contains a dependency-free HTML range widget. In an
ordinary browser it is interactive; automated replay sets
`WDP_NOTEBOOK_STATIC=1` and records its deterministic static fallback. The
fallback receipt is not represented as a browser-interaction test.

| Order | Lesson | Level | First objective |
|---:|---|---|---|
| 00 | [Primitive difference and finite symmetry](000_primitive_difference.ipynb) | Novice | Compute the same/different primitive and its xor parity |
| 01 | [Cochains, exactness, and the vector obstruction](010_cochains_and_vector_obstruction.ipynb) | Novice to intermediate | Compute exact 0- and 1-coboundaries on a finite complex |
| 02 | [Retention, re-access, and witnessed difference](020_retention_and_reaccess.ipynb) | Intermediate | Construct a retained registration and content-bound witness |
| 03 | [Three observer representations and explicit bridges](030_observer_representations.ipynb) | Intermediate | Keep quotient, operational, and observer-object representations distinct |
| 04 | [From an observation attempt to a typed measurement](040_observation_to_measurement.ipynb) | Intermediate to advanced | Validate every rung of the observation ladder |
| 05 | [Witnessed duration and finite multiplicity](050_duration_and_finite_probability.ipynb) | Applied intermediate | Sum strictly positive exact duration weights |
| 06 | [Bounded history enumeration and cancellation](060_bounded_history_sums.ipynb) | Advanced | Enumerate endpoint-constrained paths under an explicit step budget |
| 07 | [Declared U(1) phases, holonomy, and gauge change](070_declared_u1_holonomy.ipynb) | Advanced | Validate unit-modulus edge phases on a finite carrier |
| 08 | [Relative claim status and canonical receipts](080_claim_status_and_receipts.ipynb) | Advanced | Route a claim through an explicit evaluator profile |
| 09 | [Mutation recovery, evidence composition, and terminal scope](090_mutation_recovery_and_scope.ipynb) | Deep expert | Explain copy-on-write mutation testing and pristine-source recovery |

The supplements have separate scope: lesson 100 is stored without outputs; lesson 110 retains recorded outputs. The ten-lesson replay receipt does not cover either supplement.

## How to study

1. Read the idea and derivation before executing the worked example.
2. Predict refusal codes as well as accepted values.
3. Attempt the exercise before opening or executing the tagged solution cell.
4. End with the scope check; it is part of the lesson, not boilerplate.

Run `uv run python scripts/execute_notebooks.py --check` from the paper root to
verify the stored two-working-directory receipt. The notebooks are finite
educational witnesses only. **AuthorityEffect: None.**

```

## `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/100_trotter_cochain_extinction.ipynb`

- original: `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/100_trotter_cochain_extinction.ipynb`
- sha256: `2c11f3b10d67f2a2272d028efbae01b0b48777802bb1beb149585c019dd7f0c4`
- words: 897

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "trotter_001",
   "metadata": {},
   "source": [
    "# 10. Trotter cochain extinction and finite spectral invariants\n",
    "\n",
    "**Level:** Advanced\n",
    "\n",
    "**Prerequisites:** Familiarity with finite Fock space CAR operators and exact rational matrices.\n",
    "\n",
    "**Canonical claim anchors:** `WDP-GATE-E`, `WDP-GATE-G`, `WDP-TROTTER-01`\n",
    "\n",
    "## Learning objectives\n",
    "\n",
    "- construct the exact rational response matrix $G^{(2)}_{4,M}$ for Trotter steps $M \\in \\{1, 2, 3, 4\\}$\n",
    "- check the zero-mode count at the stated coupling and four values of M $\\dim \\ker G = 4M - 1$\n",
    "- evaluate the symbolic closed rational forms for $\\lambda_{\\mathrm{stag}}(r, M)$ at $M=1$ and $M=2$\n",
    "- distinguish coordinate Hessian instability from a rescaled quadratic response and its separate asymptotic assumptions\n",
    "\n",
    "Work top-to-bottom. Predict each worked result before executing it, then use\n",
    "the exercise to test whether you can separate the finite result from its scope boundary.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "trotter_002",
   "metadata": {},
   "outputs": [],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "\n",
    "start = Path.cwd().resolve()\n",
    "root = next((candidate for candidate in (start, *start.parents)\n",
    "             if (candidate / 'pyproject.toml').is_file()\n",
    "             and (candidate / 'code' / 'witnessed_difference').is_dir()), None)\n",
    "if root is None:\n",
    "    candidate = start / 'atlas/papers/finite_obstruction_calculus/witnessed_difference_programme'\n",
    "    if (candidate / 'pyproject.toml').is_file() and (candidate / 'code' / 'witnessed_difference').is_dir():\n",
    "        root = candidate\n",
    "if root is None:\n",
    "    raise RuntimeError('could not locate the self-contained paper package')\n",
    "sys.path.insert(0, str(root / 'code'))\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_003",
   "metadata": {},
   "source": [
    "## Idea: Exact Rational Trotter Response\n",
    "\n",
    "In the $L=4$ staggered fermion transfer-matrix formulation, each time step is decomposed\n",
    "into $2M$ alternating transfer layers $T_0$ (even spatial bonds) and $T_1$ (odd spatial bonds).\n",
    "The response matrix $G^{(2)}_{4,M}$ records the exact second derivatives of the partition\n",
    "trace with respect to local source fields $z_{j,x}$.\n",
    "\n",
    "Here we import `trotter_characteristic_polynomials` to inspect the exact rational\n",
    "closed forms and spectral decomposition.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "trotter_004",
   "metadata": {},
   "outputs": [],
   "source": [
    "import sympy as sp\n",
    "from trotter_characteristic_polynomials import (\n",
    "    closed_form_lambda_stag_m1,\n",
    "    closed_form_lambda_stag_m2,\n",
    "    compute_exact_response_matrix,\n",
    ")\n",
    "\n",
    "r = sp.Rational(1, 10)\n",
    "val_m1 = closed_form_lambda_stag_m1(r)\n",
    "val_m2 = closed_form_lambda_stag_m2(r)\n",
    "\n",
    "print(f\"lambda_stag(1/10, M=1) = {val_m1} (~ {float(val_m1):.6e})\")\n",
    "print(f\"lambda_stag(1/10, M=2) = {val_m2} (~ {float(val_m2):.6e})\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_005",
   "metadata": {},
   "source": [
    "## Visual Checkpoint: Zero-Mode Dimension and Negative Eigenvalues\n",
    "\n",
    "We compute $G^{(2)}_{4,M}$ for $M \\in \\{1, 2, 3, 4\\}$ in exact rational arithmetic.\n",
    "We check:\n",
    "1. Total dimension: $8M$\n",
    "2. Nullity (zero modes): exactly $4M - 1$ ($3, 7, 11, 15$)\n",
    "3. Negative eigenvalues: strictly $1$ mode, matching $\\lambda_{\\mathrm{stag}}$\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "trotter_006",
   "metadata": {},
   "outputs": [],
   "source": [
    "table = []\n",
    "for M in (1, 2, 3, 4):\n",
    "    res = compute_exact_response_matrix(M, r)\n",
    "    table.append({\n",
    "        \"M\": M,\n",
    "        \"dim_G\": res[\"dim_G\"],\n",
    "        \"zero_modes\": res[\"zero_modes\"],\n",
    "        \"expected_zeros\": 4 * M - 1,\n",
    "        \"zero_law_holds\": res[\"zero_modes\"] == 4 * M - 1,\n",
    "        \"negative_modes\": res[\"negative_count\"],\n",
    "        \"lambda_stag\": res[\"rayleigh_stag\"],\n",
    "        \"lambda_stag_float\": f\"{float(sp.Rational(res['rayleigh_stag'])):.6e}\",\n",
    "    })\n",
    "\n",
    "import pprint\n",
    "pprint.pprint(table)\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_007",
   "metadata": {},
   "source": [
    "## Rescaled quadratic response\n",
    "\n",
    "For the staggered vector $v$ used here, $\\lVert v\\rVert^2=8M$. Its rescaled\n",
    "quadratic response is $v^T G v/(4M^2)=2\\lambda_{\\mathrm{stag}}/M$.\n",
    "It is negative in these fixtures, so it is not the variance of a real random\n",
    "variable under a positive probability measure. Four finite values do not\n",
    "establish an asymptotic rate. A bound on $\\lambda_{\\mathrm{stag}}$ uniform\n",
    "in $M$ is required before inferring one.\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "trotter_008",
   "metadata": {},
   "outputs": [],
   "source": [
    "print(\"Rescaled quadratic response at the four checked M values:\")\n",
    "for entry in table:\n",
    "    M = entry[\"M\"]\n",
    "    lam = sp.Rational(entry[\"lambda_stag\"])\n",
    "    response = sp.Rational(entry[\"dim_G\"], 4 * M**2) * lam\n",
    "    print(f\"M={M}: response={response} (~ {float(response):.6e})\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_009",
   "metadata": {},
   "source": [
    "## Exercise\n",
    "\n",
    "Evaluate the ratio between $\\lambda_{\\mathrm{stag}}(r, M=2)$ and $\\lambda_{\\mathrm{stag}}(r, M=1)$ at leading\n",
    "order as $r \\to 0$. What is the ratio $\\lim_{r \\to 0} \\lambda_{\\mathrm{stag}}(r, M=2) / \\lambda_{\\mathrm{stag}}(r, M=1)$?\n"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": null,
   "id": "trotter_010",
   "metadata": {
    "tags": [
     "solution"
    ]
   },
   "outputs": [],
   "source": [
    "r_sym = sp.Symbol('r')\n",
    "m1_lead = sp.series(closed_form_lambda_stag_m1(r_sym), r_sym, 0, 6)\n",
    "m2_lead = sp.series(closed_form_lambda_stag_m2(r_sym), r_sym, 0, 6)\n",
    "print(\"M=1 leading term:\", m1_lead)\n",
    "print(\"M=2 leading term:\", m2_lead)\n",
    "ratio = sp.limit(closed_form_lambda_stag_m2(r_sym) / closed_form_lambda_stag_m1(r_sym), r_sym, 0)\n",
    "print(\"Ratio M=2 / M=1 as r -> 0:\", ratio)\n",
    "print(f\"This 1/4 ratio concerns M=1 and M=2 only; it is not an all-M scaling theorem.\")\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_011",
   "metadata": {},
   "source": [
    "## Evidence scope\n",
    "\n",
    "At $r=1/10$, exact computation checks nullity $4M-1$ and one negative\n",
    "eigenvalue for $M=1,2,3,4$. It supplies neither an all-M spectral theorem nor\n",
    "a continuum variance. The M=1 closed formula has expansion\n",
    "$-r^4/64+r^5/64+O(r^6)$, so the formerly stated $O(r^6)$ remainder after\n",
    "only the fourth-order term was false. The M=2/M=1 leading coefficient ratio\n",
    "is $1/4$. Larger spatial carriers and uniform asymptotic bounds remain separate\n",
    "questions.\n"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "trotter_012",
   "metadata": {},
   "source": [
    "## Continue the learning path\n",
    "\n",
    "- Previous: [Mutation recovery, evidence composition, and terminal scope](../090_mutation_recovery_and_scope.ipynb)\n",
    "- Index: [Notebook curriculum](../README.md)\n",
    "- Companion paper chapter: [Trotter cochain extinction derivation](../../docs/meron_field_limit_derivations/trotter_cochain_extinction_derivation.md)\n"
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
  },
  "wdp": {
   "authority_effect": "None",
   "claim_ids": [
    "WDP-GATE-E",
    "WDP-GATE-G",
    "WDP-TROTTER-01"
   ],
   "curriculum_index": 10,
   "level": "Advanced",
   "receipt_claim_ids": []
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/110_certified_preservers.ipynb`

- original: `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/110_certified_preservers.ipynb`
- sha256: `782d8892c9e494441025601bdcea6e0c1a3da963b620ecfc40cdc6a80678fdf8`
- words: 782

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "scope",
   "metadata": {},
   "source": [
    "# Certified separation and admissible transformations\n",
    "\n",
    "Exact rational exploration of the corrected R12/R13 results. The positive\n",
    "Hermitian form and readout are supplied. Finite pockets test concrete\n",
    "examples; they do not exhaust the rational ray space or establish its\n",
    "classification. This notebook uses the paper's Python reference model,\n",
    "not a Rust binding or an extraction of the Lean proofs. Authorization is\n",
    "independently supplied. No model calls are made."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "setup",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Exact Q(i) reference ready; independently supplied inputs.\n"
     ]
    }
   ],
   "source": [
    "from pathlib import Path\n",
    "import sys\n",
    "from fractions import Fraction\n",
    "\n",
    "root = next((p for p in (Path.cwd(), *Path.cwd().parents)\n",
    "             if (p / 'code' / 'certified_preservers').is_dir()), None)\n",
    "if root is None:\n",
    "    raise RuntimeError('Run from the paper root or jupyter_notebooks directory')\n",
    "sys.path.insert(0, str(root / 'code'))\n",
    "from certified_preservers.checker import check\n",
    "from certified_preservers.examples import (\n",
    "    graph_pocket, hadamard, qubit_countermodel, reference_problems,\n",
    ")\n",
    "from certified_preservers.model import G, I, scale\n",
    "from certified_preservers.propose import propose\n",
    "from certified_preservers.replay import replay\n",
    "from state_effect_readout.model import identity, matmul\n",
    "\n",
    "def require(condition, explanation):\n",
    "    if not condition:\n",
    "        raise RuntimeError(explanation)\n",
    "\n",
    "problems = reference_problems()\n",
    "print('Exact Q(i) reference ready; independently supplied inputs.')"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "rational-phases",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Phase (3+4i)/5 has norm 1 and is outside the four Gaussian-integer units.\n",
      "Its square: GaussianRational(re=Fraction(-7, 25), im=Fraction(24, 25))\n"
     ]
    }
   ],
   "source": [
    "phase = G.of(Fraction(3, 5), Fraction(4, 5))\n",
    "require(phase.norm() == 1, 'phase norm failed')\n",
    "require(phase not in (G.of(1), G.of(-1), I, -I), 'counterexample failed')\n",
    "print('Phase (3+4i)/5 has norm 1 and is outside the four Gaussian-integer units.')\n",
    "print('Its square:', phase * phase)"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "hadamard",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "VERIFIED global_semisimilarity\n",
      "Gaussian Hadamard: U*U = I, U^2 = iI.\n"
     ]
    }
   ],
   "source": [
    "candidate = propose(problems['hadamard'])['certificate']\n",
    "result = check(problems['hadamard'], candidate)\n",
    "require(result.status == 'VERIFIED', result.reason)\n",
    "require(matmul(hadamard(), hadamard()) == scale(I, identity(2)), 'Hadamard square failed')\n",
    "print(result.status, result.claim)\n",
    "print('Gaussian Hadamard: U*U = I, U^2 = iI.')"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "reachability-and-postselection",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "reachable unitary_reachable\n",
      "norm_obstruction unitary_impossible\n",
      "Odd-valuation witness: {'prime': 3, 'valuation': -1}\n",
      "luders positive_postselection\n",
      "Probability: 1/3\n",
      "zero_branch zero_branch\n",
      "Probability: 0\n",
      "nonstandard_gram unitary_reachable\n"
     ]
    }
   ],
   "source": [
    "for name in (\n",
    "    'reachable', 'norm_obstruction', 'luders', 'zero_branch', 'nonstandard_gram',\n",
    "):\n",
    "    certificate = propose(problems[name])['certificate']\n",
    "    result = check(problems[name], certificate)\n",
    "    require(result.status == 'VERIFIED', result.reason)\n",
    "    print(name, result.claim)\n",
    "    if name == 'norm_obstruction':\n",
    "        print('Odd-valuation witness:', certificate['evidence'])\n",
    "    if name in ('luders', 'zero_branch'):\n",
    "        print('Probability:', certificate['evidence']['probability'])"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 5,
   "id": "even-similarity",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Dimension 4: M*M = 3I; all ray probabilities are preserved.\n",
      "The odd 3-adic valuation prevents unitary normalization over Q(i).\n"
     ]
    }
   ],
   "source": [
    "certificate = propose(problems['even_similarity'])['certificate']\n",
    "result = check(problems['even_similarity'], certificate)\n",
    "require(result.status == 'VERIFIED', result.reason)\n",
    "require(certificate['evidence']['multiplier'] == '3', 'wrong similarity multiplier')\n",
    "print('Dimension 4: M*M = 3I; all ray probabilities are preserved.')\n",
    "print('The odd 3-adic valuation prevents unitary normalization over Q(i).')"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 6,
   "id": "qubit-boundary",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Orthogonality-preserving permutation on six complement-closed rays.\n",
      "Probability changes from 1/2 to 4/5\n"
     ]
    }
   ],
   "source": [
    "countermodel = qubit_countermodel()\n",
    "require(countermodel['before'] == '1/2' and countermodel['after'] == '4/5', 'boundary failed')\n",
    "print('Orthogonality-preserving permutation on six complement-closed rays.')\n",
    "print('Probability changes from', countermodel['before'], 'to', countermodel['after'])"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 7,
   "id": "finite-pockets",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "{'dimension': 3, 'rays': 9, 'orthogonal_pairs': 9, 'probability_comparisons': 36}\n",
      "{'dimension': 4, 'rays': 16, 'orthogonal_pairs': 42, 'probability_comparisons': 120}\n",
      "Only these declared finite pockets were enumerated.\n"
     ]
    }
   ],
   "source": [
    "for dimension in (3, 4):\n",
    "    pocket = graph_pocket(dimension)\n",
    "    print({'dimension': dimension, 'rays': len(pocket['rays']),\n",
    "           'orthogonal_pairs': len(pocket['orthogonal_pairs']),\n",
    "           'probability_comparisons': pocket['probability_comparisons']})\n",
    "print('Only these declared finite pockets were enumerated.')"
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 8,
   "id": "generator-and-replay",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Matrix-unit table: inner_dagger_derivation\n",
      "No time evolution or matrix exponential has been inferred.\n",
      "{'status': 'VERIFIED', 'episodes': 8, 'pockets': 2, 'model_calls': 0}\n"
     ]
    }
   ],
   "source": [
    "certificate = propose(problems['generator'])['certificate']\n",
    "result = check(problems['generator'], certificate)\n",
    "require(result.status == 'VERIFIED', result.reason)\n",
    "print('Matrix-unit table:', result.claim)\n",
    "print('No time evolution or matrix exponential has been inferred.')\n",
    "print(replay(root / 'code' / 'certified_preservers' / 'replay_examples.json'))"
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
   "codemirror_mode": {
    "name": "ipython",
    "version": 3
   },
   "file_extension": ".py",
   "mimetype": "text/x-python",
   "name": "python",
   "nbconvert_exporter": "python",
   "pygments_lexer": "ipython3",
   "version": "3.13.11"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}
```

## `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/README.md`

- original: `atlas/archive/070_witnessed_difference_programme/jupyter_notebooks/supplements/README.md`
- sha256: `17a22013f319387919372510d1f60e642e6a76253070176955ac206a610e70bd`
- words: 120

```markdown
# Derivation notebooks

[Trotter cochain extinction](100_trotter_cochain_extinction.ipynb) builds the
exact rational response matrix G^(2)_{4,M} and checks its 4M-1 zero modes
for M = 1, 2, 3. It needs `sympy` and runs from the paper root or this
directory.

[Certified preservers](110_certified_preservers.ipynb) replays Chapter 19A's
exact phase, Hadamard, reachability, postselection, qubit, finite graph and
generator examples. It retains eight executed cells. Rebuild and compare
outputs from the paper root and this directory with
`python scripts/build_preserver_notebook.py` from the paper root, in an
environment containing `nbformat`, `nbclient` and `ipykernel`.

This is a separately generated proof-supplement notebook. It does not change
the historical ten-lesson output-free curriculum, its canonical claim
bindings, or its execution receipt. The
[evidence guide](../../docs/derivation_evidence.md#certified-preservers-and-algebraic-generators)
distinguishes the notebook from native tests and Lean proofs.

```

## `atlas/archive/070_witnessed_difference_programme/lean4/.markdownlint.json`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/.markdownlint.json`
- sha256: `9ad22e43564e4c076eb491a1ecd38b015398c07568f2b3be2305d4f8b37673e5`
- words: 4

```json
{
  "MD013": false
}

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axiom_report.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axiom_report.txt`
- sha256: `7bf98e23b08a6e636d3482132db75d3a16bf6d464f2e16760791ff4e1927f1da`
- words: 2077

```text
The Witnessed Difference Programme — theorem-level Lean axiom report
Date: 2026-10-11
Toolchain: Lean (version 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Build command: lake build
Census command: lake build WitnessedDifference.AxiomReport
Axiom report count: 305
Allowed dependencies: Classical.choice, Quot.sound, propext

'WitnessedDifference.Symmetry.invariant_point_forces_all_equal' depends on axioms: [propext]
'WitnessedDifference.Symmetry.no_fully_invariant_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Symmetry.invariant_set_empty_or_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Symmetry.no_invariant_oriented_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PrimitiveDifference.parity_left' depends on axioms: [propext]
'WitnessedDifference.PrimitiveDifference.parity_right' depends on axioms: [propext]
'WitnessedDifference.PrimitiveDifference.parity_separates_marks' depends on axioms: [propext]
'WitnessedDifference.Cochain.triangle_d1_d0' does not depend on any axioms
'WitnessedDifference.Retention.encode_retain' does not depend on any axioms
'WitnessedDifference.Retention.retain_idempotent' does not depend on any axioms
'WitnessedDifference.ObserverPacket.report_reaccessible' does not depend on any axioms
'WitnessedDifference.ObservationReceipt.report_reaccessible' does not depend on any axioms
'WitnessedDifference.AcceptedObservation.status_ne_refuse' depends on axioms: [propext]
'WitnessedDifference.AcceptedObservation.status_ne_reject' depends on axioms: [propext]
'WitnessedDifference.acceptance_does_not_entail_authority' depends on axioms: [propext]
'WitnessedDifference.presentation_blind_spot' does not depend on any axioms
'WitnessedDifference.MeasurementPacket.calibration_chain_nonempty' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.every_calibration_step_documented' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.uncertainty_fields_nonnegative' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.report_and_result_reaccessible' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FinitePath.append_assoc' does not depend on any axioms
'WitnessedDifference.FinitePath.duration_append' depends on axioms: [propext]
'WitnessedDifference.FinitePath.duration_potential' does not depend on any axioms
'WitnessedDifference.FinitePath.exact_duration_path_independent' does not depend on any axioms
'WitnessedDifference.Probability.normalizedMultiplicity_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Probability.sum_normalizedMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.History.decomposeAt_reconstruct' does not depend on any axioms
'WitnessedDifference.History.historyWeight_append' depends on axioms: [propext]
'WitnessedDifference.Routing.outside_profile_ne_refuted' does not depend on any axioms
'WitnessedDifference.Routing.route_outside_profile' does not depend on any axioms
'WitnessedDifference.Routing.route_refuted' does not depend on any axioms
'WitnessedDifference.Routing.refuted_route_requires_profile' depends on axioms: [propext]
'WitnessedDifference.Descent.function_descends_iff_fiber_constant' depends on axioms: [Classical.choice]
'WitnessedDifference.constitutiveOrder_trans' does not depend on any axioms
'WitnessedDifference.constitutiveOrder_irrefl_of_m3' does not depend on any axioms
'WitnessedDifference.immediateSuccession_irrefl_of_m3' does not depend on any axioms
'WitnessedDifference.immediateSuccession_asymm_of_m3' does not depend on any axioms
'WitnessedDifference.constitutive_arrow_under_closed_witness_free_admission' does not depend on any axioms
'WitnessedDifference.chain_k11_rank_strictly_increases' does not depend on any axioms
'WitnessedDifference.chainPacket_m3' does not depend on any axioms
'WitnessedDifference.chain_alpha_constitutively_precedes_gamma' does not depend on any axioms
'WitnessedDifference.chain_constitutive_order_separates_immediate_succession' does not depend on any axioms
'WitnessedDifference.lsum_mul_right' does not depend on any axioms
'WitnessedDifference.holonomy_telescope' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.coboundary_trivial_holonomy' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.im_d0_subset_ker_d1' does not depend on any axioms
'WitnessedDifference.nat_lsum_example' depends on axioms: [propext]
'WitnessedDifference.discrete_difference_supports_integer_permutation_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.import1_unforced' does not depend on any axioms
'WitnessedDifference.import2_unforced' does not depend on any axioms
'WitnessedDifference.import3_unforced' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.import4_unforced' does not depend on any axioms
'WitnessedDifference.import5_unforced' depends on axioms: [Quot.sound]
'WitnessedDifference.import6_unforced' does not depend on any axioms
'WitnessedDifference.import7_unforced' does not depend on any axioms
'WitnessedDifference.import8_unforced' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.quantum_reconstruction_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.mk_repair' depends on axioms: [Quot.sound]
'WitnessedDifference.Obstruction.kappa_well_defined' does not depend on any axioms
'WitnessedDifference.Obstruction.kappa_mk' does not depend on any axioms
'WitnessedDifference.Obstruction.kappa_exact_sequence' does not depend on any axioms
'WitnessedDifference.Obstruction.closure_ratio_le_opnorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_ratio_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_charge_le_opnorm_mul_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_ratio_bound_of_infimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.mul_le_weight_mul_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.dual_certificate_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.matching_certificate_is_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.filled_triangle_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.observer_passivity_of_infimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.induced_observer_norm_largest_passive' does not depend on any axioms
'WitnessedDifference.Obstruction.observer_exact_class_stays_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.observer_kernel_preorder' does not depend on any axioms
'WitnessedDifference.ObserverResolution.observer_same_kernel_equivalence' does not depend on any axioms
'WitnessedDifference.ObserverResolution.identity_observer_finest' does not depend on any axioms
'WitnessedDifference.ObserverResolution.zero_observer_coarsest' does not depend on any axioms
'WitnessedDifference.ObserverResolution.finest_iff_injective' does not depend on any axioms
'WitnessedDifference.ObserverResolution.coarsest_iff_constant' does not depend on any axioms
'WitnessedDifference.ObserverResolution.grammar_cardinality_bound' does not depend on any axioms
'WitnessedDifference.ObserverResolution.grammar_no_injective_visible_count_if_over_capacity' does not depend on any axioms
'WitnessedDifference.ObserverResolution.not_injective_fin_of_lt' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ObserverResolution.fin_collision_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.pigeonhole_resolution_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.grammar_observer_not_finest' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.PointedRelation.self_loop_countermodel' does not depend on any axioms
'WitnessedDifference.PointedRelation.empty_two_countermodel' does not depend on any axioms
'WitnessedDifference.PointedRelation.related_not_implies_distinct' does not depend on any axioms
'WitnessedDifference.PointedRelation.distinct_not_implies_related' does not depend on any axioms
'WitnessedDifference.PointedRelation.irreflexive_related_implies_distinct' does not depend on any axioms
'WitnessedDifference.PointedRelation.pointed_relation_independence' does not depend on any axioms
'WitnessedDifference.Descent.obstruction_empty_iff_fiber_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.obstruction_empty_iff_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.factor_unique_of_surjective' depends on axioms: [Quot.sound]
'WitnessedDifference.Descent.section_factorization_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.section_factorization_all_sections' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.presentation_descent_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.retraction_defect_commutes' does not depend on any axioms
'WitnessedDifference.Descent.retraction_defect_comp_eq' depends on axioms: [Quot.sound]
'WitnessedDifference.Descent.ir_idempotent' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_mass_le_sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.phi_le_of_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_phi_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.subdivision_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.subdivision_phi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Interference.sorkin_I2_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Interference.sorkin_I3_biadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.visible_classes_le_grammar' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.grammar_resolution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.declared_family_order' does not depend on any axioms
'WitnessedDifference.PointedRelation.pointed_relation_independence_fin' depends on axioms: [propext]
'WitnessedDifference.Obstruction.closure_ratio_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.nonnegative_weights_force_permutations' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.preservesStates_iff_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.perm_of_stochastic_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.reversible_iff_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.permutation_update_relabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.permutation_isometry_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.signed_weights_break_the_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.unitary_package_is_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.unitary_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_is_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_preserves_readout_fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_run_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.classical_corner_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.hadamard_similitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.hadamard_not_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.pythagorean_rotation_separates_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.half_mixer_separates_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.marginal_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.compatible_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_global_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.not_noncontextual_of_strongly' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.exists_list_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_freq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_eq_freq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_eq_of_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_mapPacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_eq_inr_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.exists_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_restrictTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.noncontextual_of_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.noncontextual_iff_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_le_two_of_noncontextual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prWeight_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prBox_stronglyContextual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_prBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prBox_signed_not_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_le_two_of_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.pr_box_packet_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.backs_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.PacketAdapter.measurement_packet_adapter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.support_is_backed_by_accepted_packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.recalibration_is_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.what_survives_the_adapter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.every_model_is_a_packet_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.evaluator_is_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.contextuality_is_a_missing_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.stochastic_updates_are_mixtures_of_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.mixture_of_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.Instrument.law_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.Instrument.law_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.classical_package_and_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.tolerant_adapter_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.adaptTol_zero_iff_adapt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.tolerant_of_within' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.adaptTol_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.exists_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.two_context_tolerance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.locallyRecoverable_iff_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.dumpRight_not_recoverable' does not depend on any axioms
'WitnessedDifference.Composition.noSignalling_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.noSignalling_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.marginal_independent_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.presentation_commutes_with_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.composite_state_iff_joint_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.joint_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.no_signalling_does_not_force_the_local_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.common_phase_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseBlind_readout_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.holonomy_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.cross_eq_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.readout_depends_on_cochain_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.gauge_invariance_does_not_select_the_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseU_no_square_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.no_rational_exponentiation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseU_zpow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.exponentiation_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.sum_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prob_eq_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.ludersK_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prepareK_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.same_effects' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.post_vectors_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.povm_does_not_determine_the_instrument' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.decoder_exists_iff_fiber_constant' depends on axioms: [Classical.choice]
'WitnessedDifference.ComponentReports.decoder_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.ComponentReports.not_fiber_constant_iff_collision' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.decoder_xor_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.empty_source_has_decoder' depends on axioms: [Classical.choice]
'WitnessedDifference.ComponentReports.refinement_transfers' does not depend on any axioms
'WitnessedDifference.ComponentReports.refinement_converse_fails' does not depend on any axioms
'WitnessedDifference.ComponentReports.fixture_code_fiber_constant' does not depend on any axioms
'WitnessedDifference.ComponentReports.fixture_factorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.constant_report_collides' does not depend on any axioms
'WitnessedDifference.ComponentReports.decoder_off_image_not_unique' does not depend on any axioms
'WitnessedDifference.ComponentReports.glue_exists_unique' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.compatible_of_restricts' does not depend on any axioms
'WitnessedDifference.ComponentReports.not_compatible_iff_witness' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.empty_cover_glues' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.CoverPresheaf.restriction_matches' does not depend on any axioms
'WitnessedDifference.ComponentReports.existence_failure_zero_extensions' does not depend on any axioms
'WitnessedDifference.ComponentReports.uniqueness_failure_two_extensions' does not depend on any axioms
'WitnessedDifference.ComponentReports.CoverPresheaf.every_matching_extends_iff' does not depend on any axioms
'WitnessedDifference.ComponentReports.Pseudometric.zero_equivalence' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.Pseudometric.descends_of_zero' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.Pseudometric.well_defined_iff' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.Pseudometric.quotDist_mk' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.Pseudometric.separated_iff' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.indiscrete_quotient_singleton' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.fiber_diameter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.strict_gap_forces_equivalence' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.equality_threshold_countermodel' depends on axioms: [propext,
'WitnessedDifference.ComponentReports.worked_example_distances' depends on axioms: [propext,
'WitnessedDifference.ComponentRepair.qabs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.le_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.neg_le_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.lower_bound_le_raw' does not depend on any axioms
'WitnessedDifference.ComponentRepair.quot_le_raw' does not depend on any axioms
'WitnessedDifference.ComponentRepair.countermodel_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_zero_tests' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_values_differ' depends on axioms: [propext,
'WitnessedDifference.ComponentRepair.weighted_countermodel' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.colNorm_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.some_column_ge_four_thirds' depends on axioms: [propext,
'WitnessedDifference.ComponentRepair.uniform_column_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.repaired_example_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.example_distance_to_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.example_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.planar_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.inv_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.inv_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.width_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.step_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.width_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.root_in_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.mid_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.negative_endpoint_control' depends on axioms: [propext,
'WitnessedDifference.ComponentCompletion.step_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.step_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.bracket_eq' does not depend on any axioms
'WitnessedDifference.ComponentCompletion.table_row1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row3' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row4' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row5' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_iter6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.start_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.sq_mod_two' depends on axioms: [propext]
'WitnessedDifference.ComponentCompletion.nat_sq_two_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.no_rational_sqrt_two' depends on axioms: [propext,
'WitnessedDifference.ComponentQuantum.pauli_relations' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_minus_x' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_plus_x' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_minus_x_not_symmetric' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sos_identity' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sos_factors_symmetric' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.chshBs_table' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.bs_quad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.bs_quad_bell' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.deterministic_chsh' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.pr_box_not_deterministic' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.choi_transpose_negative' depends on axioms: [propext,
'WitnessedDifference.ComponentQuantum.choi_transpose_tp' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.leading_minor_trap' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.kraus_h_orthogonal' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.three_copies_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.sq_mod_three' depends on axioms: [propext]
'WitnessedDifference.ComponentQuantum.three_dvd_of_sq' depends on axioms: [propext]
'WitnessedDifference.ComponentQuantum.mod_three_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax_fails_at_one' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.half_slope_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.envelope_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.vertex_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.envelope_relax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.replay_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.replay_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.sine_enclosure_comparison' depends on axioms: [propext,
'WitnessedDifference.ComponentQuantum.field_control_square' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.correlated_control_normalization' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.time_dependent_control' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/claim_map.md`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/claim_map.md`
- sha256: `1f2746d029f19c612f1eb7c68d20f66ce6b1b034dfaf975c28d594cf6f6a8b23`
- words: 4356

```markdown
# Claim-to-declaration map

This map is bound to the canonical claim inventory in
`../witnessed_difference_programme.md`. It covers all 154 unique claim IDs
exactly once. A Lean declaration is named only when its statement matches the
canonical claim at the stated finite scope.

## Exact theorem bindings

- `WDP-CH03-P01` maps to
  `WitnessedDifference.Symmetry.no_fully_invariant_point`.
- `WDP-CH07-P01` maps to
  `WitnessedDifference.FinitePath.duration_append`.
- `WDP-CH07-P02` maps to
  `WitnessedDifference.FinitePath.exact_duration_path_independent`;
  `duration_potential` is its telescoping lemma.
- `WDP-CH14-P01` maps to
  `WitnessedDifference.presentation_blind_spot`.
- `WDP-CH16-P01` maps to
  `WitnessedDifference.Descent.function_descends_iff_fiber_constant`.
  The theorem makes the quotient map's surjectivity explicit and applies to
  the manuscript by taking the target to be `q ∘ T`.
- `WDP-CH04-P07` maps to
  `WitnessedDifference.Obstruction.dual_certificate_lower_bound` and
  `matching_certificate_is_optimal`, over a finite edge list with ℚ weights,
  which is the row's stated scope.
  The bound is proved against every repair cost, which is the same as a bound
  on their infimum.
- `WDP-CH04-P08` maps to
  `WitnessedDifference.Obstruction.filled_triangle_signature`, over ℚ; its
  lower bound is derived from `dual_certificate_lower_bound`.
- `WDP-CH10-P02` maps to
  `WitnessedDifference.ObserverResolution.declared_family_order`, which bundles
  `observer_kernel_preorder`, `identity_observer_finest`, and
  `zero_observer_coarsest`. Kernels are equivalence kernels of report maps;
  for a linear report f they are determined by its linear zero kernel through f(x)=f(y) iff x−y belongs to ker(f). The equivalence relation and the linear subspace are distinct objects; this correspondence is not itself formalized here.
- `WDP-CH10-P03` maps to
  `WitnessedDifference.ObserverResolution.grammar_resolution_bound`, which
  bundles `visible_classes_le_grammar` (a map separating `k` classes needs at
  least `k` reports) and `pigeonhole_resolution_limit`. The bounded-length
  string count stated after the row in the manuscript is not mechanized.
- `WDP-CH01-P02` maps to
  `WitnessedDifference.PointedRelation.pointed_relation_independence_fin`,
  which exhibits the countermodels on `Fin 1` and `Fin 2`; the universe-general
  `pointed_relation_independence` states the same non-implications over all
  types.
- `WDP-CH16-P02` maps to
  `WitnessedDifference.Descent.obstruction_empty_iff_factors`,
  `factor_unique_of_surjective`, `section_factorization_iff`, and
  `section_factorization_all_sections` (bundled in
  `presentation_descent_signature`). The obstruction set is stated literally as
  the existence of a pair with equal presentation and unequal target.
- `WDP-CH18-P02` maps to
  `WitnessedDifference.ClassicalCorner.nonnegative_weights_force_permutations`,
  which bundles `preservesStates_iff_stochastic` and
  `reversible_iff_permutation` (proved through `perm_of_stochastic_inverse`)
  for a finite carrier and rational weights. Mathlib's `σ.permMatrix` is the
  prose's `P_{σ⁻¹}`, which does not affect the existential. The general-carrier
  preservation clauses `permutation_isometry_int` are a separate statement,
  mentioned in the prose.
- `WDP-CH18-P03` maps to
  `WitnessedDifference.ClassicalCorner.signed_weights_break_the_corner`.
- `WDP-CH18-P04` maps to
  `WitnessedDifference.ClassicalCorner.unitary_package_is_classical`, which
  states, with one permutation σ, the monomial form with entries 1, -1, i or -i
  (`gaussian_unitary_is_monomial`, `gaussian_unit_cases`), the readout moving by
  that σ (`readout_of_monomial`), and fibre preservation, over `GaussianInt` for
  any finite carrier. The run statement after the proof is
  `gaussian_run_readout`. The remark about signed permutation matrices over ℤ is
  prose only.
- `WDP-CH18-P05` maps to
  `WitnessedDifference.ClassicalCorner.classical_corner_ends`, which bundles
  `hadamard_similitude`, `hadamard_separates_fibre`, `hadamard_not_unitary`,
  `pythagorean_rotation_separates_fibre`, and `half_mixer_separates_fibre`.
  The rotation is stated over ℚ with its entries shown to lie in (1/5)ℤ. The
  half mixer is stated over `QuadraticAlgebra ℚ (-1) 0`, that is ℚ(i), with its
  entries shown to lie in (1/2)ℤ[i], and its square shown to be the toggle.
- `WDP-CH19-P02` maps to
  `WitnessedDifference.PacketAdapter.measurement_packet_adapter`, which states
  `Empirical.adapt_eq_inr_iff` and `Empirical.adapt_succeeds_iff` for tables of
  `MeasurementPacket`s under a declared profile. The adapter is
  `Empirical.adapt`; its refusals carry their evidence in the type
  `Empirical.Refusal`. It is defined with classical choice, so the statements
  describe its values rather than a Lean evaluation.
- `WDP-CH19-P03` maps to
  `WitnessedDifference.PacketAdapter.what_survives_the_adapter`, which bundles
  `support_is_backed_by_accepted_packets` (through `backs_iff` and
  `Empirical.adapt_support`), `Empirical.freq_eq_of_outcomes`, and
  `Empirical.freq_eq_freq_iff`. The evidence in `Backs` holds for every
  admissible packet by its type, so the support clause adds nothing that the
  image records. The two examples in the prose are
  `recalibration_is_invisible` and `evaluator_is_lost`; the latter exhibits one
  concrete pair of packets.
- `WDP-CH19-P04` maps to
  `WitnessedDifference.PacketAdapter.every_model_is_a_packet_image`, an
  instance of `Empirical.exists_table`; `toy_realizes` shows that its
  outcome-availability hypothesis holds for a concrete CHSH profile.
  `Empirical.Run` is an arbitrary tuple of individually admissible packets,
  and the table type is `List`, so free tuple formation and arbitrary finite
  repetition are built into the formal domain. The declaration does not
  establish joint experimental availability in a theory with additional
  restrictions on allowed runs.
- `WDP-CH19-P05` maps to
  `WitnessedDifference.PacketAdapter.contextuality_is_a_missing_global_table`.
  It bundles `Empirical.noncontextual_iff_global_table` for any cover and any
  profile under the hypothesis and free table domain of CH19-P04,
  `Empirical.chsh_le_two_of_global_table`
  (through `chsh_le_two_of_noncontextual`) for any profile on the CHSH cover,
  `Empirical.prBox_signed_not_nonneg`, and `Empirical.pr_box_packet_table` for
  the concrete profile `toyProfile`. `Empirical.GlobalRun` likewise permits
  arbitrary tuples over all measurements, with repetition supplied by `List`.
  Global sections have rational weights. The manuscript's rational
  feasible-point argument that a real nonnegative section of a rational model
  yields a rational one is a written extension, not part of this Lean binding.

- `WDP-CH18-P07` maps to
  `WitnessedDifference.ClassicalPackage.stochastic_updates_are_mixtures_of_functions`,
  which bundles closure under composition and the identity, the
  characterization of deterministic updates as function updates, and the
  mixture decomposition with weights `funWeight`, together with
  `ClassicalCorner.nonnegative_weights_force_permutations` for the
  characterization of state-preserving updates as column-stochastic matrices
  and of the units as permutations. A presentation map is a function, so it is
  a function update. Everything is over ℚ.
- `WDP-CH18-P08` maps to
  `WitnessedDifference.ClassicalPackage.classical_package_and_sharpness`. It
  bundles the nonnegativity, consistency and normalization of the outcome law
  of a classical instrument (`Instrument.law_nonneg`, `law_consistent`,
  `law_total`), `Empirical.chsh_le_two_of_noncontextual`, the PR-box values
  `prBox_signed_not_nonneg` and `chsh_prBox`, and the signed shear of
  `ClassicalCorner.signed_weights_break_the_corner`. The reading of the package
  S in the vocabulary of §19.10 is prose and is not part of the row.
- `WDP-CH19-P06` maps to
  `WitnessedDifference.ToleranceAdapter.tolerant_adapter_signature`, which
  bundles `adaptTol_zero_iff_adapt`, `adaptTol_mono` and `tolerant_of_within`.
  The typed refusals are `TolRefusal`; `adaptTol_eq_inr_iff` (with
  `Empirical.adapt_eq_inr_iff` for the equality of frequencies at `ε = 0`) and
  `adaptTol_succeeds_iff` characterize acceptance.
- `WDP-CH19-P07` maps to
  `WitnessedDifference.ToleranceAdapter.two_context_tolerance_iff`, through
  `exists_repair` (the repair `repair2` is at `ℓ¹` distance exactly `D/2` from
  each table) and `tolerant_of_within`. The cover has two contexts indexed by
  `Bool`, and the outcome set is nonempty. That the sampling tolerance follows
  from a trial protocol is not formalized.
- `WDP-CH19-P08` maps to
  `WitnessedDifference.Composition.locallyRecoverable_iff_injective` and
  `dumpRight_not_recoverable`.
- `WDP-CH19-P09` maps to
  `WitnessedDifference.Composition.noSignalling_right` and `noSignalling_left`
  (the complete local instrument sums the Kronecker updates `1 ⊗ K_o` over all outcomes),
  `marginal_independent_of_choice` and
  `presentation_commutes_with_marginal`.
- `WDP-CH19-P10` maps to
  `WitnessedDifference.Composition.composite_state_iff_joint_distribution` and
  `joint_unique`, and, for the CHSH product cover,
  `no_signalling_does_not_force_the_local_composite` (which cites
  `Empirical.prBox`, `prBox_signed_not_nonneg` and `chsh_prBox`).
- `WDP-CH19-P11` maps to
  `WitnessedDifference.AmplitudeBridge.common_phase_iff`,
  `phaseBlind_readout_factors`, `holonomy_gauge_invariant`,
  `cross_eq_holonomy`, `readout_depends_on_cochain_class` and
  `gauge_invariance_does_not_select_the_readout`. Walks are lists of
  vertices, amplitudes are in the unit-norm group of `ℚ(i)`, and the
  cochain is any function `V → V → ℤ`; antisymmetry is not used.
- `WDP-CH19-P12` maps to
  `WitnessedDifference.AmplitudeBridge.exponentiation_obstruction`, which
  bundles `phaseU_no_square_root`, `no_rational_exponentiation`, composition
  of integer exponents and `phaseU_zpow_ne_one`; that coboundaries go to gauge
  transformations is `amp_gauge`.
- `WDP-CH19-P14` maps to
  `WitnessedDifference.InstrumentAdapter.povm_does_not_determine_the_instrument`,
  which bundles `ludersK_complete`, `prepareK_complete`, `same_effects`,
  equality of the probabilities through `prob_eq_effect`, and
  `post_vectors_differ`.

## Exact definition binding

- `WDP-CH07-D01` maps to `WitnessedDifference.FinitePath`,
  `FinitePath.duration`, and their declared edge-weight and `AddMonoid`
  parameters. This is a definition binding, not a theorem promotion.

## Prose-only or narrower-than-claim rows

The following theorem-bearing rows have no exact declaration in this package:

- `WDP-CH01-P01`
- `WDP-CH02-P01`
- `WDP-CH03-P02`
- `WDP-CH03-P03` — no declaration in this package. The absorbed genesis-alpha
  source 006 proved the lower bound, the arity family for two data, and the
  refined uniqueness for two and three data in vendored copies of the external
  Genesis Lean modules; they were not ported and carry no credit here.
- `WDP-CH04-P01`
- `WDP-CH04-P02` — `WitnessedDifference.EmpiricalRepair.matching_objective_lower_bound` proves the lower bound over `Int` for all feasible `z` given dual feasibility and matching cost. Candidate feasibility (nonnegativity `x ≥ 0` and `Ax = b` for `x`) is required by `matching_certificate_optimal`. Rational polyhedral minimizer attainment is proved in the prose by finite rational linear programming, but is not formalized by this declaration. An irrational minimizer for a nonpolyhedral norm is outside that theorem's assumptions.
- `WDP-CH04-C01`
- `WDP-CH04-P03` — `WitnessedDifference.Obstruction.kappa_exact_sequence`,
  with `kappa_mk` and `kappa_well_defined`, proves well-definedness of the
  closure map and a set-level exactness on the quotient by the repair relation.
  The quotient carries no additive structure in the package, additivity of the
  closure map is not proved, and the splitting remark is not formalized.
  Narrower than the row.
- `WDP-CH04-P04`
- `WDP-CH04-P06` — `WitnessedDifference.Obstruction.closure_ratio_signature`
  bundles `closure_ratio_nonneg` and `closure_ratio_bound_of_infimum` for
  ℚ-valued costs, so it covers only windows whose residual and closure masses
  are rational (for example weighted `L¹` over ℚ), not the row's real-valued
  norms. The operator norm enters as any constant `c` satisfying the operator
  bound, and `Φ` through the half of the infimum property saying that `Φ` is at
  least every lower bound of the repair costs. Narrower than the row.
- `WDP-CH04-P09` — `WitnessedDifference.ComplexGrowth.restriction_phi_le`,
  `subdivision_residual_eq`, and `subdivision_phi_eq` prove the restriction and
  one-edge subdivision statements from the lower-bound and greatest-lower-bound
  halves of the infima, which enter as hypotheses; face attachment and
  arbitrary complexes are not formalized. Narrower than the row.
- `WDP-CH04-P10`
- `WDP-CH04-P11`
- `WDP-CH04-P05` — `WitnessedDifference.Obstruction.closure_charge_le_opnorm_mul_phi`
  proves only item 4 (the operator bound), from the infimum property.
- `WDP-CH05-P01`
- `WDP-CH05-P02`
- `WDP-CH05-P03`
- `WDP-CH05-P04`
- `WDP-CH05-P05`
- `WDP-CH05-P06`
- `WDP-CH05-C01`
- `WDP-CH05-P07`
- `WDP-CH05-P08` — no declaration in this package. The absorbed genesis-alpha
  source 004 cited an external Lean proof for integer matrices only; not
  ported, no credit.
- `WDP-CH05-P09`
- `WDP-CH05-P10` — no declaration in this package. The absorbed source 004
  cited an external Lean check of orthogonality and unbiasedness for the
  unnormalized vectors; the reconstruction identity had no Lean. Not ported,
  no credit.
- `WDP-CH05-P11`
- `WDP-CH05-P12` — no declaration in this package. The Lean that the absorbed
  source 005 cites defines the value -1/N as a constant; not ported, no credit.
- `WDP-CH06-P01`
- `WDP-CH07-P03`
- `WDP-CH08-P01` — `Probability.sum_normalizedMultiplicity` proves only
  the narrower natural-multiplicity instance with an explicit nonzero
  denominator.
- `WDP-CH08-P02`
- `WDP-CH08-C01`
- `WDP-CH10-P01` — `WitnessedDifference.Obstruction.observer_passivity_of_infimum`
  takes the fiber-wise lower bound as a hypothesis, which at `y = O q` is the
  inequality itself; `observer_exact_class_stays_exact` derives the exact-class
  corollary from both halves of the infimum property. The clause that states
  identified by the core profile stay identified holds for any function O
  (linearity is not needed) and is not formalized. Narrower than the row.
- `WDP-CH11-P01`
- `WDP-CH11-P02` — no declaration in this package. The absorbed genesis-alpha
  source 011 proved the triangle case of clause 1 and the non-exactness of its
  example over the integers; its Lean evaluates one candidate for clause 3 and
  does not prove the minimum. Not ported; no credit here.
- `WDP-CH14-P02`
- `WDP-CH14-P03`
- `WDP-CH16-P03` — `WitnessedDifference.Descent.retraction_defect_commutes`,
  `retraction_defect_comp_eq`, and `ir_idempotent` prove only that the
  retraction defect commutes with the differential and that `i r` is
  idempotent; the endomorphism-complex reading, the criterion that `ker r` be
  acyclic, the normalization step, and the exclusion of
  `ActiveClosureFailure` are not formalized.
- `WDP-CH16-P04`
- `WDP-CH16-P05` — no declaration in this package. The absorbed genesis-alpha
  source 009 proved the first identity and the flat equivalence for a single
  triple of maps on one carrier type, and the case g = d0 s of the second
  identity for a single quadruple; not ported, no credit.
- `WDP-CH16-C01`
- `WDP-CH18-P01` — W1–W6 are admitted specializations under declared reversible, Gaussian-integer, pairing, or quadratic readout structure. Generic primitive packets do not force these choices; state additional inputs explicitly.
- `WDP-CH18-P06` — no declaration in this package. The absorbed genesis-alpha
  source 004 cited an external Lean check of an equivalent table; read, not
  built or ported, no credit. The current Python `H020` checks the supplied
  eighteen rays, all orthogonality products and incidences before parity;
  this adds executable instance evidence, not a Lean declaration.
- `WDP-CH19-P13` — `WitnessedDifference.InstrumentAdapter.sum_prob`,
  `prob_eq_effect`, `prob_nonneg`, `post` and `instrumentModel` prove the
  probabilities, the trace formula, the post-measurement state and the
  empirical model on the one-measurement cover for a qubit over `ℚ(i)`. The
  application of CH19-P04 to that model and the replay of the receipts through
  the packet of CH13-D01 are prose: `InstrumentAdapter` does not import
  `PacketAdapter`, whose core-only imports clash with Mathlib's notation. The
  probabilities `prob` are declared by the adapter; `prob_eq_effect` proves the
  trace formula over the mixture, not a matrix trace.
- `WDP-CH19-P01` — `WitnessedDifference.Interference.sorkin_I2_cross` and
  `sorkin_I3_biadditive` prove the identity for two and three alternatives
  only, for any additive operation and biadditive ℚ-valued readout (so the
  complex readout of §19.8 is outside it) and without the empty-set term; the
  row's statement for every k at least three is not formalized.
- `WDP-CH09-P01`
- `WDP-CH12-P01` —
  `AcceptedObservation.status_ne_refuse`, `.status_ne_reject`, and
  `acceptance_does_not_entail_authority` are narrower typing/countermodel
  results, not a mechanization of the manuscript's full non-coercion assertion.
  Lean's `EvaluationStatus` has `accept`, `refuse`, and `reject` only; the
  `Undetermined` status of §10.2 and §12.2 is not represented.
- `WDP-CH13-C01` — the package does not formalize interval-order transport.
  `MeasurementPacket.uncertainty_fields_nonnegative` proves only the narrower
  nonnegativity obligations carried by its finite packet.
- `WDP-CH17-P01`
- `WDP-CH17-P02`
- `WDP-CH17-P03`
- `WDP-CH22-C01`

## Definition rows without an exact declaration

These remain definitions in the manuscript. Related Lean structures are
strictly smaller packets and are not asserted to implement the canonical row:

- `WDP-CH01-D01`
- `WDP-CH02-D01`
- `WDP-CH03-D01`
- `WDP-CH04-D01`
- `WDP-CH04-D02` — `WitnessedDifference.Obstruction.Repair`, `Q1`, `kappa`,
  and `H1` model the quotient and closure data abstractly; the norms and the
  diagnostic classes are not formalized.
- `WDP-CH05-D01`
- `WDP-CH06-D01`
- `WDP-CH06-D02`
- `WDP-CH07-D02`
- `WDP-CH08-D01`
- `WDP-CH10-D01`
- `WDP-CH10-D02`
- `WDP-CH10-D03`
- `WDP-CH10-D04`
- `WDP-CH10-D05`
- `WDP-CH10-D06`
- `WDP-CH11-D02`
- `WDP-CH16-D02` — `WitnessedDifference.Descent.retractionDefect` models only
  the defect map, not the contraction data.
- `WDP-CH11-D01`
- `WDP-CH12-D01` — `ObservationReceipt` and `AcceptedObservation` are narrower
  packet types. The former permits every evaluator result; the latter requires
  the result `accept`, so refusal and rejection receipts cannot inhabit it.
- `WDP-CH13-D01` — `MeasurementPacket` is a strictly narrower typed packet,
  not an exact binding. It separates a measurand specification from the result
  carrier, metrological traceability from provenance/re-access, and encodes an
  unbroken nonempty calibration chain with uncertainty at every step.
- `WDP-CH14-D01`
- `WDP-CH15-D01`
- `WDP-CH16-D01`
- `WDP-CH18-D01`
- `WDP-CH20-D01`

## Expert supplement: finite and conditional rows

These source-bound standalone milestones compile with Lean 4.33.1; each is partial coverage of its canonical row. They do not extend the historical Mathlib census or claim analytic/probability/matrix theorem coverage beyond their statements. Reproduce them with scripts/verify_finite_derivations.py.

- `WDP-CH03-O02` — OPEN_CLAIM; partial modules RetentionChoices, FunctionalClassification. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH04-O01` — OPEN_CLAIM; partial modules ContextReflection and FiniteRouting. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH06-O01` — OPEN_CLAIM; partial modules RelationalRetention. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH11-O01` — OPEN_CLAIM; partial modules ObserverDescent. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH14-O01` — OPEN_CLAIM; partial modules FunctionalClassification, SelfReferenceBridges. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH18-O01` — OPEN_CLAIM; partial modules ReconstructionClassification. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH19-O01` — OPEN_CLAIM; partial modules EmpiricalRepair. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH19-O02` — OPEN_CLAIM; partial modules ReconstructionClassification. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH19-O03` — OPEN_CLAIM; partial modules RationalPhaseBoundary. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.

- `WDP-CH19-O04` — OPEN_CLAIM; partial modules InstrumentRepeatability. Canonical scope and full proofs: Appendix J and docs/derivation_review.md.


## Source-bound adapter result

- `WDP-CH10-O01` — OPEN_CLAIM; partial corpus coverage through ObserverAdapterCompleteness, OriginalGenesisObserver, LegacyObserverAdapters and PolicyObserverAdapter. The universal operation/predicate and faithful-completion iff criteria, all-history free extension, faithful original-six adapter, reached-state context quotient iff, G/T classification independence and declared gauge reindexing are proved at their exact scopes. All original source bytes are recovered. The source inventory, transducer algorithm and complete matrix/analysis arguments are separately checked; no single all-corpus Lean theorem is claimed. Appendix K and docs/observer_adapter_completion.md give the full reconciliation.

## Nonclaim rows

These remain scope fences. They have no theorem declaration:

- `WDP-CH00-N01`
- `WDP-CH00-N02`
- `WDP-CH00-N03`
- `WDP-CH01-N01`
- `WDP-CH02-N01`
- `WDP-CH03-N01`
- `WDP-CH04-N01`
- `WDP-CH04-N02`
- `WDP-CH05-N01`
- `WDP-CH05-N02`
- `WDP-CH05-N03`
- `WDP-CH14-N02`
- `WDP-CH16-N02`
- `WDP-CH06-N01`
- `WDP-CH07-N01`
- `WDP-CH09-N01`
- `WDP-CH09-N02`
- `WDP-CH10-N01`
- `WDP-CH13-N01`
- `WDP-CH14-N01`
- `WDP-CH15-N01`
- `WDP-CH16-N01`
- `WDP-CH17-N01`
- `WDP-CH18-N01`
- `WDP-CH19-N01`
- `WDP-CH19-N02`
- `WDP-CH20-N01`

The `WitnessedDifference.OPEN` and `WitnessedDifference.NONCLAIM`
namespaces are documentation registries only. Their constructors are labels,
not propositions or surrogate proofs.

## Resolved finite targets and separate formal milestones

- `WDP-CH03-O01` — BehavioralQuotient.lean proves greatest behavioral equivalence and universal quotient comparison; finite stabilization bound is prose/native, not a Lean termination theorem.
- `WDP-CH05-O01` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.
- `WDP-CH07-O01` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.
- `WDP-CH08-O01` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.
- `WDP-CH13-O01` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.
- `WDP-CH13-O02` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.
- `WDP-CH17-O01` — SemiringCoarseGraining.lean proves power intertwining iff length-one intertwining under algebra laws; matrix partition construction remains prose/native.
- `WDP-CH20-O01` — Resolved at the declared finite scope in Appendix I; no exact full-row Lean credit.

## Additional Genesis bridge register

The new `ProposalAdmissionBridge` module proves sixteen abstract report/decision, guarded admission and ordered replay theorems. Its image-domain scope and executable specializations are recorded in [the separate Genesis bridge ledger](../docs/genesis_bridge_register.md). These entries are additional to the canonical 154-row register; they do not mechanically upgrade broader source-refinement or institutional claims. The current standalone import spine audits forty-two modules and 601 selected declarations. The earlier twenty-seven-module, 379-declaration count was a 2026-10-02 milestone. The spine includes eighteen selected declarations in `FoundationalBridges`, twelve in the later admission/transport supplement, ten in `Source25PairTransport`, twelve aggregate COUNT declarations in `AdmissionCount` and eleven context/cover declarations in `PrimitiveContextFloor`; each current receipt is source-bound and replayed by `verify_finite_derivations.py`.

The latter ten declarations establish the all-finite-sum matrix/fiber
identity and preservation/reflection of the declared partial-run formulas.
They do not supply full-row formal credit for GEN-WDP-O02/O03 or verify the
concrete original/native programs. Their source correspondence and finite
oracle are documented in [the execution supplement](../docs/source_execution_refinement.md).

The eleven `PrimitiveContextFloor` declarations prove one-instance profile
inhabitation, distinct-datum reflection and persistent separation iff the
mentioned tuple covers every proper requirement edge. The carrier type and
finite arity are arbitrary. They do not verify the source/native programs,
classify all delta item shapes or mechanize minimum vertex-cover optimization.
Those arguments and the finite program oracle are stated in
[the primitive execution supplement](../docs/primitive_execution_refinement.md).

The sixteen `RootGaugeNormalization` declarations prove table-level
gradient classification, the complete loop/two-way/ascending-triangle
criterion, raising invariance and pullback/re-normalization at arbitrary
types or finite carrier sizes as stated. The source-bound
[`root_gauge_normalization_axioms.txt`](root_gauge_normalization_axioms.txt)
records `propext` and `Quot.sound` with no admitted proofs. Renaming-orbit
completeness and concrete source/native correspondence are written proofs
with separate finite differential evidence, not full-row formal credit
for GEN-WDP-O02/O03.

The nineteen `MarkedGaugeTransport` declarations prove fixed-writing
gradient classification with retained markings, cyclic/raising/normalization
diagnostic laws and explicit carrier-changing non-descent. The source-step
equalities use the existing `Source25PairTransport` definitions; exact
term-addition and identification countermodels have nonzero target cycles.
The [`marked_gauge_transport_axioms.txt`](marked_gauge_transport_axioms.txt)
receipt binds all proof bytes, with propext and Quot.sound and no admitted
proofs. Joint orbit completeness and concrete program correspondence have
separate written and differential evidence. These statements advance the
source-specific O02/O03 branch without granting whole-obligation credit.

## Faithful representation and the constructive constraint profile

GEN-WDP-49–51 are postcanonical bridge claims, not replacements for
Chapter 20.2's status-coverage definition. `FaithfulRepresentation` has 20
audited declarations for sound transport, finite history composition,
constructive coverage, fair-prefix discovery, exhaustive rejection,
nonstarving interleaving, and anchor/shared-fuel invariants.
`FiniteConstraintRepresentation` has 26 audited declarations for restriction
and gluing, actual system soundness and coverage through admitted histories,
integer indicator defects, uncovered-variable augmentation, exact Cartesian
enumeration, relational transport laws and empty-domain/table boundaries.

The [faithful-representation axiom receipt](faithful_representation_axioms.txt)
and [finite-constraint axiom receipt](finite_constraint_representation_axioms.txt)
bind the compiled sources. The second module's arbitrary-index augmentation
uses Classical.choice; the finite Python encoder scans its explicit scopes.
The effective finite construction and four concrete table transformations have
full written proofs in the [supplement](../docs/faithful_representation_and_relative_completeness.md).
The formal models do not prove JSON admission, hashing, the concrete Python
implementation, arbitrary engine adapters, or institutional authorization.

## Certified progress and observation refinement

GEN-WDP-52–54 / §20.9 and Appendix S add two mathematical modules.
`CertifiedProgress` contributes 23 audited declarations for finite
reachability, losing traps, ranked termination and exact rational upper/lower
certificate laws. `BeliefGameQuotient` contributes 16 for two-sided quotient
transport, budget equality, optional-action monotonicity and the greatest
stable finite relation below a seed. An equivalence seed gives an equivalence
result. Its constructive stabilization bound is the number of listed seed
pairs; the sharper partition-round bound is proved in the manuscript.

The [progress audit](certified_progress_axioms.txt) and
[quotient audit](belief_game_quotient_axioms.txt) bind source hashes.
The [proof supplement](../docs/certified_progress_proof_and_evidence.md)
keeps the mathematical model separate from the concrete Python checker,
producer horizon, JSON admission and institutional authorization. Neither
module promotes a game loss to source unsatisfiability without coverage.

## Foundational histories and additive tensor completion

`GenerativeHistoryCompression` supplies 16 audited declarations underlying
the R7 theorem-map entry: free typed paths, transition replay, the greatest
two-sided contextual congruence, quotient composition and the telescoping
endpoint boundary. It does not choose the generating signature or protected
questions and does not claim the quotient is finite.

`AdditiveTensorCompletion` supplies 12 audited declarations binding
GEN-WDP-58/59: the free-alternative uniqueness theorem, signed difference
decomposition, the Grothendieck extension, generic biadditive operation
extension and the universal factor/uniqueness property of the free group on
generator pairs. The [derivation](../docs/derivations/additive_tensor_completion_derivation.md)
and [axiom receipt](additive_tensor_completion_axioms.txt) keep this algebraic
integer tensor object separate from Hilbert tensor selection, dagger,
positivity, norm completion and Born readout.

`DaggerObserverPairing` supplies 12 audited declarations binding
GEN-WDP-60/61. A declared generator involution extends additively, remains
involutive and acts componentwise on the algebraic tensor. A supplied
two-coordinate integer observer induces a symmetric positive semidefinite
Gram form whose self-null space equals the observer kernel; equal reports are
exactly null signed differences. The [derivation](../docs/derivations/dagger_observer_pairing_derivation.md)
and [receipt](dagger_observer_pairing_axioms.txt) retain the nonuniqueness of
positive forms and the rank-one obstruction to integer complex structure.

`FiniteHermitianization` supplies 17 audited declarations binding
GEN-WDP-62/63. The module constructs exact Gaussian-rational multiplication
and a scalar action from a supplied rational-linear complex structure. A
compatible symmetric positive-semidefinite form produces a conjugate-symmetric
sesquilinear pairing whose diagonal is nonnegative real and whose radical is
the original form radical. The rational-plane instance proves the hypotheses
are constructive; the opposite-orientation instance proves that positivity
does not select $J$. The [derivation](../docs/derivations/finite_hermitianization_derivation.md)
and [receipt](finite_hermitianization_axioms.txt) do not claim scalar
completion, state/effect cones, Born readout or physical reconstruction.

`FiniteStateEffectReadout` supplies 13 audited declarations for the
constructive side of GEN-WDP-64/65. A nonzero two-by-two Gaussian-rational
Gram factor presents a normalized positive state; a complete pair of Gram
factors presents a binary effect and complement. The formal trace numerator
is an exact Frobenius sum of squares, so accepted and rejected rational values
are nonnegative and sum to one. The [derivation](../docs/derivations/finite_state_effect_readout_derivation.md)
and [receipt](finite_state_effect_readout_axioms.txt) restrict coverage to the
declared Gram-factorable class and do not claim that positivity, normalization
or phase invariance uniquely selects the admitted trace readout.

`FiniteProcessComposition` adds 12 selected declarations binding the
constructive side of GEN-WDP-66–68. It proves dagger reversal of multiplication,
matrix associativity, equality of branch mass with the earlier readout
numerator, mass partition for a complete binary process, sequential factor
composition, and mass preservation and reversibility for a supplied unitary.
The exact bit-flip fixture proves unitarity, basis transport and round trip.
The [derivation](../docs/derivations/finite_process_composition_derivation.md) and
[receipt](finite_process_composition_axioms.txt) distinguish this finite
two-dimensional model from physical process selection, the instrument/channel
nonselection countermodel in Python, approximate synthesis and universal
quantum computation.

## Preserver supplement bindings

These bindings are separate from the 154 canonical WDP-CH rows and the
historical Mathlib census. The complete statements and corrections are in
[Chapter 19A](../witnessed_difference_programme.md#chapter-19a) and its
[proof supplement](../docs/derivations/certified_preserver_derivation.md).

| Supplement | Lean declarations | Exact scope |
|---|---|---|
| WDP-R12-P01 | `CertifiedPreservers.transition_representative_independent`, `transition_bounds`, `table_injective_iff_same_ray` | General supplied R9 complex structure and positive definite compatible form; full-table separation. No mechanized finite tomography count. |
| WDP-R12-P02 | `unit_norm_phase_classification`, `phase_injective`, `phase_inverse`, `phase_counterexample`, `equal_multiplier_iff_unit_phase` in `CertifiedPreservers` | Exact rational circle and scalar multiplier law; the separate torsion-subgroup proof is written only. |
| WDP-R12-P03 | `RationalUnitaryReachability.gaussian_norm_iff_prime_parity` | Defines primality and even numerator/denominator valuations. The rational two-squares equivalence is an explicit premise, not a custom axiom or a newly proved prime theorem. |
| WDP-R12-O02 | `equal_norm_unitary`, `ray_reachable_iff_gaussian_norm`, `reachability_from_two_squares` in `RationalUnitaryReachability` | Constructs a linear isometry and two-sided inverse; only the parity corollary imports arithmetic as a premise. |
| WDP-R12-P04 | `projection_idempotent`, `projection_selfadjoint`, `projection_probability`, `projection_zero_iff_zero_probability`, `projection_same_ray_at_positive_probability`, `projection_complement_mass` in `CertifiedPreservers` | Exact named rank-one branch, positive-probability target ray and complement; no optimal cost or physical measurement theorem. |
| WDP-R12-O01, partial | `rational_scalar_hom_two_branches` and `ProjectiveFrameRigidity.frame_scalars_equal` / `mixed_ray_branch_rigidity` | Rational-fixing scalar homomorphisms and the coordinate-frame steps of projective uniqueness. Existence of a semilinear representative for a global preserver remains a written coordinate proof. |

WDP-R12-P05, the bicommutant portion of WDP-R12-O03, and WDP-R13-P01
are not represented as fully mechanized by these bindings. Python/Rust
implementations have separate tests; the Lean model does not verify their
machine arithmetic or implementation semantics.

## Derivation-audit bindings (DP-1 to DP-9, 2026-10-06)

These rows bind the finite parts of the `coda_wdp_derivations_20261006`
proposals to new Lean-core modules (only `Init` imported). They are separate
from the canonical WDP-CH rows and from the sealed release. Every listed
declaration reports axioms within `propext`, `Quot.sound`, `Classical.choice`.

| Proposal | Lean declarations | Exact scope |
|---|---|---|
| DP-1 | `decoder_exists_iff_fiber_constant`, `decoder_unique`, `not_fiber_constant_iff_collision`, `decoder_xor_collision`, `empty_source_has_decoder`, `refinement_transfers`, `refinement_converse_fails`, `fixture_factorable`, `constant_report_collides`, `decoder_off_image_not_unique` in `ComponentReports` | Arbitrary types; decoder on the realized image. Codomain membership is part of the type, not a separate premise. |
| DP-6 | `glue_exists_unique`, `compatible_of_restricts`, `not_compatible_iff_witness`, `empty_cover_glues`, `CoverPresheaf.restriction_matches`, `existence_failure_zero_extensions`, `uniqueness_failure_two_extensions`, `CoverPresheaf.every_matching_extends_iff` in `ComponentReports` | Total functions on a family of subsets; presheaf controls only on the two-set cover of a two-point carrier. |
| DP-2 | `Pseudometric.zero_equivalence`, `Pseudometric.well_defined_iff`, `Pseudometric.separated_iff`, `indiscrete_quotient_singleton`, `fiber_diameter_le`, `strict_gap_forces_equivalence`, `equality_threshold_countermodel`, `worked_example_distances` in `ComponentReports` | Rational pseudometrics on arbitrary carriers; the gap hypothesis is supplied, not computed. |
| DP-3 | `lower_bound_le_raw`, `quot_le_raw`, `countermodel_raw`, `countermodel_quot`, `countermodel_zero_tests`, `countermodel_values_differ`, `weighted_countermodel` in `ComponentRepair` | General weak duality from admissibility of `u = 0`; the one-dimensional countermodel and the `(2,3)` weights. |
| DP-4 | `colNorm_ge`, `some_column_ge_four_thirds`, `uniform_column_norm`, `repaired_example_norm`, `example_distance_to_R`, `example_ratio`, `planar_control` in `ComponentRepair` | Rank-one projectors `e aᵀ` on `ℓ¹³` only; operator norm read as maximum column norm (not formalized). |
| DP-5 | `inv_start`, `inv_step`, `inv_iter`, `width_step`, `step_nested`, `width_iter`, `root_in_bracket`, `mid_close`, `negative_endpoint_control`, `table_row1`..`table_row6`, `table_iter6`, `start_two`, `nat_sq_two_descent`, `no_rational_sqrt_two` in `ComponentCompletion` | Rational bisection. Empty rational intersection of the nested brackets needs an Archimedean step that is not formalized. |
| DP-9 | `pauli_relations`, `single_qubit_minus_x`, `single_qubit_plus_x`, `single_qubit_minus_x_not_symmetric`, `sos_identity`, `sos_factors_symmetric`, `chshBs_table`, `bs_quad_le`, `bs_quad_bell`, `deterministic_chsh`, `pr_box_not_deterministic` in `ComponentQuantum` | Integer tables and the quadratic form of `Z⊗Z + X⊗X` on `Rat⁴`; the scale `√2` and the complex expectation `2 + 2i` are not formalized. |
| DP-8 | `choi_transpose_negative`, `choi_transpose_tp`, `leading_minor_trap`, `kraus_h_orthogonal`, `three_copies_complete`, `mod_three_descent` in `ComponentQuantum` | Separating controls only; the PSD/principal-minor/LDL equivalence and Choi–Kraus equivalence are not formalized. |
| DP-7 | `coefficient_relax`, `coefficient_relax_iff`, `coefficient_relax_fails_at_one`, `half_slope_window`, `envelope_monotone`, `vertex_value`, `envelope_relax`, `replay_k2`, `replay_k3`, `sine_enclosure_comparison`, `field_control_square`, `correlated_control_normalization`, `time_dependent_control` in `ComponentQuantum` | Exact envelope algebra and integer controls. Commutator support counting, trace-norm duality, the Taylor remainder and the sine enclosure itself are analytic residuals. |

```

## `atlas/archive/070_witnessed_difference_programme/lean4/historical_axiom_report_202.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/historical_axiom_report_202.txt`
- sha256: `7cbac677f6b58f0d84fcd8cc79cb07add13f9ce8f02bf6a73b3adf47a8c38d25`
- words: 1405

```text
The Witnessed Difference Programme — theorem-level Lean axiom report
Date: 2026-10-05
Toolchain: Lean (version 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Build command: lake build
Census command: lake build WitnessedDifference.AxiomReport
Axiom report count: 202
Allowed dependencies: Classical.choice, Quot.sound, propext

'WitnessedDifference.Symmetry.invariant_point_forces_all_equal' depends on axioms: [propext]
'WitnessedDifference.Symmetry.no_fully_invariant_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Symmetry.invariant_set_empty_or_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Symmetry.no_invariant_oriented_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PrimitiveDifference.parity_left' depends on axioms: [propext]
'WitnessedDifference.PrimitiveDifference.parity_right' depends on axioms: [propext]
'WitnessedDifference.PrimitiveDifference.parity_separates_marks' depends on axioms: [propext]
'WitnessedDifference.Cochain.triangle_d1_d0' does not depend on any axioms
'WitnessedDifference.Retention.encode_retain' does not depend on any axioms
'WitnessedDifference.Retention.retain_idempotent' does not depend on any axioms
'WitnessedDifference.ObserverPacket.report_reaccessible' does not depend on any axioms
'WitnessedDifference.ObservationReceipt.report_reaccessible' does not depend on any axioms
'WitnessedDifference.AcceptedObservation.status_ne_refuse' depends on axioms: [propext]
'WitnessedDifference.AcceptedObservation.status_ne_reject' depends on axioms: [propext]
'WitnessedDifference.acceptance_does_not_entail_authority' depends on axioms: [propext]
'WitnessedDifference.presentation_blind_spot' does not depend on any axioms
'WitnessedDifference.MeasurementPacket.calibration_chain_nonempty' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.every_calibration_step_documented' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.uncertainty_fields_nonnegative' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MeasurementPacket.report_and_result_reaccessible' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FinitePath.append_assoc' does not depend on any axioms
'WitnessedDifference.FinitePath.duration_append' depends on axioms: [propext]
'WitnessedDifference.FinitePath.duration_potential' does not depend on any axioms
'WitnessedDifference.FinitePath.exact_duration_path_independent' does not depend on any axioms
'WitnessedDifference.Probability.normalizedMultiplicity_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Probability.sum_normalizedMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.History.decomposeAt_reconstruct' does not depend on any axioms
'WitnessedDifference.History.historyWeight_append' depends on axioms: [propext]
'WitnessedDifference.Routing.outside_profile_ne_refuted' does not depend on any axioms
'WitnessedDifference.Routing.route_outside_profile' does not depend on any axioms
'WitnessedDifference.Routing.route_refuted' does not depend on any axioms
'WitnessedDifference.Routing.refuted_route_requires_profile' depends on axioms: [propext]
'WitnessedDifference.Descent.function_descends_iff_fiber_constant' depends on axioms: [Classical.choice]
'WitnessedDifference.constitutiveOrder_trans' does not depend on any axioms
'WitnessedDifference.constitutiveOrder_irrefl_of_m3' does not depend on any axioms
'WitnessedDifference.immediateSuccession_irrefl_of_m3' does not depend on any axioms
'WitnessedDifference.immediateSuccession_asymm_of_m3' does not depend on any axioms
'WitnessedDifference.constitutive_arrow_under_closed_witness_free_admission' does not depend on any axioms
'WitnessedDifference.chain_k11_rank_strictly_increases' does not depend on any axioms
'WitnessedDifference.chainPacket_m3' does not depend on any axioms
'WitnessedDifference.chain_alpha_constitutively_precedes_gamma' does not depend on any axioms
'WitnessedDifference.chain_constitutive_order_separates_immediate_succession' does not depend on any axioms
'WitnessedDifference.lsum_mul_right' does not depend on any axioms
'WitnessedDifference.holonomy_telescope' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.coboundary_trivial_holonomy' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.im_d0_subset_ker_d1' does not depend on any axioms
'WitnessedDifference.nat_lsum_example' depends on axioms: [propext]
'WitnessedDifference.discrete_difference_supports_integer_permutation_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.import1_unforced' does not depend on any axioms
'WitnessedDifference.import2_unforced' does not depend on any axioms
'WitnessedDifference.import3_unforced' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.import4_unforced' does not depend on any axioms
'WitnessedDifference.import5_unforced' depends on axioms: [Quot.sound]
'WitnessedDifference.import6_unforced' does not depend on any axioms
'WitnessedDifference.import7_unforced' does not depend on any axioms
'WitnessedDifference.import8_unforced' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.quantum_reconstruction_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.mk_repair' depends on axioms: [Quot.sound]
'WitnessedDifference.Obstruction.kappa_well_defined' does not depend on any axioms
'WitnessedDifference.Obstruction.kappa_mk' does not depend on any axioms
'WitnessedDifference.Obstruction.kappa_exact_sequence' does not depend on any axioms
'WitnessedDifference.Obstruction.closure_ratio_le_opnorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_ratio_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_charge_le_opnorm_mul_phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.closure_ratio_bound_of_infimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.mul_le_weight_mul_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.dual_certificate_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.matching_certificate_is_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.filled_triangle_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.observer_passivity_of_infimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Obstruction.induced_observer_norm_largest_passive' does not depend on any axioms
'WitnessedDifference.Obstruction.observer_exact_class_stays_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.observer_kernel_preorder' does not depend on any axioms
'WitnessedDifference.ObserverResolution.observer_same_kernel_equivalence' does not depend on any axioms
'WitnessedDifference.ObserverResolution.identity_observer_finest' does not depend on any axioms
'WitnessedDifference.ObserverResolution.zero_observer_coarsest' does not depend on any axioms
'WitnessedDifference.ObserverResolution.finest_iff_injective' does not depend on any axioms
'WitnessedDifference.ObserverResolution.coarsest_iff_constant' does not depend on any axioms
'WitnessedDifference.ObserverResolution.grammar_cardinality_bound' does not depend on any axioms
'WitnessedDifference.ObserverResolution.grammar_no_injective_visible_count_if_over_capacity' does not depend on any axioms
'WitnessedDifference.ObserverResolution.not_injective_fin_of_lt' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ObserverResolution.fin_collision_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.pigeonhole_resolution_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.grammar_observer_not_finest' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.PointedRelation.self_loop_countermodel' does not depend on any axioms
'WitnessedDifference.PointedRelation.empty_two_countermodel' does not depend on any axioms
'WitnessedDifference.PointedRelation.related_not_implies_distinct' does not depend on any axioms
'WitnessedDifference.PointedRelation.distinct_not_implies_related' does not depend on any axioms
'WitnessedDifference.PointedRelation.irreflexive_related_implies_distinct' does not depend on any axioms
'WitnessedDifference.PointedRelation.pointed_relation_independence' does not depend on any axioms
'WitnessedDifference.Descent.obstruction_empty_iff_fiber_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.obstruction_empty_iff_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.factor_unique_of_surjective' depends on axioms: [Quot.sound]
'WitnessedDifference.Descent.section_factorization_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.section_factorization_all_sections' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.presentation_descent_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Descent.retraction_defect_commutes' does not depend on any axioms
'WitnessedDifference.Descent.retraction_defect_comp_eq' depends on axioms: [Quot.sound]
'WitnessedDifference.Descent.ir_idempotent' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_mass_le_sublist' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.phi_le_of_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.restriction_phi_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.subdivision_residual_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComplexGrowth.subdivision_phi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Interference.sorkin_I2_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Interference.sorkin_I3_biadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.visible_classes_le_grammar' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.grammar_resolution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ObserverResolution.declared_family_order' does not depend on any axioms
'WitnessedDifference.PointedRelation.pointed_relation_independence_fin' depends on axioms: [propext]
'WitnessedDifference.Obstruction.closure_ratio_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.nonnegative_weights_force_permutations' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.preservesStates_iff_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.perm_of_stochastic_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.reversible_iff_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.permutation_update_relabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.permutation_isometry_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.signed_weights_break_the_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.unitary_package_is_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.unitary_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_is_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_unitary_preserves_readout_fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.gaussian_run_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.classical_corner_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.hadamard_similitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.hadamard_not_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.pythagorean_rotation_separates_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalCorner.half_mixer_separates_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.marginal_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.compatible_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_global_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.not_noncontextual_of_strongly' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.exists_list_of_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.sum_freq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_eq_freq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_eq_of_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_mapPacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_eq_inr_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_succeeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.adapt_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.exists_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.freq_restrictTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.noncontextual_of_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.noncontextual_iff_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_le_two_of_noncontextual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prWeight_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prBox_stronglyContextual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_prBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.prBox_signed_not_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.chsh_le_two_of_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Empirical.pr_box_packet_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.backs_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.PacketAdapter.measurement_packet_adapter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.support_is_backed_by_accepted_packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.recalibration_is_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.what_survives_the_adapter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.every_model_is_a_packet_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.evaluator_is_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.PacketAdapter.contextuality_is_a_missing_global_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.stochastic_updates_are_mixtures_of_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.mixture_of_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.Instrument.law_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.Instrument.law_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ClassicalPackage.classical_package_and_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.tolerant_adapter_signature' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.adaptTol_zero_iff_adapt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.tolerant_of_within' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.adaptTol_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.exists_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ToleranceAdapter.two_context_tolerance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.locallyRecoverable_iff_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.dumpRight_not_recoverable' does not depend on any axioms
'WitnessedDifference.Composition.noSignalling_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.noSignalling_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.marginal_independent_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.presentation_commutes_with_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.composite_state_iff_joint_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.joint_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.Composition.no_signalling_does_not_force_the_local_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.common_phase_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseBlind_readout_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.holonomy_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.cross_eq_holonomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.readout_depends_on_cochain_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.gauge_invariance_does_not_select_the_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseU_no_square_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.no_rational_exponentiation' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.phaseU_zpow_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.AmplitudeBridge.exponentiation_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.sum_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prob_eq_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.ludersK_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.prepareK_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.same_effects' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.post_vectors_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.InstrumentAdapter.povm_does_not_determine_the_instrument' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/lake-manifest.json`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/lake-manifest.json`
- sha256: `3daaa1a2bc1b7036256eb5f5e3c5ba4fad5c15ed514c43495d37dcbb34a361fa`
- words: 213

```json
{
 "version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [
  {
   "url": "https://github.com/leanprover-community/mathlib4.git",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
   "name": "mathlib",
   "manifestFile": "lake-manifest.json",
   "inputRev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
   "inherited": false,
   "configFile": "lakefile.lean"
  },
  {
   "url": "https://github.com/leanprover-community/plausible",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
   "name": "plausible",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover-community/LeanSearchClient",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
   "name": "LeanSearchClient",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover-community/import-graph",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
   "name": "importGraph",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover-community/ProofWidgets4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
   "name": "proofwidgets",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"
  },
  {
   "url": "https://github.com/leanprover-community/aesop",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "4a174c490d8707121c4a9290800489f105d85e07",
   "name": "aesop",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover-community/quote4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
   "name": "Qq",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"
  },
  {
   "url": "https://github.com/leanprover/lean4-cli",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
   "name": "Cli",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.35.0",
   "inherited": true,
   "configFile": "lakefile.toml"
  }
 ],
 "name": "witnessed_difference",
 "lakeDir": ".lake",
 "fixedToolchain": false
}

```

## `atlas/archive/070_witnessed_difference_programme/lean4/PROVENANCE.md`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/PROVENANCE.md`
- sha256: `673b7b0c7a1c126a8c350d285f994bf4376ff29d9da7a6e0cd9752b47d6ad773`
- words: 788

```markdown
# Provenance

Authority effect: none.

The package was authored in CODA at commit
`a5371ca431eba6deb855662a505edff30723fe07`. No source was imported from the
sealed 19L57G1 repository.

The design was cross-checked against these live CODA sources at that commit:

- `coda_atlas/F000_finite/S000_primitive_difference_and_finite_obstruction/`
  `000_from_primitive_difference_to_finite_obstruction_calculus/lean4/`
  `FromPrimitiveDifferenceToFiniteObstructionCalculus/`
  `J011_minimal_publication.lean`, SHA-256
  `7ee3a63b154220f82b76a49a045ca074afa899f4d6a087bcb29c93cd0698d6f4`.
- `atlas/papers/finite_obstruction_calculus/`
  `006_primitive_axiomatics/lean4/foc000_l000_05_observer_passivity.lean`,
  SHA-256
  `02dddd6ecf7102dea95af07c24f7177364be65a31d0592e9eefcf58b49d827d1`.
- `atlas/papers/finite_obstruction_calculus/`
  `006_primitive_axiomatics/lean4/`
  `foc000_l000_06_finite_observer_family_poset.lean`, SHA-256
  `55325d1ca13b3951062c4999a6a26e05927581edf6d92ce41449ead5ff81a39d`.

Only mathematical ideas and scope boundaries were adapted. Module names,
structures, theorem statements, and proof terms in this package are newly
authored. The provenance links do not upgrade any programme claim.

## 2026-09-29 absorption of the primitive-axiomatics Lean core

`WitnessedDifference/Obstruction.lean` and
`WitnessedDifference/ObserverResolution.lean` were written when the sibling
package `006_primitive_axiomatics` (v2.10.0) was absorbed into this monograph.
They adapt the following source files, read at repository commit
`c11b2da09b3d333013553d621ba5689d2e67aa49`:

| Source file (`006_primitive_axiomatics/lean4/`) | SHA-256 | Disposition |
| --- | --- | --- |
| `KappaWellDefined.lean` | `b6b1ff8d7251ff14bae3ce767272ec1735503225bafdf114f3f51e7b4f30465c` | restated, and lifted to the quotient by the repair relation |
| `ExactSequence.lean` | `20619aaa97b3f72c1edff8edd56af1782e7be4347038151d3761f5eb36706dbe` | replaced: the source proved kernel/range exactness for an arbitrary function; the new theorem is stated on the quotient by the repair relation |
| `ClosureRatioBound.lean` | `bfb78023ffcd4bc3b3fcdfe9048120823bc8c9a8ac330189de4d7f5665d1ea5e` | replaced: the source used natural-number floor division; the new theorems use ℚ and derive the bound from the infimum property |
| `ObserverPassivity.lean` | `be8f6e6cea9b8d3036b70c3a233ad7363e0cb605bc294f86afbb91a9ac03ad59` | restated; still close to packaged, because the fiber lower bound is a hypothesis |
| `ObserverFamilyPoset.lean` | `2aa56f40024aa1dd0bd8e5656c2820cb97f494535fad116a7f2449070986903a` | ported; finest and coarsest theorems added |
| `GrammarBound.lean` | `59e633cf80f6745105f7d812b9915e9d6354a2324355cac939dfdfb0cf7efc8e` | ported; alias theorems dropped |
| `TriangleReplay.lean` | `c60898ce870f1277974ed8118cf7fe7dfefeb5e5798ed21eee4f7f1db39021a0` | replaced: the source quantified over ℤ potentials; the new theorem quantifies over ℚ and derives the lower bound from the dual-certificate lemma |

`ConstructorIncrement.lean` (initiality and reflective completion) was not
ported. Its topic is the open routing and refinement interface (CH04-O01).

## 2026-09-29 absorption of six genesis-alpha papers

`WitnessedDifference/PointedRelation.lean`, `ComplexGrowth.lean`, and
`Interference.lean`, and the additions to `Descent.lean`, were written for the
rows absorbed from papers 012, 015, 003, 035, 020, and 007 under
`../../000_genesis_alpha_program/`. The directories of 012, 015, 003, and 020
were later removed from the tree; the files named below remain readable at
commit `c11b2da09b3d333013553d621ba5689d2e67aa49`. None of those papers' Lean
was copied:

- 007's `lean4/PaperTwo/PrimDiff.lean` (SHA-256
  `cc7c0c0b86691058161ec032a0aa11b0ebc52873f7756a05775c55b73ef9714b`) was read for
  the pointed-relation countermodels; `PointedRelation.lean` restates them
  without its framing, and nothing here depends on the external study it
  describes.
- 035's Lean was judged packaged over natural numbers, 012's cited files were
  unrelated to its claims, and 003's cited theorems live in an unpinned external
  repository; none was ported.
- The Sorkin identity in `Interference.lean` is a clean-room statement for any
  additive operation and biadditive readout, broader than the Gaussian-integer
  instance the 003 paper cited.

## 2026-09-29 classical corner

`WitnessedDifference/ClassicalCorner.lean` is newly authored and is the only
module that imports Mathlib. It uses Mathlib's `Equiv.Perm.permMatrix`,
`GaussianInt` (`Zsqrtd (-1)`) with its norm lemmas, and
`QuadraticAlgebra ℚ (-1) 0` for ℚ(i). No source was copied. The repository's
finite quantum mechanics workspace was read for context at
`lean4/quantum_mechanics/H003ReversibilityGate.lean` and
`H006PermutationUnitary.lean`: H006 shows that the map `(u, v) ↦ (i v, i u)`
over `GaussianInt` preserves the form without being a report bijection, and
`unitary_package_is_classical` classifies that envelope (every such map is
monomial). Nothing here depends on that workspace.

## 2026-09-29 packet adapter

`WitnessedDifference/EmpiricalModel.lean` and
`WitnessedDifference/PacketAdapter.lean` are newly authored. The empirical
models, global sections, and strong contextuality follow the definitions of
Abramsky and Brandenburger (REF-QM-001 in `../docs/references.md`), restated
for rational weights on a cover given as a family of finite sets. The PR box
and its signed global section were computed for this package. No source was
copied.

## 2026-09-30 quantum route

`WitnessedDifference/ClassicalPackage.lean`, `ToleranceAdapter.lean`,
`Composition.lean`, `AmplitudeBridge.lean` and `InstrumentAdapter.lean` are newly
authored for the rows `WDP-CH18-P07`, `WDP-CH18-P08` and `WDP-CH19-P06` through
`WDP-CH19-P14`. The mixture decomposition of a stochastic update, the tolerant
adapter and its two-context repair, the injective-tagging and bilinear-form
statements, the gauge descent of phase-blind readouts, the rational-phase
obstruction, and the qubit instrument adapter were derived for this package.
The definitions follow standard finite-dimensional sources only where the text
cites them (Abramsky and Brandenburger for empirical models, REF-QM-001). No
source was copied.

## 2026-09-30 absorption of eight genesis-alpha papers

No Lean was written or ported for the rows absorbed from papers 004, 005, 006,
008, 009, 010, 011, and 022 under `../../000_genesis_alpha_program/`; their
twelve new rows carry prose evidence only and appear in `claim_map.md` as
prose-only or nonclaim rows. The sources' Lean was read for provenance: 006's
modules are vendored copies of the external Genesis study, which the atlas
rules exclude; 009's single-triple curvature module and 011's cycle modules
prove narrower statements than CH16-P05 and CH11-P02; and 004 and 005 cite
Lean in an external repository at a commit other than the required tag. The
directories were removed from the tree after absorption; their files remain
readable at commit `fd5da94dbebe2702c9a10b3577a64005db3dbf7a`.


```

## `atlas/archive/070_witnessed_difference_programme/lean4/README.md`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/README.md`
- sha256: `435fc530b023d7299187870b19b6a8ff50b9d1b28276a3e392525fe70a12e69d`
- words: 1778

```markdown
# WitnessedDifference Lean package

Current audit scope (2026-10-08): 50 core-only modules and 691 selected declaration reports were replayed under Lean 4.33.1; 25 additional named module compilations include overlaps with that set. Counts below describe their dated receipts. Fresh compilation of the full Mathlib-backed root remains unverified because the pinned cache download is blocked in this environment. Source review and historical receipts are not a substitute for that build.

This package mechanizes a bounded finite spine for the witnessed-difference
programme. It separates primitive difference, observation, measurement,
succession, normalized finite multiplicity, history decomposition, and relative
status routing.

It does not prove quantum reconstruction, phenomenology, continuum time, Born
uniqueness, or cosmogenesis. Those topics occur only as labels in the `OPEN` and
`NONCLAIM` namespaces.

## Toolchain and build

The package pins Lean `v4.33.1` and one dependency: Mathlib at revision
`0df444a360eaa60ab8c11dca51a86af692955474`, the pin used by the repository's
`lean4/quantum_mechanics` and `lean4/research_programs/mub6` workspaces.
`WitnessedDifference.ClassicalCorner`, `WitnessedDifference.EmpiricalModel` and
the five modules of the quantum route (`ClassicalPackage`, `ToleranceAdapter`,
`Composition`, `AmplitudeBridge`, `InstrumentAdapter`) import Mathlib, and
`WitnessedDifference.PacketAdapter` imports `EmpiricalModel` together with the
core `Measurement` module. The separate `PresentationCompletion` module
imports Mathlib metric completion; its own axiom report is outside both
historical roots and the core-only finite spine. The other modules described
in the historical graph use Lean core only, and rationals there are core `Rat`. Lake writes build products
to the short local directory `b/`; no generated cache belongs in the source
package.

``​`text
lake exe cache get
lake build
lake env lean WitnessedDifference/AxiomReport.lean
``​`

On Windows, Lean's tools cannot open paths longer than 260 characters. This
package sits about 150 characters deep in the repository, so Mathlib's nested
build paths overflow when it is built in place. Build from a copy at a short
path instead:

``​`powershell
robocopy . C:\lk\r\lean4 /E /XD .lake b
Push-Location C:\lk\r\lean4
lake exe cache get
lake build
Pop-Location
``​`

A `subst` drive or a junction does not help, because Lake resolves it back to
the long path.

The default target has two roots: `WitnessedDifference` and
`WitnessedDifference.AxiomReport`. The latter prints the axiom dependencies of
the 202 selected principal theorems listed in it, not of every declaration.

## Module order

1. `Core` imports only Lean core (`Init`).
2. `Symmetry` and `Difference` depend only on `Core`.
3. `Observer` depends on `Difference`.
4. `Measurement` depends on `Observer`.
5. `Succession`, `Probability`, `Routing`, `Descent`, `Boundaries`,
   `SemiringTransport`, `Obstruction`, `ObserverResolution`,
   `PointedRelation`, and `Interference` depend on `Core`.
6. `QuantumImports` depends on `Core` and `Difference`.
7. `History` depends on `Succession`.
8. `ComplexGrowth` depends on `Obstruction`.
9. `ClassicalCorner` and `EmpiricalModel` import Mathlib and nothing from this
   package, so the core notations (`ℚ`, `∅`, `∑`, `≃`) never meet Mathlib's in
   those files.
10. `PacketAdapter` depends on `EmpiricalModel` and `Measurement`. It is the one
    file where the core and Mathlib notations meet, so it writes `Rat`, never
    uses `∅`, and names Mathlib's `Fintype` as `_root_.Fintype`.
11. `ClassicalPackage` depends on `ClassicalCorner` and `EmpiricalModel`;
    `ToleranceAdapter` on `EmpiricalModel`; `Composition` on `ClassicalPackage`
    and `EmpiricalModel`; `AmplitudeBridge` on `ClassicalCorner` (for the
    Gaussian rationals `GaussRat`); and `InstrumentAdapter` on `AmplitudeBridge`
    and `EmpiricalModel`. All five import Mathlib and none imports a core-only
    module, so the notations never meet.
12. The package root imports the public modules; `AxiomReport` imports the root.

This graph is acyclic. Definitions and theorem hypotheses carry all assumptions;
the package declares no custom axioms.

## Standalone finite derivation supplement

The 2026-10-04 faithful-representation increment adds
`FaithfulRepresentation` and `FiniteConstraintRepresentation`: 46 audited
declarations for original-goal transport, solution coverage, fair search,
shared-fuel re-entry, constraint gluing and constructive finite enumeration.
Before the Appendix S increment, the combined standalone spine had **31 modules and 454 audited
declarations**, all checked with Lean 4.33.1. Use the pinned toolchain's
binary explicitly, or invoke the harness from this `lean4` directory so
the elan wrapper selects the correct version. These results model the stated
mathematical interfaces; they do not formally verify the Python checker.

At the 2026-10-02 checkpoint, the independent `WitnessedDifference.FiniteDerivations` import root combined 27 core-only modules from Appendices H–L and the bridge supplements, with 379 audited declarations. `scripts/verify_finite_derivations.py --lean /path/to/lean-4.33.1` compiles the current spine in an external scratch directory and verifies source-bound axiom receipts. Use `--write` only when intentionally refreshing those reports. The whitelist is Classical.choice, propext and Quot.sound; compilation errors or admitted proofs fail the check.

These modules have partial canonical bindings in claim_map.md. They do not extend the historical 202-theorem Mathlib census or formalize all analytic, probabilistic, tensor, Kraus/trace, simplex or enumeration arguments. Complete arguments and exact native/Python evidence are in Appendix J and docs/derivation_review.md. The historical package root remains separate from this standalone import spine.

The source-bound completion adds ObserverAdapterCompleteness (34 selected declarations), OriginalGenesisObserver (54), and PolicyObserverAdapter (8). Their algebraic/whole-history criteria are proved at the stated types; source custody, native transducer correctness and the complete operator-analysis theorem remain separately bound evidence.

The later `PrimitiveAdmissionFloor` and `CochainTransport` modules add twelve selected declarations about protected cuts, nonselection, commuting maps and explicit homotopies. Their hypotheses and remaining source obligations are recorded in [the admission and transport supplement](../docs/primitive_admission_and_transport.md).

`Source25PairTransport` adds ten selected declarations proving exact
matrix/fiber aggregation and equality of the declared partial execution
formulas at all finite history lengths. Concrete Python/Rust custody,
sorting and storage correspondence remain separately audited in the
[source execution supplement](../docs/source_execution_refinement.md).

`AdmissionCount` adds twelve selected declarations for COUNT aggregate
step/run laws and the exact minimum n+sum(r+s)+2*sum(leftovers). Its
cellwise realization, canonicalization and concrete source/native comparison
have distinct scopes in the [admission execution supplement](../docs/admission_execution_refinement.md).

`PrimitiveContextFloor` adds eleven selected declarations for actual
one-instance profiles and their requirement-cover criterion, over arbitrary
carriers and finite tuples. The item-shape classification, minimum-cover
optimization and concrete programs have separate scopes in the
[primitive execution supplement](../docs/primitive_execution_refinement.md).

`RootGaugeNormalization` adds sixteen selected declarations for root-loop
preservation, complete integer gradient equality, idempotence, loop/pair/
cycle preservation, the complete ascending obstruction criterion at all
finite sizes, raising and pullback/re-normalization. Its orbit enumeration,
raw programs and source correspondence have separate evidence scopes in
the [raising-result supplement](../docs/gauge_result_refinement.md).

`MarkedGaugeTransport` adds nineteen selected declarations for cyclic
diagnostics, fixed-mark gradient classification, balance descent and the
actual raw source AddTerm/Identify formulas. Its concrete countermodels
prove that those edits need not descend to result marks and can change
future balance answers. The [marked-result supplement](../docs/marked_result_refinement.md)
separates that formal scope from written orbit completeness and finite
original/native program comparison.

## Certified progress and belief-game quotients

`CertifiedProgress` adds 23 selected declarations for reachability, losing traps,
ranked certificates and exact upper/lower rational budget laws.
`BeliefGameQuotient` adds 16 for two-sided reachability/budget transport,
optional-action monotonicity, a constructive finite greatest stable relation,
and preservation of equivalence from an equivalence seed. Their source-bound
axiom receipts are [progress](certified_progress_axioms.txt) and
[quotient](belief_game_quotient_axioms.txt).

The preceding recorded core-only import spine checked **49 modules and 670 selected
declarations** with Lean 4.33.1 (2026-10-06, run from a short-path copy because
the worktree path exceeds Lean's Windows path limit). The historical Mathlib
census is separate. `GuardedHistoryCoherence` (10 declarations, axioms
`propext` and `Quot.sound`; [receipt](guarded_history_coherence_axioms.txt))
checks the two local inputs of Appendix P.20: moving a helper event earlier
preserves every guarded run and its final state, with the single-key count
kernel as the instance; and a cochain closed on the declared faces is
unchanged by backtrack and face moves. The simple-connectivity argument of
P.20 is a written proof and has no Lean counterpart here.
The [supplement](../docs/certified_progress_proof_and_evidence.md) distinguishes
written horizon and block-count proofs from the formal certificate/transport
laws and concrete Python tests. No Python program or native Rust binding is
claimed verified by these Lean models.

## Generative histories and additive tensor completion

`GenerativeHistoryCompression` adds 16 selected declarations for free typed
histories, deterministic transition replay, the greatest two-sided
question-preserving contextual congruence, quotient composition and the
derived endpoint-boundary law.

`AdditiveTensorCompletion` adds 12 selected declarations for the unique fold
from finite commutative alternatives, the free signed group and Grothendieck
extension, canonical biadditive extension, and universal tensor
factorization/uniqueness. Its tensor object is algebraic over free abelian
groups. It does not formalize scalar selection, dagger, positivity, Hilbert
completion or probability readout. The source-bound receipts are
[generative history](generative_history_compression_axioms.txt) and
[additive tensor](additive_tensor_completion_axioms.txt).

`DaggerObserverPairing` adds 12 selected declarations for involutive additive
dagger extension, componentwise tensor dagger, exact integer Gram positivity,
the equality between the Gram self-null space and observer kernel, and two
nonselection theorems. Its [axiom receipt](dagger_observer_pairing_axioms.txt)
records only `propext` and `Quot.sound`. It does not select the involution,
observer, positive form or complex structure.

`FiniteHermitianization` adds 17 selected declarations binding
GEN-WDP-62/63. A supplied rational-linear $J$ with $J^2=-I$ defines the exact
Gaussian-rational scalar action. When $J$ is skew-adjoint for a supplied
positive-semidefinite rational form, the constructed pairing is conjugate
symmetric, sesquilinear and positive on the diagonal, and its radical equals
the real-form radical. The concrete rational plane is positive definite. A
second admitted orientation on the same form establishes nonselection of $J$.
The [derivation](../docs/derivations/finite_hermitianization_derivation.md) and
[axiom receipt](finite_hermitianization_axioms.txt) separate this finite
algebraic carrier from complex completion, state/effect cones, Born readout,
dynamics and physical interpretation.

`FiniteStateEffectReadout` adds 13 selected declarations binding
GEN-WDP-64/65's constructive side. In the exact two-dimensional
Gaussian-rational class, it establishes the trace/Gram-factor numerator identity,
Frobenius positivity, partition of state mass by a complete binary factor
pair, rational normalization and the unit-interval bound. The sharp basis
fixture is constructive. The [derivation](../docs/derivations/finite_state_effect_readout_derivation.md)
and [receipt](finite_state_effect_readout_axioms.txt) keep this formal state and
effect certificate class distinct from readout uniqueness, physical
interpretation, process dynamics, Bell assumptions and continuum claims.

`FiniteProcessComposition` adds 12 selected declarations for the constructive
side of GEN-WDP-66–68. Complete binary process factors partition state mass,
sequential branch factors compose in operator order, and a supplied unitary
factor preserves mass and is reversible. The exact bit-flip fixture establishes
basis transport and round trip. The
[derivation](../docs/derivations/finite_process_composition_derivation.md) and
[receipt](finite_process_composition_axioms.txt) keep this finite algebraic
model separate from process selection, outcome semantics, subsystem
realization, approximate gate synthesis, Bell locality and universal quantum
computation.

## Separate metric presentation completion

The R12 increment is registered in the finite spine:
`CertifiedPreservers` (17 selected audits),
`RationalUnitaryReachability` (six), and
`ProjectiveFrameRigidity` (three). Their
[bindings](claim_map.md#preserver-supplement-bindings) and source-bound
receipts distinguish exact theorem scopes, the explicit two-squares
premise, and partial classification/uniqueness coverage.
This does not change the separate metric-completion result below.

`WitnessedDifference.PresentationCompletion` formalizes Appendix O.1 for
arbitrary source types, metric presentations and metric answers, with explicit
complete answers for recovery. It establishes image factorization, unique uniformly
continuous recovery on the actual image's completion, and commuting completed
maps when the source presentation is uniformly continuous.

``​`text
lake build +WitnessedDifference.PresentationCompletion +WitnessedDifference.PresentationCompletionAxiomReport
lake env lean WitnessedDifference/PresentationCompletionAxiomReport.lean
``​`

These targets were built separately on 2026-10-03 in an isolated short-path
copy using existing local vendors at every declared manifest revision and
offline cached dependencies. The fifteen selected declarations have axiom
union Classical.choice, propext and Quot.sound, without admitted proofs or
custom axioms. This is classical existence, not effective construction. The
total `Completion.extension` construction has an agreement theorem here only
under relative query control. The module does not formalize character duality,
Haar integration, field operations or physical continuum transport.

The historical default root, 202-theorem report and separate 29-module,
408-declaration finite census are unchanged. A scoped target success does
not report a fresh full-package build.

```

## `atlas/archive/070_witnessed_difference_programme/lean4/VERIFICATION.md`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/VERIFICATION.md`
- sha256: `c075579a5f7847662ca295b026f90a9d7bd289ea1c9d41f104af1d9711b785d6`
- words: 1034

```markdown
# Lean verification receipts

Current audit scope (2026-10-08): 50 core-only modules and 691 selected declaration reports were replayed under Lean 4.33.1; 25 additional named module compilations include overlaps with that set. Counts below describe their dated receipts. Fresh compilation of the full Mathlib-backed root remains unverified because the pinned cache download is blocked in this environment. Source review and historical receipts are not a substitute for that build.

## Core-only supplement recorded on 2026-10-02

The separate `FiniteDerivations.lean` spine has twenty-seven modules and 379 selected
declaration reports from the recorded 2026-10-02 replay. The source-bound
`*_axioms.txt` files bind each module's complete SHA-256 and compiler output.
Run `python scripts/verify_finite_derivations.py --lean /path/to/lean-4.33.1`
from the paper directory to recheck them and the combined import spine.
This does not require Mathlib and is not part of the default historical root.

That recorded package contained 57 `.lean` sources (the lakefile, root and 55
modules), including this independent spine. Claim coverage is stated in
`claim_map.md`: 29 exact theorem rows, one exact definition row, and partial or
absent whole-row bindings elsewhere. The register at that revision had no open rows;
the five separate Genesis bridge obligations remain open.

## Historical Mathlib-backed receipt

Everything below records the 2026-09-30 replay against its then-current source
set. Its counts, open-row statuses and hashes are historical. They do not
describe the enlarged package or certify later edits. The default `lake build`
and `AxiomReport.lean` retain this 202-selected-theorem audit surface; they do
not import the independent core-only spine above.

**Replay date:** 2026-09-30

The package now depends on Mathlib, so it was not built in place: on Windows
Lean's tools cannot open paths longer than 260 characters, and Mathlib's nested
build paths overflow at this package's depth (see `README.md`). The sources in
this directory were copied to `C:\lk\r\lean4` and the following commands were
run there:

``​`text
lake exe cache get
lake build
``​`

Both exited 0. `lake exe cache get` unpacked the Mathlib build from the local
cache (no download), and `lake build` completed 8734 of 8734 jobs, including
every module of this package. `axiom_report.txt` was then written by
`capture_axiom_report` in `verify_deposit.py` (the function that
`scripts/capture_axiom_report.py` calls), with the copy as its package root.
It ran `lake build WitnessedDifference.AxiomReport`, which printed one report
for each of the 202 selected theorems, all within the whitelist.
`verify_deposit.py --lean` checks that the packaged file equals a fresh
capture; on Windows it has to be run from a short-path copy of the package.

## Pinned environment

- Lean: `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Lake: `5.0.0-src+819816b`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`, with the transitive
  pins recorded in `lake-manifest.json`. `ClassicalCorner.lean`,
  `EmpiricalModel.lean` and the five modules of the quantum route
  (`ClassicalPackage.lean`, `ToleranceAdapter.lean`, `Composition.lean`,
  `AmplitudeBridge.lean`, `InstrumentAdapter.lean`) import it directly and
  `PacketAdapter.lean` through `EmpiricalModel.lean`.

## Audited surface

- 29 Lean source files (1 package file, 1 root module, 27 modules in
  `WitnessedDifference/`);
- 341 theorem and lemma declarations across the package, counted as
  line-initial `theorem` or `lemma` declarations, including attributed ones;
- 202 selected theorem reports audited in `AxiomReport.lean` and
  `axiom_report.txt`;
- theorem-dependency union strictly within `{propext, Classical.choice,
  Quot.sound}`;
- zero `sorry`, `admit`, custom `axiom`, `opaque`, or `unsafe` declarations in
  this package's sources (the scan skips `.lake/` and `b/`).

The claim map covers all 154 canonical IDs exactly once: 29 exact theorem
bindings, 1 exact definition binding, 52 narrower or prose-only rows, 26
definition rows without an exact declaration, 19 open rows, and 27 nonclaims.
This partition is deliberately not a claim of 154 formalized theorems.

## Changes since the previous receipt

Five modules were added for the quantum route, all importing Mathlib
(100 declarations, 38 reports): `ClassicalPackage.lean` (`WDP-CH18-P07`,
`WDP-CH18-P08`), `ToleranceAdapter.lean` (`WDP-CH19-P06`, `WDP-CH19-P07`),
`Composition.lean` (`WDP-CH19-P08` to `WDP-CH19-P10`), `AmplitudeBridge.lean`
(`WDP-CH19-P11`, `WDP-CH19-P12`), and `InstrumentAdapter.lean` (`WDP-CH19-P13`,
`WDP-CH19-P14`). Ten of the eleven rows are exact bindings; `WDP-CH19-P13` is
narrower than its row (see `claim_map.md`). The five open rows of the route stay
open, with `L:partial` milestones. No existing module changed.

`WitnessedDifference/EmpiricalModel.lean` (48 declarations, 26 reports) and
`WitnessedDifference/PacketAdapter.lean` (9 declarations, 8 reports) were
added. They bind the new rows `WDP-CH19-P02` through `WDP-CH19-P05` through the
bundle theorems `measurement_packet_adapter`, `what_survives_the_adapter`,
`every_model_is_a_packet_image`, and `contextuality_is_a_missing_global_table`.
`EmpiricalModel.lean` imports only the Mathlib files it uses rather than all of
Mathlib. No existing module changed.

Earlier: `WitnessedDifference/ClassicalCorner.lean` was added (28 declarations, 18
reports). It is the first module to use Mathlib, and it binds the new rows
`WDP-CH18-P02` through `WDP-CH18-P05` through the bundle theorems
`nonnegative_weights_force_permutations`, `signed_weights_break_the_corner`,
`unitary_package_is_classical`, and `classical_corner_ends`. The toolchain
moved from `4.34.0-rc1` to `4.33.1` to match the Mathlib pin; every earlier
module builds unchanged on it. The placeholder scan in `verify_deposit.py` now
skips ignored directories, since `.lake/packages` holds Mathlib's own sources.

Earlier: `Obstruction.lean` and `ObserverResolution.lean` were added when the
primitive-axiomatics package was absorbed (46 declarations, 27 reports).
`PointedRelation.lean`, `ComplexGrowth.lean`, `Interference.lean`, and
additions to `Descent.lean` were added for six genesis-alpha papers (29
declarations, 23 reports). A binding review then added five bundle theorems
(`closure_ratio_signature`, `declared_family_order`,
`visible_classes_le_grammar`, `grammar_resolution_bound`, and
`pointed_relation_independence_fin`) so that each exact row cites one
declaration, and demoted `WDP-CH04-P03` and `WDP-CH04-P06` to narrower
bindings. `PROVENANCE.md` records the sources.

## Source custody

Key source hashes at replay:

| File | SHA-256 |
| --- | --- |
| `claim_map.md` | `7fb35eacfdabc2295393392114445942bfd285fa717ae7926c327687eab68d82` |
| `lake-manifest.json` | `b510cb9ab3ed40df18961c35e42d8200323c573aeef837790371829619eb4727` |
| `lakefile.lean` | `3be662ff411d6898353588db6e3f44ef73730fc2b2ee4c28da1795748ca27394` |
| `lean-toolchain` | `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71` |
| `WitnessedDifference.lean` | `4c346f945f88cbf8b72c6b5b77145d4feb795ba405b9ccd235c9a7f3e14d1a92` |
| `WitnessedDifference/AmplitudeBridge.lean` | `f79384f95a7e40ef79b811bac420759e10fe14a6e5fc4a6adc721803fef8bd40` |
| `WitnessedDifference/AxiomReport.lean` | `45e865a1bef265e5ddc7d1faaee474d5f76344b3bd88b51d427d6b381d2e8b8e` |
| `WitnessedDifference/Boundaries.lean` | `7bfc5d3eb0250020dd92734904b0c479e53adb252f70dfac140ec72e5a74ef3e` |
| `WitnessedDifference/ClassicalCorner.lean` | `39bd730439833866e1b7fbcc2447a781e049fa97b96dfca26192065de650cd4e` |
| `WitnessedDifference/ClassicalPackage.lean` | `7c6ea42572903e2b4685ba2b5331e88037c5c5ba66473bd767b4280d8cfb5d11` |
| `WitnessedDifference/ComplexGrowth.lean` | `d4498f18026c76a2c58059864feb2238790ca87685160f34bd1bb5c0eabc72f6` |
| `WitnessedDifference/Composition.lean` | `f537e479ca3f5ab551855081a83ace36fe8c952dc25f18e3a9218f19639a5b41` |
| `WitnessedDifference/Core.lean` | `bd08fb973c8fd1b94b1b76e7f98801c264d719178904b15bcddde5693f2dbe96` |
| `WitnessedDifference/Descent.lean` | `06f7cc18fdbed3daf177f71300f15e5930fd87494b4d7d4275741c6da5c02a37` |
| `WitnessedDifference/Difference.lean` | `abfb3e960df69d6918e1d3a70a7e21466f4388f9a86ba8d3b7c581108b11e497` |
| `WitnessedDifference/EmpiricalModel.lean` | `e922d789bf8bf61d760b0bb2089805c375fe7c057764adf7132f8195477d5f6f` |
| `WitnessedDifference/History.lean` | `6f459972c8f30c66e56426536ef4aaa2d311824413bd49018151006f37479f72` |
| `WitnessedDifference/InstrumentAdapter.lean` | `2b1b2ca6fc05be538e5050ae77746c9d87d72d98f929fec619ec4ea6f9f410ad` |
| `WitnessedDifference/Interference.lean` | `a54c500fbbdbdfeb3ac20635d83aafb7769c80690d01376940e56d029ff6b190` |
| `WitnessedDifference/Measurement.lean` | `c706d9cb975117d887591d2180960e80a7756a4502705fda143977f55722f204` |
| `WitnessedDifference/Observer.lean` | `3f72931e70cf743db4b7a5b86bee85ba30d093aaa5ce3f0a1ee6cb17536b5ff1` |
| `WitnessedDifference/ObserverResolution.lean` | `f6370f844053f4d6b8330257d3769f94fcc679721827013120f1aec079cc0053` |
| `WitnessedDifference/Obstruction.lean` | `3d970ea9cc3ed97c56f7f002b31a96f5989e91bb2698f3785d887d9eb9369a22` |
| `WitnessedDifference/PacketAdapter.lean` | `3d6b236b2239d0e4fe6701b759a1faaed475defaea5c768c0b20a2b004d9b4a5` |
| `WitnessedDifference/PointedRelation.lean` | `2d36b5427b54767a391d0760ac563ea300c4e7381809c059610ad592bfa28fa5` |
| `WitnessedDifference/Probability.lean` | `6d7504e83609d7d6f0d877d9adcfda00012d048f4c4d3e45f13203906c631ba7` |
| `WitnessedDifference/QuantumImports.lean` | `6cff260525ac690f2cee6a8c6b0da565db64d70a671a00a9ffb2e90cd06ece7a` |
| `WitnessedDifference/Routing.lean` | `cd9087a9ef86a63ad055c7be4310ef2fbdba6f3470243cf6e16161f8bfc35e13` |
| `WitnessedDifference/SemiringTransport.lean` | `6d1e4e240c20a295404805e9e1403ea9879ad24226d4ba697a2cc83d8513315b` |
| `WitnessedDifference/Succession.lean` | `5713213024bcd74fdadfb0dd0895b5efb13b35cd198e6a0328f9ad83f0c93223` |
| `WitnessedDifference/Symmetry.lean` | `5cbc349795aa927aca9a850768d539bc478ab1cca8a7367b1f7458bed8260f90` |
| `WitnessedDifference/ToleranceAdapter.lean` | `abe26a0476952d63ce6b960eb206e74273042b5b1e2df4fc22339aa06bc7ce4f` |

`claim_map.md` changes whenever the claim map does, so its hash here describes
this replay only.

This is a local elaboration receipt, not hosted CI, a publication action, or a
mathematical audit of claims left open in `claim_map.md`.

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/additive_tensor_completion_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/additive_tensor_completion_axioms.txt`
- sha256: `88f8e3d804fbbf39738ba075cf658579e11b465b1b2868f66c520c47d039143a`
- words: 92

```text
Lean 4.33.1 standalone AdditiveTensorCompletion selected declaration audit
Source SHA-256: 28db31ab24507cbdf72e331f18d6e27e014414a0ba771b02c1d1b9e822145165
Declarations audited: 12
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.AdditiveTensorCompletion.alternativeLift_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.signed_is_difference' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.signedHom_eq_lift' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.grothendieck_extension' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.tensor_unit_unit' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.tensor_add_left' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.tensor_add_right' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.extendBinary_unit_unit' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.extendBinary_add_left' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.extendBinary_add_right' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.tensorFactor_factors' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdditiveTensorCompletion.tensorFactor_unique' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/admission_count_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/admission_count_axioms.txt`
- sha256: `215ae397dfe1a50fc234078b1f42c684a5bae932940f0520d239065cca908905`
- words: 97

```text
Lean 4.33.1 standalone AdmissionCount selected declaration audit
Source SHA-256: afac46155118d623a1caedf69c15d15bc4d01689dabcafc8fcd0579f24cbf771
Declarations audited: 12
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.AdmissionCount.every_step_potential_upper' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.every_step_mass_monotone' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.runs_compose' does not depend on any axioms
'WitnessedDifference.AdmissionCount.every_run_potential_upper' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.every_run_mass_monotone' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.from_empty_lower_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.build_terms' does not depend on any axioms
'WitnessedDifference.AdmissionCount.build_r' does not depend on any axioms
'WitnessedDifference.AdmissionCount.build_s' does not depend on any axioms
'WitnessedDifference.AdmissionCount.remove_r_block' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.build_target' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.AdmissionCount.potential_is_exact_aggregate_minimum' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/behavioral_quotient_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/behavioral_quotient_axioms.txt`
- sha256: `c24526a45820239897a8df2d82147012ad25f174f9e16b39a75f9a1bcf661b56`
- words: 188

```text
Lean 4.33.1 standalone BehavioralQuotient selected declaration audit
Source SHA-256: dadc5cfc0a983800a5fe7a8d7d008ae19ed6db497b3a3e24f22b59a42b7ef2fa
Declarations audited: 27
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.BehavioralQuotient.run' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.BehavioralEq' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.BoundedBehavioralEq' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.BehavioralState' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.behavioral_eq_observation' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.behavioral_eq_action' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.greatest_invariant_relation' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.bounded_zero_iff_observation' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.bounded_succ_iff' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.behavioral_eq_implies_bounded' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.stabilized_bounded_relation_iff_behavioral' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.behavioralSetoid' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.quotientAction' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.quotientObserve' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.quotient_run' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.quotient_word_observation' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.quotient_eq_iff_behavioral_eq' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BehavioralQuotient.unequal_classes_have_distinguishing_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BehavioralQuotient.comparisonMap' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.congruenceAction' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.congruenceObserve' does not depend on any axioms
'WitnessedDifference.BehavioralQuotient.comparison_preserves_readout' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.comparison_intertwines_action' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.comparison_commutes' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.comparison_surjective' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.comparison_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.BehavioralQuotient.quotient_is_observable' depends on axioms: [Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/belief_game_quotient_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/belief_game_quotient_axioms.txt`
- sha256: `2995fc5a623666a7583641d5b6e38037533b8c954d928fba56eb58f3a6fd9969`
- words: 128

```text
Lean 4.33.1 standalone BeliefGameQuotient selected declaration audit
Source SHA-256: 7693ecc7e46717f9fbc2fe79e256754dd94356f40cfa53664ca1da1c011c9b4a
Declarations audited: 16
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.BeliefGameQuotient.reach_transport' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.winning_transport' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.budget_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.achievable_budgets_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.optional_actions_preserve_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.compatible_mono' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.mem_refinePairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.strict_refinement_decreases_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.stabilized_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.stabilization_is_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.stable_refinement_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.coarsest_stable_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.BeliefGameQuotient.compatible_reflexive' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.compatible_converse' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.compatible_composition' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.BeliefGameQuotient.stable_seed_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/certified_preservers_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/certified_preservers_axioms.txt`
- sha256: `40c0c6766d40cada3467893b8462f8eeaed4ec6b6bbb3ded91bf39c3e081959a`
- words: 141

```text
Lean 4.33.1 standalone CertifiedPreservers selected declaration audit
Source SHA-256: 8b07fbf062e9d13822a900ab9effe10a9e0414ec8e46236ccdc05d5849773666
Declarations audited: 17
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.CertifiedPreservers.separation_residual_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.transition_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedPreservers.table_injective_iff_same_ray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.transition_scale_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.transition_representative_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.phase_has_unit_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedPreservers.phase_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.phase_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedPreservers.unit_norm_phase_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.equal_multiplier_iff_unit_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.rational_scalar_hom_two_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_selfadjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_zero_iff_zero_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_same_ray_at_positive_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedPreservers.projection_complement_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/certified_progress_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/certified_progress_axioms.txt`
- sha256: `ee30db507372a7928fcdebafead3311201e6b8611b1fef5edbfe955c88fc029a`
- words: 173

```text
Lean 4.33.1 standalone CertifiedProgress selected declaration audit
Source SHA-256: be612803b6c0c9df469384cf5c1d7bdffeb285f5545c8a21d87ead764378ea09
Declarations audited: 23
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.CertifiedProgress.reach_target' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.reach_step' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.reach_mono' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.finite_successor_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.winning_fixed_point' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.least_closed_region' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.trap_excludes_reach' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.trap_excludes_winning' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.losing_complement_is_trap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.loss_iff_trap_at_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.dead_end_is_losing_only_when_not_target' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.CertifiedProgress.rank_certificate_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.checked_partition_characterizes_winning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.budget_forgets_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedProgress.budget_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedProgress.OptimalCertificate.ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.optimal_upper_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedProgress.optimal_lower_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.CertifiedProgress.certificate_exact_optimality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.successful_terminal_cannot_be_stalled_loss' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.positive_upper_step_decreases_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.terminal_boundary_blocks_constant_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.CertifiedProgress.operating_savings_do_not_imply_setup_payback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/cochain_transport_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/cochain_transport_axioms.txt`
- sha256: `7d363f31bbd4e4f7d9bdfa914d0a2f534bc3de60d5d7932c4e7d5e51f34b1a90`
- words: 48

```text
Lean 4.33.1 standalone CochainTransport selected declaration audit
Source SHA-256: 4a2296b1e1b1d562eee052f12af43e4e491a3a13885b66e0c419f4cad99fceb9
Declarations audited: 4
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.CochainTransport.repair_transport' does not depend on any axioms
'WitnessedDifference.CochainTransport.composed_square' does not depend on any axioms
'WitnessedDifference.CochainTransport.retraction_reflects_repair' does not depend on any axioms
'WitnessedDifference.CochainTransport.homotopy_agrees_on_closed_classes' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/complex_tensor_balancing_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/complex_tensor_balancing_axioms.txt`
- sha256: `f4e9b94bce0d6ede6952d7bb2306ac4a6d7394d81c83939a3bc8d9418d0e2479`
- words: 102

```text
Lean 4.33.1 standalone ComplexTensorBalancing selected declaration audit
Source SHA-256: b360164d3aeef595ac9beb087a5e3ee5f54a65f58f1e5953229e045462030dfe
Declarations audited: 14
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.ComplexTensorBalancing.balance_section' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.twice_project_square' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_kernel_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.j_left_square' depends on axioms: [propext]
'WitnessedDifference.ComplexTensorBalancing.j_right_square' depends on axioms: [propext]
'WitnessedDifference.ComplexTensorBalancing.local_structures_commute' depends on axioms: [propext]
'WitnessedDifference.ComplexTensorBalancing.balance_intertwines_left' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_intertwines_right' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.twice_project_formula' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_annihilates_relation' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.kernel_is_relation_image' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_left_action' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_right_action' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComplexTensorBalancing.balance_associativity' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_completion_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_completion_axioms.txt`
- sha256: `c9127e7062f1f6843774b089dd5f240cff5a046a39f758a807bc45cb583ac4aa`
- words: 179

```text
Lean 4.33.1 standalone ComponentCompletion selected declaration audit
Source SHA-256: d44a91eba8febfb5d5ac5b2d038d46e56549d7c5c4b366e269f4dbaa0d1e4718
Declarations audited: 23
Compilation exit code: 0
Axiom union: Classical.choice,Quot.sound,propext

'WitnessedDifference.ComponentCompletion.inv_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.inv_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.inv_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.width_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.step_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.width_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.root_in_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.mid_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.negative_endpoint_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentCompletion.step_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.step_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.bracket_eq' does not depend on any axioms
'WitnessedDifference.ComponentCompletion.table_row1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row3' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row4' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row5' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_row6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.table_iter6' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.start_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.sq_mod_two' depends on axioms: [propext]
'WitnessedDifference.ComponentCompletion.nat_sq_two_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentCompletion.no_rational_sqrt_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_quantum_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_quantum_axioms.txt`
- sha256: `f42832fa9a4e8139bc43dc623209f1e78e68bfee479099f3db649e5d55aef5d6`
- words: 247

```text
Lean 4.33.1 standalone ComponentQuantum selected declaration audit
Source SHA-256: aef86c783f99a6f37b65256ccf40ddc18de551c2ecca7aefc7b11d9b2757625a
Declarations audited: 33
Compilation exit code: 0
Axiom union: Classical.choice,Quot.sound,propext

'WitnessedDifference.ComponentQuantum.pauli_relations' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_minus_x' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_plus_x' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.single_qubit_minus_x_not_symmetric' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sos_identity' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sos_factors_symmetric' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.chshBs_table' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.bs_quad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.bs_quad_bell' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.deterministic_chsh' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.pr_box_not_deterministic' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.choi_transpose_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentQuantum.choi_transpose_tp' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.leading_minor_trap' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.kraus_h_orthogonal' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.three_copies_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.sq_mod_three' depends on axioms: [propext]
'WitnessedDifference.ComponentQuantum.three_dvd_of_sq' depends on axioms: [propext]
'WitnessedDifference.ComponentQuantum.mod_three_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.coefficient_relax_fails_at_one' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.half_slope_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.envelope_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.vertex_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.envelope_relax' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.replay_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.replay_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentQuantum.sine_enclosure_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentQuantum.field_control_square' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.correlated_control_normalization' does not depend on any axioms
'WitnessedDifference.ComponentQuantum.time_dependent_control' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_repair_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_repair_axioms.txt`
- sha256: `b5d3a6358f973b9f5932d15e236dc1e70733340be34779eda11e791efc62f493`
- words: 145

```text
Lean 4.33.1 standalone ComponentRepair selected declaration audit
Source SHA-256: 8a30d7074caf0455b651ae74f24fb42f4441b0ea48717327cdd95dda422377aa
Declarations audited: 18
Compilation exit code: 0
Axiom union: Classical.choice,Quot.sound,propext

'WitnessedDifference.ComponentRepair.qabs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.le_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.neg_le_qabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.lower_bound_le_raw' does not depend on any axioms
'WitnessedDifference.ComponentRepair.quot_le_raw' does not depend on any axioms
'WitnessedDifference.ComponentRepair.countermodel_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_zero_tests' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ComponentRepair.countermodel_values_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentRepair.weighted_countermodel' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.colNorm_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.some_column_ge_four_thirds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentRepair.uniform_column_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.repaired_example_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.example_distance_to_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.example_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentRepair.planar_control' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_reports_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/component_reports_axioms.txt`
- sha256: `5bfb5c3a272a42986153326cb2a4ef39c686de71562cf42f7f094c20d1a053ee`
- words: 215

```text
Lean 4.33.1 standalone ComponentReports selected declaration audit
Source SHA-256: d5f725d41910404c7532f81ca742c6956a92053e25d20539066029c815b90b59
Declarations audited: 29
Compilation exit code: 0
Axiom union: Classical.choice,Quot.sound,propext

'WitnessedDifference.ComponentReports.decoder_exists_iff_fiber_constant' depends on axioms: [Classical.choice]
'WitnessedDifference.ComponentReports.decoder_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.ComponentReports.not_fiber_constant_iff_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.decoder_xor_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.empty_source_has_decoder' depends on axioms: [Classical.choice]
'WitnessedDifference.ComponentReports.refinement_transfers' does not depend on any axioms
'WitnessedDifference.ComponentReports.refinement_converse_fails' does not depend on any axioms
'WitnessedDifference.ComponentReports.fixture_code_fiber_constant' does not depend on any axioms
'WitnessedDifference.ComponentReports.fixture_factorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.constant_report_collides' does not depend on any axioms
'WitnessedDifference.ComponentReports.decoder_off_image_not_unique' does not depend on any axioms
'WitnessedDifference.ComponentReports.glue_exists_unique' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.compatible_of_restricts' does not depend on any axioms
'WitnessedDifference.ComponentReports.not_compatible_iff_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.empty_cover_glues' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.CoverPresheaf.restriction_matches' does not depend on any axioms
'WitnessedDifference.ComponentReports.existence_failure_zero_extensions' does not depend on any axioms
'WitnessedDifference.ComponentReports.uniqueness_failure_two_extensions' does not depend on any axioms
'WitnessedDifference.ComponentReports.CoverPresheaf.every_matching_extends_iff' does not depend on any axioms
'WitnessedDifference.ComponentReports.Pseudometric.zero_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.Pseudometric.descends_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.Pseudometric.well_defined_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.Pseudometric.quotDist_mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.Pseudometric.separated_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.indiscrete_quotient_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.fiber_diameter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.ComponentReports.strict_gap_forces_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.equality_threshold_countermodel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ComponentReports.worked_example_distances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/context_reflection_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/context_reflection_axioms.txt`
- sha256: `0d4a8ae9927b03c2682912b20e3f9d638978b26f174cac7572bf766bdc1ba26f`
- words: 62

```text
Lean 4.33.1 standalone ContextReflection selected declaration audit
Source SHA-256: 617e0be1cb99933d3d3f064c27df2334b73e2af9ce3d9dc81e4d4b7fffd31d2a
Declarations audited: 6
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.ContextReflection.reflection_initial' does not depend on any axioms
'WitnessedDifference.ContextReflection.no_reflecting_completion' does not depend on any axioms
'WitnessedDifference.ContextReflection.countermodel_has_no_reflecting_initial_object' does not depend on any axioms
'WitnessedDifference.ContextReflection.reflection_identity' does not depend on any axioms
'WitnessedDifference.ContextReflection.reflection_composition' does not depend on any axioms
'WitnessedDifference.ContextReflection.unit_natural' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/c_a_r_response_witness_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/c_a_r_response_witness_axioms.txt`
- sha256: `eb1c9c269bdc7bd16e152dd571eddde7ea049ae3315c26d25667b01ec5771429`
- words: 55

```text
Lean 4.33.1 standalone CARResponseWitness selected declaration audit
Source SHA-256: 46aa0a985b4de44c322b6e8ccf59de1977df886198424375a123e129c8e8f86b
Declarations audited: 5
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.CARResponseWitness.eigenvector_equations' does not depend on any axioms
'WitnessedDifference.CARResponseWitness.full_orthogonal_basis' does not depend on any axioms
'WitnessedDifference.CARResponseWitness.negative_energy' does not depend on any axioms
'WitnessedDifference.CARResponseWitness.normalization_and_negative_value' does not depend on any axioms
'WitnessedDifference.CARResponseWitness.actual_inertia_counts' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/dagger_observer_pairing_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/dagger_observer_pairing_axioms.txt`
- sha256: `7138d13b30d001b229debcb51ae599e960a0ab8881dc2aa8a804d40e5fdf0f23`
- words: 91

```text
Lean 4.33.1 standalone DaggerObserverPairing selected declaration audit
Source SHA-256: a5a4499f6f7e4443aef061f89ccad229ed1e64832f2d380f2bc53caaa8bf2c93
Declarations audited: 12
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.DaggerObserverPairing.signedHom_ext_units' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.signedDagger_unit' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.signedDagger_involutive' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.signedDagger_tensor' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.dot_self_nonnegative' depends on axioms: [propext]
'WitnessedDifference.DaggerObserverPairing.dot_self_eq_zero_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.observerPairing_symmetric' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.observerPairing_self_nonnegative' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DaggerObserverPairing.observerPairing_self_zero_iff_kernel' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.DaggerObserverPairing.same_observation_iff_null_difference' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.DaggerObserverPairing.no_rank_one_integer_complex_structure' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.DaggerObserverPairing.positive_pairing_not_unique' depends on axioms: [propext]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/distinct_image_completion_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/distinct_image_completion_axioms.txt`
- sha256: `75d1d7e64f3ccaf44b13c5f5b41fd004cb335faff96893674c037c177c62e0d8`
- words: 103

```text
Lean 4.33.1 standalone DistinctImageCompletion selected declaration audit
Source SHA-256: b3105d63872c39d8b46d80adb09b48297ee67c956372fc456b7ad412aef8fb15
Declarations audited: 12
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.DistinctImageCompletion.both_rows_leave_only_zero' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DistinctImageCompletion.quotient_row_kernel_lies_in_repair' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.DistinctImageCompletion.quotient_row_hides_realizable_defect' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.DistinctImageCompletion.joint_count_on_reverse_inclusion' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.separate_sum_exceeds_joint_on_reverse_inclusion' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.excess_is_the_visible_realizable_complement' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.proper_inclusion_counts' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.neither_inclusion_gap' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.annihilator_of_repair_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.DistinctImageCompletion.every_repair_annihilator_misses_e1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.DistinctImageCompletion.full_space_repair_is_quotient_trivial' does not depend on any axioms
'WitnessedDifference.DistinctImageCompletion.admissible_preimage_realizes_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/dyadic_presentation_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/dyadic_presentation_axioms.txt`
- sha256: `dca6a3fad1654bd90878b3249c0ba84dda38038a3b5345cc40c42e699224b726`
- words: 109

```text
Lean 4.33.1 standalone DyadicPresentation selected declaration audit
Source SHA-256: b392331794e84343d1c74d8ca64558485db326ac1560a80896a7be4ceb4c0ff6
Declarations audited: 15
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.DyadicPresentation.order_positive' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DyadicPresentation.inclusion_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DyadicPresentation.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.DyadicPresentation.inclusion_addition' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.pairing_inclusion' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.pairing_restriction' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.restriction_bound' does not depend on any axioms
'WitnessedDifference.DyadicPresentation.restriction_composition' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.lower_extension_restricts' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.upper_extension_restricts' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.extensions_in_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.DyadicPresentation.extensions_distinct' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DyadicPresentation.restriction_fiber' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.DyadicPresentation.tower_pairing' depends on axioms: [propext]
'WitnessedDifference.DyadicPresentation.no_unique_adjacent_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/empirical_repair_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/empirical_repair_axioms.txt`
- sha256: `49c0c863198aa1a5f0b550d847a409099cdd6abe844b88f4b74c51cc67018669`
- words: 79

```text
Lean 4.33.1 standalone EmpiricalRepair selected declaration audit
Source SHA-256: b35fbfdbe9ff7a6759501a87e1cff2a54c9245b707c041e97e0013f8ef026b6f
Declarations audited: 10
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.EmpiricalRepair.sum_add' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.sum_mul' depends on axioms: [propext]
'WitnessedDifference.EmpiricalRepair.sum_congr' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.sum_le' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.sum_zero' depends on axioms: [propext]
'WitnessedDifference.EmpiricalRepair.sum_swap' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.transpose_pairing' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.weak_duality' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.matching_objective_lower_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.EmpiricalRepair.matching_certificate_optimal' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/exact_progress_quotient_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/exact_progress_quotient_axioms.txt`
- sha256: `8c1d5c04aaa680b031d1b4206af58b061b7481f48bd2a89a7df4a4f813c451fb`
- words: 68

```text
Lean 4.33.1 standalone ExactProgressQuotient selected declaration audit
Source SHA-256: fde449ef4a2c815f454fcaa0250451cb924f2697919316e1a4b8192b3532a4f4
Declarations audited: 7
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.ExactProgressQuotient.fiber_laws_construct_exact' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ExactProgressQuotient.exact_implies_fiber_laws' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ExactProgressQuotient.exact_quotient_exists_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.ExactProgressQuotient.exact_preserves_all_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ExactProgressQuotient.stabilized_reports_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ExactProgressQuotient.coarsest_reported_refinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ExactProgressQuotient.reported_refinement_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/faithful_representation_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/faithful_representation_axioms.txt`
- sha256: `5789828e900947979b6f63289ea445a0409287647583b85a96ae46a0ef3eb010`
- words: 148

```text
Lean 4.33.1 standalone FaithfulRepresentation selected declaration audit
Source SHA-256: 1392f9d0198efc5e0fa536de38d38ce1598478a199cd0db101b89379a3f2fc0b
Declarations audited: 20
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.FaithfulRepresentation.transported_sound' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.every_history_sound' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.solution_iff_certificate' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.reflected_exhaustion' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.soundness_does_not_give_coverage' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.scan_sound' depends on axioms: [propext]
'WitnessedDifference.FaithfulRepresentation.scan_none_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.finite_exhaustion' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.fair_certificate_eventually_tested' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.enumeration_prefix_contains' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.fair_finite_prefix_discovery' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.faithful_fair_search_complete' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.interleave_retains' depends on axioms: [propext]
'WitnessedDifference.FaithfulRepresentation.interleave_length_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.reentry_invariants' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.reentry_budget_bound' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.changed_anchor_refused' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.reentry_cannot_reset' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FaithfulRepresentation.whole_space_repair_does_not_solve' does not depend on any axioms
'WitnessedDifference.FaithfulRepresentation.realized_repair_is_sound' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_constraint_representation_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_constraint_representation_axioms.txt`
- sha256: `e41077bf8810bf58b74ad69cd654a7f9b2378148c8d91d135479b4042aada393`
- words: 182

```text
Lean 4.33.1 standalone FiniteConstraintRepresentation selected declaration audit
Source SHA-256: 07c345e234cfca671f3c1f49ab00f81cf46a26193baa5fad5dd597bb106979f1
Declarations audited: 26
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.FiniteConstraintRepresentation.restrict_compatible' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.restrict_local' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.glue_restrict' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.restrict_glue' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.glue_global' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.unique_gluing' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.concrete_system_sound' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.concrete_solution_iff_certificate' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.concrete_history_sound' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.concrete_history_solution_iff' depends on axioms: [Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.indicator_difference_zero_iff' depends on axioms: [propext]
'WitnessedDifference.FiniteConstraintRepresentation.zero_defect_iff_compatible' depends on axioms: [propext]
'WitnessedDifference.FiniteConstraintRepresentation.augmentation_preserves_original_goal' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.arbitrary_network_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.cartesian_exact' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.cartesian_empty_domain' depends on axioms: [propext]
'WitnessedDifference.FiniteConstraintRepresentation.constructed_exhaustion' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.FiniteConstraintRepresentation.rename_predicate_iff' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.join_exact' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.projection_join_contains_original' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.lossless_split_iff_no_spurious' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.auxiliary_forward' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.auxiliary_backward' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.auxiliary_roundtrip' depends on axioms: [propext]
'WitnessedDifference.FiniteConstraintRepresentation.empty_domain_refutes' does not depend on any axioms
'WitnessedDifference.FiniteConstraintRepresentation.empty_relation_refutes' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_hermitianization_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_hermitianization_axioms.txt`
- sha256: `0ce22bec4b88af5dae314ad7126d9bfca21d27cc13e246b11f74ab47d7885b2b`
- words: 141

```text
Lean 4.33.1 standalone FiniteHermitianization selected declaration audit
Source SHA-256: 96a984deb110972836d9f41b597513fd58e62294dd5d3246806e9699ae59a504
Declarations audited: 17
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.FiniteHermitianization.gmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteHermitianization.gconj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteHermitianization.gnorm_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteHermitianization.complexSmul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteHermitianization.form_J_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_conjugate_symmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_self_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_self_zero_iff_form_self_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.hermitian_radical_iff_form_radical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.plane_form_zero_iff_vector_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.plane_complex_action_is_multiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.plane_hermitian_is_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteHermitianization.positive_form_does_not_select_complex_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_process_composition_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_process_composition_axioms.txt`
- sha256: `ed762b8032b5f994a3714eab6849ab1bffa610ceb578c40ccc0e053be675e9da`
- words: 118

```text
Lean 4.33.1 standalone FiniteProcessComposition selected declaration audit
Source SHA-256: 07d6d56f89f727495763a0b6c2c66d323192ca4d3b149de1d438cf25e677df0e
Declarations audited: 14
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.FiniteProcessComposition.mdagger_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.mdagger_mmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteProcessComposition.mmul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteProcessComposition.frobenius_dagger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.post_mass_eq_readout_numerator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.post_mass_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.postFactor_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.unitary_mass_preserving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.unitary_reversible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.x_gate_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteProcessComposition.x_gate_transports_basis_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.x_gate_round_trip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteProcessComposition.nat_two_mul_sq_ne_sq' depends on axioms: [propext]
'WitnessedDifference.FiniteProcessComposition.int_two_mul_sq_ne_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_routing_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_routing_axioms.txt`
- sha256: `bb6b47371f31a18825ddb59bfae26c04c6349670a56ff7adbc2fab078f806693`
- words: 41

```text
Lean 4.33.1 standalone FiniteRouting selected declaration audit
Source SHA-256: 01f28d36945e111e585c677cf5ff99cf3abad8efb1d3fc373440b0f4b5ab1a37
Declarations audited: 3
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.FiniteRouting.transports_closed' does not depend on any axioms
'WitnessedDifference.FiniteRouting.transports_repairs' does not depend on any axioms
'WitnessedDifference.FiniteRouting.fixed_point_stationary' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_state_effect_readout_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/finite_state_effect_readout_axioms.txt`
- sha256: `851d29afdb2521d87a93879c8d302597d0f0ef260c3ef91a6bc1bcf59799e8d8`
- words: 113

```text
Lean 4.33.1 standalone FiniteStateEffectReadout selected declaration audit
Source SHA-256: 8a1a2c2eab8ea57e8a691d01a1e32ce61be13ca9183ec26e4255f0c2e83c9d63
Declarations audited: 13
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.FiniteStateEffectReadout.trace_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.frobenius_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.born_numerator_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.frame_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.divide_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.divide_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.probability_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.complement_probability_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.probability_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.probability_at_most_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.probability_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.basis_effect_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FiniteStateEffectReadout.basis_readout_is_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/foundational_bridges_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/foundational_bridges_axioms.txt`
- sha256: `5d7193f28567cb9bcd1d4f1fe246cac0a337250c8adc111f03611720ffc5fcd3`
- words: 144

```text
Lean 4.33.1 standalone FoundationalBridges selected declaration audit
Source SHA-256: 8573a32551c075a0c995efc191a7c06e16f29ede9f03f13d3d0c6654a29c66a0
Declarations audited: 18
Compilation exit code: 0
Axiom union: propext

'WitnessedDifference.FoundationalBridges.inscription_distinct_marks_apart' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.markA_neq_markB_bool' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.binary_triangle_coboundary_zero' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.product_state_space_bound' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.finite_history_prefix_step' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.multiplicity_disjoint_additive' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.multiplicity_bounded' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.evaluation_outside_profile_iff' depends on axioms: [propext]
'WitnessedDifference.FoundationalBridges.mathematical_receipt_zero_authority' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.no_self_authorization' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.triangle_parity_equal_ab' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.triangle_parity_equal_bc' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.triangle_parity_equal_ac' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.triangle_parity_pairwise_distinct' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.l1_attainment_at_zero' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.zero_curvature_of_nilpotent' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.frustrated_spin_cycle_no_joint_assignment' does not depend on any axioms
'WitnessedDifference.FoundationalBridges.deterministic_unique_successor' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/functional_classification_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/functional_classification_axioms.txt`
- sha256: `c28471d0d667fd664c9ba9429e76a3a83038600d31395397d6e4dfcdf7991e2e`
- words: 99

```text
Lean 4.33.1 standalone FunctionalClassification selected declaration audit
Source SHA-256: 3d3fcf3c874adb5e9db9cbdc96274c9682d624518eb819aefa95cda3ba4c952f
Declarations audited: 11
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.FunctionalClassification.no_blind_spot_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FunctionalClassification.linked_stability' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.composed_report_linked' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.calibrated_linkage' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.linked_blind_spot' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.faithful_without_tolerance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.FunctionalClassification.injective_report_behavioral_minimal' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.identity_run' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.inactive_behavior_iff_report' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.singleton_identity' does not depend on any axioms
'WitnessedDifference.FunctionalClassification.singleton_no_blind_spot' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/generative_history_compression_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/generative_history_compression_axioms.txt`
- sha256: `788583533211689bad73527b43e4d7d6655f627c8f27d2691ff78b134048204e`
- words: 112

```text
Lean 4.33.1 standalone GenerativeHistoryCompression selected declaration audit
Source SHA-256: 9804d239b85207f6273a7b3a4a80d9f4c673afc9ca720b9899ec8c3439f3e6d4
Declarations audited: 16
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.GenerativeHistoryCompression.Path.comp_assoc' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.replay_transitionEvents' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.transitionEvents_comp' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.Path.fold_comp' does not depend on any axioms
'WitnessedDifference.GenerativeHistoryCompression.Path.fold_unique' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.contextEq_prefix' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.contextEq_suffix' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.greatest_question_preserving_congruence' does not depend on any axioms
'WitnessedDifference.GenerativeHistoryCompression.compressedComp' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.compressed_left_identity' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.compressed_right_identity' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.compressed_associative' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.contextEq_iff_equal_compressed_classes' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.compressedAsk' depends on axioms: [propext]
'WitnessedDifference.GenerativeHistoryCompression.Path.vertexBoundary_telescopes' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.GenerativeHistoryCompression.parallel_comparison_boundary_zero' depends on axioms: [propext,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/guarded_history_coherence_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/guarded_history_coherence_axioms.txt`
- sha256: `2e20288986744e7b38605855b601593adf84488b2c6c99e26f2e3dad2f85831e`
- words: 77

```text
Lean 4.33.1 standalone GuardedHistoryCoherence selected declaration audit
Source SHA-256: 9387018c1178dc409b0e258c2ee159f4a9726db1a59a3acb6be8bc0b7d11f058
Declarations audited: 10
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.GuardedHistoryCoherence.run_cons_some' depends on axioms: [propext]
'WitnessedDifference.GuardedHistoryCoherence.helper_swap_preserves_run' depends on axioms: [propext]
'WitnessedDifference.GuardedHistoryCoherence.commuting_swap_preserves_run' depends on axioms: [propext]
'WitnessedDifference.GuardedHistoryCoherence.add_before_remove_helps' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GuardedHistoryCoherence.count_kernel_swap' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GuardedHistoryCoherence.remove_first_refused_at_zero' depends on axioms: [propext]
'WitnessedDifference.GuardedHistoryCoherence.total_append' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GuardedHistoryCoherence.backtrack_invariant' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GuardedHistoryCoherence.face_move_invariant' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.GuardedHistoryCoherence.moves_preserve_total' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/instrument_repeatability_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/instrument_repeatability_axioms.txt`
- sha256: `cb337f894c7bdb204ba5c995bf4f895dacc862d6aa22f90c3951dd8d20cfa9f3`
- words: 58

```text
Lean 4.33.1 standalone InstrumentRepeatability selected declaration audit
Source SHA-256: 11747f12e877539abff929ea2c4cc1d87a9e1dfdb81e1e2f803929e62e5b1983
Declarations audited: 6
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.InstrumentRepeatability.normNumerator_eq_zero_iff' depends on axioms: [propext]
'WitnessedDifference.InstrumentRepeatability.finite_nonnegative_sum_zero_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.InstrumentRepeatability.matrixNumerator_eq_zero_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.InstrumentRepeatability.all_cross_products_zero_iff' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.InstrumentRepeatability.positive_switching_witness_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.InstrumentRepeatability.exhaustive_zero_criterion_covers_required_products' depends on axioms: [propext,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/legacy_observer_adapters_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/legacy_observer_adapters_axioms.txt`
- sha256: `76e0f30a337a63da839d5a8be65a5e665b9f1f206bfdd1ecc26e866d5c672d96`
- words: 41

```text
Lean 4.33.1 standalone LegacyObserverAdapters selected declaration audit
Source SHA-256: d2c53b22e1f428264abbde0579005a08d52bc984944981fd3039510762d1d378
Declarations audited: 3
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.LegacyObserverAdapters.repair_invariance_iff_annihilates' does not depend on any axioms
'WitnessedDifference.LegacyObserverAdapters.no_recovery_after_update_erasure' does not depend on any axioms
'WitnessedDifference.LegacyObserverAdapters.reaccess_uses_declared_comparison' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/legacy_observer_adapter_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/legacy_observer_adapter_axioms.txt`
- sha256: `45b6230baa19aef04333ace22d3cb58d301c4b4fcc44908c285f1c8eebada093`
- words: 21

```text
'WitnessedDifference.LegacyObserverAdapters.repair_invariance_iff_annihilates' does not depend on any axioms
'WitnessedDifference.LegacyObserverAdapters.no_recovery_after_update_erasure' does not depend on any axioms
'WitnessedDifference.LegacyObserverAdapters.reaccess_uses_declared_comparison' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/local_observation_completion_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/local_observation_completion_axioms.txt`
- sha256: `d37d058fc6fba9116f71c840c397f6e1fa8dfb84863af71155be6805d5120250`
- words: 95

```text
Lean 4.33.1 standalone LocalObservationCompletion selected declaration audit
Source SHA-256: 1687f785167cc2bcf37b1d83ee245f45b65627a94cce3789d3b24abfbc522768
Declarations audited: 11
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.LocalObservationCompletion.decoder_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.LocalObservationCompletion.concrete_binary_decoder' depends on axioms: [propext]
'WitnessedDifference.LocalObservationCompletion.blind_observer_collision' depends on axioms: [propext]
'WitnessedDifference.LocalObservationCompletion.abs_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.LocalObservationCompletion.local_readout_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.LocalObservationCompletion.conditioning_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.LocalObservationCompletion.common_report_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.LocalObservationCompletion.triangle_circulation_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.LocalObservationCompletion.corrected_triangle_gradient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.LocalObservationCompletion.actual_exchange_product' does not depend on any axioms
'WitnessedDifference.LocalObservationCompletion.six_negative_hops_do_not_exchange' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/marked_gauge_transport_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/marked_gauge_transport_axioms.txt`
- sha256: `496e9081321fdfb826cefd9d2676a74dc9e51c2580802fcfff68c79c856c998d`
- words: 175

```text
Lean 4.33.1 standalone MarkedGaugeTransport selected declaration audit
Source SHA-256: c43dbd236094b1c7313c42b29e6eb4a92c59340fcd7dd71162f69f8b68030a1f
Declarations audited: 19
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

WitnessedDifference/MarkedGaugeTransport.lean:146:57: warning: This simp argument is unused:
  List.mergeSort

Hint: Omit it from the simp argument list.
  [apply] simp [identify01, oneRaise, Source25PairTransport.carry, Source25PairTransport.normalize,
    Source25PairTransport.identificationMap, Source25PairTransport.wayRound, List.eraseDups_cons]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'WitnessedDifference.MarkedGaugeTransport.cyclic_diagnostic' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.diagnostic_after_shift' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.diagnostic_after_normal' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.diagnostic_pullback_rename' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.balance_record_after_shift' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.balance_record_after_normal' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.same_fixed_iff_gradient' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.one_raise_excess' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.one_raise_same_fixed' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.add_term_is_source_step' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.identify_01_is_source_step' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.added_term_triangle_obstruction' does not depend on any axioms
'WitnessedDifference.MarkedGaugeTransport.identified_triangle_obstruction' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.original_marked_triangles_balanced' does not depend on any axioms
'WitnessedDifference.MarkedGaugeTransport.identification_changes_marked_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.filled_direction_changes_balance' does not depend on any axioms
'WitnessedDifference.MarkedGaugeTransport.nonzero_cycle_forbids_gradient' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.term_addition_result_not_gradient' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.MarkedGaugeTransport.identification_result_not_gradient' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/native_future_compression_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/native_future_compression_axioms.txt`
- sha256: `bba0e0176c26b00a03e0bf4c3635363275cec3ef5ab8e2eebcec42cbae9bc76e`
- words: 151

```text
Lean 4.33.1 standalone NativeFutureCompression selected declaration audit
Source SHA-256: 61e10d4c90cbebda03adf67598c8f62b2de8745627776be3efa4c856de4b986f
Declarations audited: 21
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.NativeFutureCompression.normalization_preserves_signed_sum' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.square_sum_permutation' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.NativeFutureCompression.clipped_signed_counts_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.two_removal_answers_determine_clip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.removal_answers_determine_clips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.count_report_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.unequal_counts_have_separating_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.adequate_report_is_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.NativeFutureCompression.bound_five_clipped_collision' does not depend on any axioms
'WitnessedDifference.NativeFutureCompression.step_projection' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.step_reflection' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.layer_path_length' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.NativeFutureCompression.fine_path_append' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.fine_path_deterministic' does not depend on any axioms
'WitnessedDifference.NativeFutureCompression.layer_path_append' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.project_fine_path' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.lift_layer_path' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.lifted_empty_path_is_identity' does not depend on any axioms
'WitnessedDifference.NativeFutureCompression.zero_price_step_retains_occurrence' does not depend on any axioms
'WitnessedDifference.NativeFutureCompression.occurrence_count_composes' depends on axioms: [propext]
'WitnessedDifference.NativeFutureCompression.horizon_two_composition_bound' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/observer_adapter_completeness_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/observer_adapter_completeness_axioms.txt`
- sha256: `82ef1d3332112c77d6043a61ccaa70e75c5b8369124e97b2d392361513842d0a`
- words: 242

```text
Lean 4.33.1 standalone ObserverAdapterCompleteness selected declaration audit
Source SHA-256: ec8c79644d3849b8dd905f2bc25c1dc7f532ab0c40883a380865e9fdd183f0f3
Declarations audited: 34
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.ObserverAdapterCompleteness.FiberConstant' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.unique_factorization_iff' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.tuple_map_onto' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.PartialFiberMatch' depends on axioms: [propext]
'WitnessedDifference.ObserverAdapterCompleteness.mapped_partial_eq_iff' depends on axioms: [propext]
'WitnessedDifference.ObserverAdapterCompleteness.adapted_undefined_iff' depends on axioms: [propext]
'WitnessedDifference.ObserverAdapterCompleteness.unique_partial_operation_adapter_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.partial_adapter_reflects_definedness' depends on axioms: [propext]
'WitnessedDifference.ObserverAdapterCompleteness.partial_operation_family_adapter_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.partial_operation_family_adapter_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.unique_predicate_adapter_iff' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.total_semantic_family_adapter_iff' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.total_semantic_family_adapter_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.complete_recovery_iff_injective' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.joint_report_kernel_iff' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.faithful_completion_retains_joint_report' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.faithful_completion_iff_joint_fiber_constancy' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.JointImage' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.jointCompletion' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.joint_completion_onto' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.joint_completion_recovers_both_fields' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.unique_joint_completion_comparison_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ObserverAdapterCompleteness.indistinguishable_admitted_completions_refute_recovery' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.missing_product_field_cannot_be_recovered' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.partial_definedness_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.partial_output_fiber_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.predicate_truth_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.missing_surjectivity_refutes_uniqueness' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.missing_memory_update_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.missing_terminalizer_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.DeclaredAction' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.missing_policy_countermodel' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.DeclaredAction.store' does not depend on any axioms
'WitnessedDifference.ObserverAdapterCompleteness.DeclaredAction.emit' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/observer_descent_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/observer_descent_axioms.txt`
- sha256: `3102bf66ad2001d0c8c49e3e48eb94f8eeff15e3370cad424efee476cf0c71ec`
- words: 58

```text
Lean 4.33.1 standalone ObserverDescent selected declaration audit
Source SHA-256: 3375c245c207cf92b319d4bd0d05b1debd81adb925dafe1d684818fdecc7c4b8
Declarations audited: 6
Compilation exit code: 0
Axiom union: Quot.sound

'WitnessedDifference.ObserverDescent.sheaf_iff_existence_and_separated' does not depend on any axioms
'WitnessedDifference.ObserverDescent.union_restricts' does not depend on any axioms
'WitnessedDifference.ObserverDescent.glued_report_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.ObserverDescent.constrained_glue_iff_union_admissible' depends on axioms: [Quot.sound]
'WitnessedDifference.ObserverDescent.equality_constraint_countermodel_compatible' does not depend on any axioms
'WitnessedDifference.ObserverDescent.equality_constraint_countermodel_no_global' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/original_genesis_observer_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/original_genesis_observer_axioms.txt`
- sha256: `d06b9a5e2cbc970c2cf84677acb54a6867218e62fb70a56710444f5bfdaf8c3d`
- words: 396

```text
Lean 4.33.1 standalone OriginalGenesisObserver selected declaration audit
Source SHA-256: 0aadd87d31f73342c38204eb0b5a3aa2456cf6f9c9724faf739ce878fedf213a
Declarations audited: 54
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.OriginalGenesisObserver.GenesisTerm' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.historyUpdate' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.history_update_empty' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.history_update_append' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.history_update_snoc' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.history_extension_unique' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.OriginalGenesisObserver.reached' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.historyProfile' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.adaptOriginal' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.originalFields' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.original_adapter_recovers_exact_source_fields' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.original_adapter_preserves_all_histories' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.original_adapter_does_not_invent_missing_layers' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Reachable' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.reachPresentation' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.reach_presentation_onto' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.StateContextCompatible' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.unique_reachable_context_adapter_iff' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.OriginalGenesisObserver.O1Criterion' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.O2Criterion' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.grammar_terminal_replacement_preserves_O1_O2' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.OriginalGenesisObserver.full_six_classification_independence_fails' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.OriginalGenesisObserver.parityObserver' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.parity_observer_satisfies_O1' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.identity_context_parity_observer_not_O2' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.forgottenHistoryContext' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.total_context_need_not_descend_to_reachable_memory' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.forgotten_history_context_satisfies_O2' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.constant_profile_refutes_O1' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.identity_updates_refute_O1' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.input_independent_updates_can_satisfy_O1' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.GenesisTerm.proved' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.GenesisTerm.refuted' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.GenesisTerm.unresolved' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.GenesisTerm.outside' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.GenesisTerm.refused' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.mk' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.initial' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.update' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.profile' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.context' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.Observer.terminal' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.mk' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.memoryInitial' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.memoryUpdate' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.memoryReadout' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.historyReaccess' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.presentationReport' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.inputContexts' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.grammarTerminal' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.evaluator' does not depend on any axioms
'WitnessedDifference.OriginalGenesisObserver.TypedLayers.policy' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/policy_observer_adapter_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/policy_observer_adapter_axioms.txt`
- sha256: `12232c6249145b07283a1bf858d6dafd780d7bb02ef79e0a5e0362861e2370b8`
- words: 71

```text
Lean 4.33.1 standalone PolicyObserverAdapter selected declaration audit
Source SHA-256: aef78d3f8dd70770648ec28146af87432b95acf4747e4e62909840c65215dbe0
Declarations audited: 8
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.PolicyObserverAdapter.lowerBound_reindex_iff' does not depend on any axioms
'WitnessedDifference.PolicyObserverAdapter.infimum_reindex_iff' does not depend on any axioms
'WitnessedDifference.PolicyObserverAdapter.infimum_unique' does not depend on any axioms
'WitnessedDifference.PolicyObserverAdapter.gauge_evaluation_invariant' depends on axioms: [Quot.sound]
'WitnessedDifference.PolicyObserverAdapter.status_requires_declared_terminalizer' does not depend on any axioms
'WitnessedDifference.PolicyObserverAdapter.no_terminal_default' does not depend on any axioms
'WitnessedDifference.PolicyObserverAdapter.symmetrization_changes_declared_comparison' depends on axioms: [propext]
'WitnessedDifference.PolicyObserverAdapter.reflexivization_changes_declared_comparison' depends on axioms: [propext]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/primitive_admission_floor_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/primitive_admission_floor_axioms.txt`
- sha256: `f432df5b91ce0bc07e54b9237a14bc880b98c62f9a5a7405372d2becabf0040f`
- words: 74

```text
Lean 4.33.1 standalone PrimitiveAdmissionFloor selected declaration audit
Source SHA-256: df9d149bbd06124fd7b6226656f0588be037bbbf121f12c99ec35ea4b123ae15
Declarations audited: 8
Compilation exit code: 0
Axiom union: propext

'WitnessedDifference.PrimitiveAdmissionFloor.endpoints_apart' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.no_cut_on_subsingleton' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.identification_breaks_law' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.instance_without_law_allows_singleton' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.law_without_instance_allows_singleton' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.minimum_has_two_orientations' depends on axioms: [propext]
'WitnessedDifference.PrimitiveAdmissionFloor.raw_item_cost_ties' does not depend on any axioms
'WitnessedDifference.PrimitiveAdmissionFloor.declared_arity_cost_selects' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/primitive_context_floor_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/primitive_context_floor_axioms.txt`
- sha256: `0ab6a08e1fa9860b659a825b351a272b311017ae4d29eb18d23168983dac9ac7`
- words: 75

```text
Lean 4.33.1 standalone PrimitiveContextFloor selected declaration audit
Source SHA-256: 49c28da5267c5cbc4a4895dc737828b8ada189ff59a070540ab832574833ba31
Declarations audited: 11
Compilation exit code: 0
Axiom union: propext

'WitnessedDifference.PrimitiveContextFloor.mask_plugs_to_tuple' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.mask_has_hole_of_mentioned' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.hole_plugs_to_mentioned' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.recognized_implies_mentioned' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.profile_inhabited_iff_mentioned' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.hole_reflects_datum_equality' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.common_recognition_reflects_equality' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.one_instance_separates_iff_touches' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.persistent_separation_iff_requirement_cover' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.empty_tuple_separates_no_distinct_pair' depends on axioms: [propext]
'WitnessedDifference.PrimitiveContextFloor.unary_witness_only_separates_pairs_touching_its_datum' depends on axioms: [propext]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/projective_frame_rigidity_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/projective_frame_rigidity_axioms.txt`
- sha256: `8d68e073271fb8179daab38ebe64ec0f988a6847ce10381bdd79a1d8fafef6ee`
- words: 43

```text
Lean 4.33.1 standalone ProjectiveFrameRigidity selected declaration audit
Source SHA-256: 154dd43036ccd0c04f4860885c097e09bbdfc501ac4d24c64321d220ce5cd978
Declarations audited: 3
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.ProjectiveFrameRigidity.two_basis_coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ProjectiveFrameRigidity.frame_scalars_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.ProjectiveFrameRigidity.mixed_ray_branch_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/proposal_admission_bridge_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/proposal_admission_bridge_axioms.txt`
- sha256: `4fe53c12104d3a2b16336156511acd1def6b6dda9013ae9b329e3a5fdb615528`
- words: 119

```text
Lean 4.33.1 standalone ProposalAdmissionBridge selected declaration audit
Source SHA-256: 6c20ad0f18828ce44925bc2a672f1bab7bdc432e98cfee511fb9b0d43fc4a9c8
Declarations audited: 16
Compilation exit code: 0
Axiom union: Classical.choice, propext

'WitnessedDifference.ProposalAdmissionBridge.factorization_iff_fiber_constancy' depends on axioms: [Classical.choice]
'WitnessedDifference.ProposalAdmissionBridge.equal_report_opposite_decision_no_decoder' depends on axioms: [Classical.choice]
'WitnessedDifference.ProposalAdmissionBridge.postprocessing_cannot_restore_decision' depends on axioms: [Classical.choice]
'WitnessedDifference.ProposalAdmissionBridge.joint_report_preserves_permission' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.joint_report_preserves_evaluation' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.evaluation_does_not_determine_authorization' depends on axioms: [Classical.choice]
'WitnessedDifference.ProposalAdmissionBridge.replay_append' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.declared_run_replay_sound' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.replay_has_declared_run' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.declared_run_iff_replay' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.invalid_proposal_noop' depends on axioms: [propext]
'WitnessedDifference.ProposalAdmissionBridge.unpermitted_proposal_noop' depends on axioms: [propext]
'WitnessedDifference.ProposalAdmissionBridge.admitted_proposal_transition' depends on axioms: [propext]
'WitnessedDifference.ProposalAdmissionBridge.joint_report_equality_iff' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.replay_nil' does not depend on any axioms
'WitnessedDifference.ProposalAdmissionBridge.replay_cons' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/rational_phase_boundary_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/rational_phase_boundary_axioms.txt`
- sha256: `10036ab3ea6ad4c7c85bf77a9231ebf435db22430e000b72b0d2f1d870e2c398`
- words: 53

```text
Lean 4.33.1 standalone RationalPhaseBoundary selected declaration audit
Source SHA-256: 53c60122abf3efb6f23d911f84ed5413d62afff15f8cd660a2e20bde1dcd37db
Declarations audited: 5
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.RationalPhaseBoundary.path_coboundary_telescopes' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RationalPhaseBoundary.triangular_holonomy_gauge_invariant' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RationalPhaseBoundary.declared_character_carries_path_identity' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.RationalPhaseBoundary.normalized_readouts_have_distinct_cross_products' does not depend on any axioms
'WitnessedDifference.RationalPhaseBoundary.both_normalization_denominators_positive' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/rational_unitary_reachability_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/rational_unitary_reachability_axioms.txt`
- sha256: `40dde2903adf2268756d211df4d4a135673ff33769198582242e688dcaec3063`
- words: 64

```text
Lean 4.33.1 standalone RationalUnitaryReachability selected declaration audit
Source SHA-256: f0d02fbcc0d84b15123c83c17e1e880ea530e71fc14ee145a5985bf83490982f
Declarations audited: 6
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.RationalUnitaryReachability.rankOne_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.RationalUnitaryReachability.rankOne_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.RationalUnitaryReachability.equal_norm_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.RationalUnitaryReachability.ray_reachable_iff_gaussian_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.RationalUnitaryReachability.gaussian_norm_iff_prime_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.RationalUnitaryReachability.reachability_from_two_squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/reconstruction_classification_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/reconstruction_classification_axioms.txt`
- sha256: `04f1f96702981850750aee90238a7575f5b09ff641d65c8d8b3cbee2d2c8035f`
- words: 69

```text
Lean 4.33.1 standalone ReconstructionClassification selected declaration audit
Source SHA-256: 1053f9de40dee8c493f89f68b3cffa2d8b25d7e99e37b5ddfdc410b61335bb8f
Declarations audited: 7
Compilation exit code: 0
Axiom union: none

'WitnessedDifference.ReconstructionClassification.negative_indicator_no_classical_realization' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.signed_countermodel_positive_total' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.pr_violates_quantum_squared_bound' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.rational_quantum_witness_bound' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.rational_quantum_witness_nonclassical' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.factors_of_fibre_invariance' does not depend on any axioms
'WitnessedDifference.ReconstructionClassification.fibre_invariance_of_factorization' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/refinement_factorization_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/refinement_factorization_axioms.txt`
- sha256: `da956351aa2e37c98b46eaf74f9459fcbf3b288f22af2cf913e4ebe80966a916`
- words: 66

```text
Lean 4.33.1 standalone RefinementFactorization selected declaration audit
Source SHA-256: 93392484e0b126dd8dfd0c715b4cb6a5a4ee88b45d502683d4e77793befb9573
Declarations audited: 7
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound

'WitnessedDifference.RefinementFactorization.factorization_requires_kernel' does not depend on any axioms
'WitnessedDifference.RefinementFactorization.section_factorization' depends on axioms: [Quot.sound]
'WitnessedDifference.RefinementFactorization.surjective_factorization_iff' depends on axioms: [Classical.choice,
 Quot.sound]
'WitnessedDifference.RefinementFactorization.separated_fiber_refutes_factorization' does not depend on any axioms
'WitnessedDifference.RefinementFactorization.collapsed_bool_identity_does_not_factor' does not depend on any axioms
'WitnessedDifference.RefinementFactorization.contextual_factorization' depends on axioms: [Classical.choice, Quot.sound]
'WitnessedDifference.RefinementFactorization.reflecting_unit_requires_source_congruence' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/relational_retention_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/relational_retention_axioms.txt`
- sha256: `d7aa0062126a8b901b1b1a9820f24393dddf3fa7040ce2cef14ef6076972384a`
- words: 233

```text
Lean 4.33.1 standalone RelationalRetention selected declaration audit
Source SHA-256: f3f1808a45867c233db42d0950a973506cfbbe335aa7e4ec99091072aa05e711
Declarations audited: 31
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.RelationalRetention.IsBisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Bisimilar' does not depend on any axioms
'WitnessedDifference.RelationalRetention.bisimulationSetoid' does not depend on any axioms
'WitnessedDifference.RelationalRetention.quotientReport' does not depend on any axioms
'WitnessedDifference.RelationalRetention.quotientStep' does not depend on any axioms
'WitnessedDifference.RelationalRetention.comparisonMap' depends on axioms: [Quot.sound]
'WitnessedDifference.RelationalRetention.Refinement' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Approximation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Reach' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Reach.edge' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Reach.concat' does not depend on any axioms
'WitnessedDifference.RelationalRetention.Acyclic' does not depend on any axioms
'WitnessedDifference.RelationalRetention.identity_bisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.converse_bisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.composite_bisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.bisimilar_refl' does not depend on any axioms
'WitnessedDifference.RelationalRetention.bisimilar_symm' does not depend on any axioms
'WitnessedDifference.RelationalRetention.bisimilar_trans' does not depend on any axioms
'WitnessedDifference.RelationalRetention.greatest_bisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.quotient_successor_representative_independence' does not depend on any axioms
'WitnessedDifference.RelationalRetention.quotient_step_from_representative' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RelationalRetention.comparison_unique' depends on axioms: [Quot.sound]
'WitnessedDifference.RelationalRetention.refinement_fixed_point_is_bisimulation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.refinement_fixed_point_below_bisimilar' does not depend on any axioms
'WitnessedDifference.RelationalRetention.bisimilar_below_approximation' does not depend on any axioms
'WitnessedDifference.RelationalRetention.refinement_preserves_equivalence' does not depend on any axioms
'WitnessedDifference.RelationalRetention.approximation_equivalence' does not depend on any axioms
'WitnessedDifference.RelationalRetention.stabilized_approximation_iff_bisimilar' does not depend on any axioms
'WitnessedDifference.RelationalRetention.reachability_strict_iff_acyclic' does not depend on any axioms
'WitnessedDifference.RelationalRetention.cycle_refutes_any_strict_extension' does not depend on any axioms
'WitnessedDifference.RelationalRetention.swapping_symmetry_forbids_asymmetric_pair' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/retention_choices_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/retention_choices_axioms.txt`
- sha256: `fe3ecfb722f633afe115ff1fd95ccec48e3bb0ad40bb92b3b3ff4c2510a4aa89`
- words: 249

```text
Lean 4.33.1 standalone RetentionChoices selected declaration audit
Source SHA-256: 3d3c1590856e6da728104dafa8978fbcf9b57c4ffad8aad1bc48010e361b72b4
Declarations audited: 34
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.RetentionChoices.Packet' does not depend on any axioms
'WitnessedDifference.RetentionChoices.assemble' does not depend on any axioms
'WitnessedDifference.RetentionChoices.every_packet_reassembles' does not depend on any axioms
'WitnessedDifference.RetentionChoices.independently_combined_projections' does not depend on any axioms
'WitnessedDifference.RetentionChoices.run' does not depend on any axioms
'WitnessedDifference.RetentionChoices.WordCompatible' does not depend on any axioms
'WitnessedDifference.RetentionChoices.ForwardCompatible' does not depend on any axioms
'WitnessedDifference.RetentionChoices.word_compatible_is_forward_compatible' does not depend on any axioms
'WitnessedDifference.RetentionChoices.greatest_forward_relation' does not depend on any axioms
'WitnessedDifference.RetentionChoices.word_compatible_reflexive' does not depend on any axioms
'WitnessedDifference.RetentionChoices.word_compatible_symmetric' does not depend on any axioms
'WitnessedDifference.RetentionChoices.comparison_transitive_implies_word_compatible_transitive' does not depend on any axioms
'WitnessedDifference.RetentionChoices.word_compatible_equivalence_iff_transitive' does not depend on any axioms
'WitnessedDifference.RetentionChoices.compatibleSetoid' does not depend on any axioms
'WitnessedDifference.RetentionChoices.quotientUpdate' depends on axioms: [Quot.sound]
'WitnessedDifference.RetentionChoices.raw_readout_descends_iff' depends on axioms: [Quot.sound]
'WitnessedDifference.RetentionChoices.fixed_point_free_output_symmetry_refutes_readout' does not depend on any axioms
'WitnessedDifference.RetentionChoices.forwardApproximation' does not depend on any axioms
'WitnessedDifference.RetentionChoices.word_compatible_below_every_approximation' does not depend on any axioms
'WitnessedDifference.RetentionChoices.approximation_respects_reports' does not depend on any axioms
'WitnessedDifference.RetentionChoices.stabilized_approximation_iff_word_compatible' does not depend on any axioms
'WitnessedDifference.RetentionChoices.run_identity' does not depend on any axioms
'WitnessedDifference.RetentionChoices.identity_updates_word_compatible_iff' does not depend on any axioms
'WitnessedDifference.RetentionChoices.ThreeReport' does not depend on any axioms
'WitnessedDifference.RetentionChoices.nontransitiveTolerance' depends on axioms: [propext]
'WitnessedDifference.RetentionChoices.declared_tolerance_reflexive_symmetric' depends on axioms: [propext]
'WitnessedDifference.RetentionChoices.static_tolerance_nontransitive_countermodel' depends on axioms: [propext]
'WitnessedDifference.RetentionChoices.Packet.mk' does not depend on any axioms
'WitnessedDifference.RetentionChoices.Packet.update' does not depend on any axioms
'WitnessedDifference.RetentionChoices.Packet.readout' does not depend on any axioms
'WitnessedDifference.RetentionChoices.Packet.comparison' does not depend on any axioms
'WitnessedDifference.RetentionChoices.ThreeReport.a' does not depend on any axioms
'WitnessedDifference.RetentionChoices.ThreeReport.b' does not depend on any axioms
'WitnessedDifference.RetentionChoices.ThreeReport.c' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/root_gauge_normalization_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/root_gauge_normalization_axioms.txt`
- sha256: `6c6acf0b9e0cb364c3554de16bdb737788329596360ee7c14c302c11428be0b2`
- words: 115

```text
Lean 4.33.1 standalone RootGaugeNormalization selected declaration audit
Source SHA-256: 908ce9ef46a269bf2427e7f167d6f55846b77c89e4b667ba27d0a10e480b95cc
Declarations audited: 16
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.RootGaugeNormalization.potential_at_root' depends on axioms: [propext]
'WitnessedDifference.RootGaugeNormalization.potential_after_shift' depends on axioms: [propext]
'WitnessedDifference.RootGaugeNormalization.normal_after_shift' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.normal_column_at_nonroot' depends on axioms: [propext]
'WitnessedDifference.RootGaugeNormalization.normal_preserves_loops' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.normal_preserves_two_way_sums' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.normal_preserves_round_sums' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.normal_is_idempotent' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.equal_normal_iff_gradient_difference' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.RootGaugeNormalization.zero_normal_iff_exact_gradient' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.pullback_shift' does not depend on any axioms
'WitnessedDifference.RootGaugeNormalization.renormalize_after_pullback' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.finite_obstruction_certificate_complete' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.RootGaugeNormalization.finite_zero_normal_iff_exact_gradient' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.RootGaugeNormalization.raising_changes_excess_by_gradient' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.RootGaugeNormalization.raising_preserves_normal' depends on axioms: [propext, Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/self_reference_bridges_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/self_reference_bridges_axioms.txt`
- sha256: `7a5693fe5f3037f9bfdb3419f6ab1223d608b6a9338599063dbd32ae3eb40c0c`
- words: 90

```text
Lean 4.33.1 standalone SelfReferenceBridges selected declaration audit
Source SHA-256: 8ce4030af5e728a162ee5124bc83a48f3d32371ba6febbddb06f1250bfc70df0
Declarations audited: 10
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.SelfReferenceBridges.linked_report_available' does not depend on any axioms
'WitnessedDifference.SelfReferenceBridges.deterministic_link_fiber_constancy' does not depend on any axioms
'WitnessedDifference.SelfReferenceBridges.partial_factor_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.SelfReferenceBridges.later_realization_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.SelfReferenceBridges.later_target_accessible_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.SelfReferenceBridges.stability_available_iff_total' does not depend on any axioms
'WitnessedDifference.SelfReferenceBridges.comparison_success_iff' does not depend on any axioms
'WitnessedDifference.SelfReferenceBridges.later_collision_obstruction' does not depend on any axioms
'WitnessedDifference.SelfReferenceBridges.successful_linked_report_exists_iff' depends on axioms: [Classical.choice]
'WitnessedDifference.SelfReferenceBridges.stability_success_iff_total_preserved' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/semiring_coarse_graining_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/semiring_coarse_graining_axioms.txt`
- sha256: `ea1974de23eb3df710a3964624d506914caff7d147c894ce1879b0ec27a88e32`
- words: 37

```text
Lean 4.33.1 standalone SemiringCoarseGraining selected declaration audit
Source SHA-256: bd9ecca2c59c61c1dafbefb0ae53df2498019f7cc5fb1d3e5243b3d85610f206
Declarations audited: 3
Compilation exit code: 0
Axiom union: propext

'WitnessedDifference.SemiringCoarseGraining.powers_intertwine' depends on axioms: [propext]
'WitnessedDifference.SemiringCoarseGraining.length_one_necessary' does not depend on any axioms
'WitnessedDifference.SemiringCoarseGraining.all_lengths_iff_length_one' depends on axioms: [propext]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/source25_pair_transport_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/source25_pair_transport_axioms.txt`
- sha256: `12e0ff6114e564c8c7b55777fd826e3cfeb936e9f1bcd15ea3c2126e79b10092`
- words: 77

```text
Lean 4.33.1 standalone Source25PairTransport selected declaration audit
Source SHA-256: eb030bf1a1b4a1ae87e8ac52b1022a6aa725250fdedaf4fcf70e556b40117c90
Declarations audited: 10
Compilation exit code: 0
Axiom union: Quot.sound, propext

'WitnessedDifference.Source25PairTransport.sum_congr' depends on axioms: [propext]
'WitnessedDifference.Source25PairTransport.sum_zero' depends on axioms: [propext]
'WitnessedDifference.Source25PairTransport.sum_add' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.Source25PairTransport.sum_mul_right' depends on axioms: [propext]
'WitnessedDifference.Source25PairTransport.sum_swap' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.Source25PairTransport.incidence_entry' depends on axioms: [propext]
'WitnessedDifference.Source25PairTransport.matrix_push_is_source_fiber_sum' depends on axioms: [propext, Quot.sound]
'WitnessedDifference.Source25PairTransport.matrix_operator_equals_fiber_operator' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.Source25PairTransport.all_declared_steps_preserved_and_reflected' depends on axioms: [propext,
 Quot.sound]
'WitnessedDifference.Source25PairTransport.every_partial_run_and_paid_trace_preserved' depends on axioms: [propext,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/toric_syndrome_correspondence_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/toric_syndrome_correspondence_axioms.txt`
- sha256: `70c45373c7f691ec74706e2055514f1a5110048b953f32e942b6bec2f9d24864`
- words: 75

```text
Lean 4.33.1 standalone ToricSyndromeCorrespondence selected declaration audit
Source SHA-256: ff3829a6257475c3de7d4886359b5cb934ae15f8c704d5306b625e2d37dc9adf
Declarations audited: 9
Compilation exit code: 0
Axiom union: propext

'WitnessedDifference.ToricSyndromeCorrespondence.commutation_quotient_dimension' depends on axioms: [propext]
'WitnessedDifference.ToricSyndromeCorrespondence.quotient_at_L3' does not depend on any axioms
'WitnessedDifference.ToricSyndromeCorrespondence.face_rank' depends on axioms: [propext]
'WitnessedDifference.ToricSyndromeCorrespondence.star_rank' depends on axioms: [propext]
'WitnessedDifference.ToricSyndromeCorrespondence.logical_z1_in_face_kernel' does not depend on any axioms
'WitnessedDifference.ToricSyndromeCorrespondence.logical_z1_not_in_star_span' depends on axioms: [propext]
'WitnessedDifference.ToricSyndromeCorrespondence.logical_z1_weight' does not depend on any axioms
'WitnessedDifference.ToricSyndromeCorrespondence.row_flux_of_logical' does not depend on any axioms
'WitnessedDifference.ToricSyndromeCorrespondence.stars_have_zero_row_flux' does not depend on any axioms

```

## `atlas/archive/070_witnessed_difference_programme/lean4/axioms/trotter_observable_filtering_axioms.txt`

- original: `atlas/archive/070_witnessed_difference_programme/lean4/axioms/trotter_observable_filtering_axioms.txt`
- sha256: `38919dde420880c1aaee681aa765a1a3f2f26403fc793fb7b89df291fd6e6ca1`
- words: 127

```text
Lean 4.33.1 standalone TrotterObservableFiltering selected declaration audit
Source SHA-256: 4668cc41dcb6358f03fa103bd4e72f6607ec88aac4a5b326e7828b507db9bab5
Declarations audited: 15
Compilation exit code: 0
Axiom union: Classical.choice, Quot.sound, propext

'WitnessedDifference.TrotterObservableFiltering.paired_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.pair_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.margin_positivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.uniform_envelope_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.threshold_must_be_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.m1_value_cross_multiplication' does not depend on any axioms
'WitnessedDifference.TrotterObservableFiltering.staggered_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.subdivision_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.quotient_adapter_iff' does not depend on any axioms
'WitnessedDifference.TrotterObservableFiltering.kills_repairs_iff_translation_invariance' does not depend on any axioms
'WitnessedDifference.TrotterObservableFiltering.projector_adapter_kills_fixed_repairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.exact_cochain_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'WitnessedDifference.TrotterObservableFiltering.constant_is_not_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/070_witnessed_difference_programme/manifests/executable_reasoning_refinement.json`

- original: `atlas/archive/070_witnessed_difference_programme/manifests/executable_reasoning_refinement.json`
- sha256: `06f4f9122813c1314a588a516e5af720aa17fd161b85a81d6b790b600c89a242`
- words: 1171

```json
{
  "schema": "wdp-executable-refinement-v1",
  "authority_effect": "None",
  "status": "SCOPED_PASS",
  "base_commit": "8ac5da188390a93252614dfbb707f15d2c4fba42",
  "python": {
    "executable": "C:\\Users\\a343o\\.cache\\codex-runtimes\\codex-primary-runtime\\dependencies\\python\\python.exe",
    "version": "3.12.14 (main, Aug 25 2026, 14:01:42) [MSC v.1944 64 bit (AMD64)]"
  },
  "input_bindings": {
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/scripts/verify_reasoning_refinement.py": "31a72cca1186111beaeb77b9852a802042ee25e1bb8f2d7c7a7dc0576450df0a",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/reasoning.py": "8383b5558e079928942bee0098bca287f6ffe3b8027f8bf997bcb6de09e5cea8",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/reasoning_refinement.py": "58df3d492fc73bab38a7e1a7bb0cdf0f63d64d54a3b9b11b8863a4445768c57d",
    "lean4/lakefile.lean": "159a89da24a72c8eac976aa36e9619caaa21fc8b722694d746a21bef56354e9b",
    "lean4/lean-toolchain": "8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632",
    "lean4/research_programs/wdp_reasoning/ExecutableReasoning.lean": "45e84a8230275c507a559e30a2321fa2a01614460d64dceb03f5c3772bce9206",
    "lean4/research_programs/wdp_reasoning/ReasoningAxioms.lean": "3478e5702a14e75a0824563206dc52fd6a095556c99d192f887dc5880f0cda4f",
    "lean4/research_programs/wdp_reasoning/RefinementAxioms.lean": "09ac0b21525cbf7cd67af904346d7a44060296734cb7a55a68ccf82a30805df1",
    "lean4/research_programs/wdp_reasoning/WitnessedReasoning.lean": "f063fd17bccdcfe8d5fea07a0032a3bc171c35b2a4dae76879fbf0b14c71eda0",
    "omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning.rs": "ce2fe633cddd1bad4e4c4c94916e726e29b5a8b550239f19f3f1ccbdbb2c83da",
    "omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning_replay.rs": "ffb869c3e720a2d7ce8ac0e7c3ebdc6fde8539291a2693bd4373b4f327448504",
    "omega_engine/crates_rs/omega_wdp/src/examples/witnessed_reasoning_replay.rs": "b03478093837008d594c89afde5a2f4ec15b533d575ee21feb1f691351eb36b8",
    "omega_engine/crates_rs/tests/omega_wdp/witnessed_reasoning.rs": "356d754dec1f13adbc1d8b7c4bcd6eba8b0fdf6437327eae1a098b0af7dfe0d6",
    "omega_engine/crates_rs/tests/omega_wdp/witnessed_reasoning_replay.rs": "0db5b12bbb57779928bb95c6eabb683f23fda7df4a3d4709beca13c7b2ee1b89"
  },
  "checks": [
    {
      "id": "lean-version",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "--version"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "caa538834571fbbf53913bbde24b9fd3d9deac746137443a1c712d820e6a5b38"
    },
    {
      "id": "lean-build",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lake.exe",
        "build",
        "WdpReasoning"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e22bcbe19249208a03837e1a6453c6ca132994147e4dc2f82f3389604a45179c"
    },
    {
      "id": "axioms",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lake.exe",
        "env",
        "lean",
        "research_programs/wdp_reasoning/RefinementAxioms.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "dcece46a81d2d74fff911a2ac0a3314240be3879c88fd5984c45b5017abded8a"
    },
    {
      "id": "python-two-atom-0",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-0.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "01e7488b66905c00a109292026cfe3f8fb6a5eb6fe8b6935464c8c9893d8bf46",
      "source_sha256": "ccb5a205a8c8f89684b7914477618bebeab6a7d6dcb90919458a5e435fb8b483",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-128",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-128.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "8d575a9f77e6a95a4fb5f49d4e674b34618ae85f6cc6d9ba056f36b9f8daae8f",
      "source_sha256": "a93cded4a4a37dfa972dc63652d049e969046be879fd58e0bb35ebc62530b366",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-256",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-256.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "4defb4d4286e996b0a8aadbf18ba9d1ccb00c0ebfe720d4ed091ca12af76cfa1",
      "source_sha256": "b04b9d4965794ae697ae361b9ba9fed0f7d1abf6ae0dd78a16a79330b1296b93",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-384",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-384.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "a4412075db18857852a27e3035c013fde276a12c2e3f85e997326ff62275e899",
      "source_sha256": "1692de4d114efd3038df74c3ab7d890351fc59a3799ece510108a9ee8f24d34e",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-512",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-512.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "159c0e4afc4670226ba7f4a8903d285b2f89d199a72ec6009582cc3e065bc09b",
      "source_sha256": "d055247db6bfd37dd7bb7c29c21fb530f5af52f45d4d1c2439a788429ff4ab99",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-640",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-640.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "fa3644bb3a1f196405d6a8ff45e0ea26e5fd512e4e14e6e0c25baeca167eaf9c",
      "source_sha256": "3a6db9cd7c99631b3c1aef66b3cf0e73a5bab8ee9997f825ad1e58f761ba7ac0",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-768",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-768.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "fbf8e2f214b7935d05f4c3d5e28f9bb04450abfa81412184c2e97d06986716fe",
      "source_sha256": "5c29cd3bc737e272a144433544598f35749e810237ad33e4009c48629c97d025",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-896",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-896.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "d720faec4e20d678402d066deb2536b60590b091ac1fbcdc46a09553ba929064",
      "source_sha256": "a0afc694994b311b762806316b35480436eeb28cf6784f2b55b428194e6ff96c",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1024",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1024.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "b23201464fa3658916035b950386ede8010c424bb795565acea3fc26401da30b",
      "source_sha256": "4c03359d77e4c922442e07e32244eb3fd3760211f50abb4c9e988e1816d7da21",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1152",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1152.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "4b1830cc09f9616dfe0932063c74a9fcc7621286b877a5f27aeec6aed7f8873c",
      "source_sha256": "bc2d90dc1319bb15bd8e20855cf70b8ffc9bea8e700177f055e4b6db8a62400d",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1280",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1280.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "8a3035e5ceb8df0a26a4d5928639abc1e93913c029014ad3502ee6b171be9ade",
      "source_sha256": "562c7ff0b38d77a2525cb7dae1fe67e0203811f534695a0fbaefd61853043157",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1408",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1408.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "1a81735f51795ee00ddba0580adf5f8f6b186accbc1461f211e112546c19e314",
      "source_sha256": "b1107e59a6a6ba4fc9b305aff848dfca9466ec0002afd550f9f1eb8f0522e584",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1536",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1536.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "2c37fe021dc22a564fe462ff7e27b2aa222347b6b2f461bb06e39b66640ba700",
      "source_sha256": "600ff621417acf74662482c6e21239f5c521f032bc19ca7fbeacac9b2731dcf5",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1664",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1664.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "9a630a35af51c8e8c96e3e165562103311cdb9db90769c0e6f6d3cf72b12f879",
      "source_sha256": "1228457dc4b6209d2cdfea14bbef82c58a333d976b67dfb0a41780c118b176ac",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1792",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1792.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "ffa0589a961b96ac21ec46087e61b3c385de7123a7a1a29ee729935abe3f53ff",
      "source_sha256": "43f68cca71f7d107ed6ea4f888a3f7aa4dd9e973f78b70400be0d161f11d73f1",
      "theorems_checked": 128
    },
    {
      "id": "python-two-atom-1920",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-two-atom-1920.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "f811209f223f3d13421a75b147f99e0884b922093815134f1e209217234efd29",
      "source_sha256": "6360e67a5728ba48fdbe1a3471db4a7c4eab06eaadf72e4a8e99a8ef51e64d34",
      "theorems_checked": 128
    },
    {
      "id": "python-all-two-vertex-graphs",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-all-two-vertex-graphs.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "dc49926fca84e4323920691995218521ba0a88707cb2faa75ab4ab8b9970b5a0",
      "source_sha256": "38db19310b54fc6218ab3f891eac8fcea0477d1204ca08b22285f2b8b8298926",
      "theorems_checked": 64
    },
    {
      "id": "python-unicode",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-unicode.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "ddb11daeaad98f1b8d70c2057d681ceeced946949fe7498cbf52eccfd4533ed7",
      "source_sha256": "73171e25731fb8fd35d7cd75aa120839ad9515dadcb32200570db18300b95ee0",
      "theorems_checked": 1
    },
    {
      "id": "python-reject-forward",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-forward.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "e380cd7ad3cb9baf8b33e94a4f2312dd072e2994203277d30553c7e3cdda69e8",
      "source_sha256": "1f5de1e474a9c6883e068cf04b798c06032395b9c5642b8631c0968510c472fa",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-missing-premise",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-missing-premise.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "aa56693b00c9477b98823e854c943b0908899c270afb0d76bb8e770e1d9c6de4",
      "source_sha256": "c8fbb8b0c43a522ecec4e1aad67e2bdf3367d14e086d7733e4f70c369af6ae3d",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-forged-fact",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-forged-fact.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "51293c9ed1b2c86ab29e10edb13413f13c262cf60aa3d251a45da677ae10eb52",
      "source_sha256": "3d8791b1b00636fbcc37e75fa75e81c27674706eddd8e9d6c8324e03096dac43",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-empty",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-empty.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "22999593c20f685eaf9881508bd03ba3a379f30230b16e6c6232af2f12064956",
      "source_sha256": "6c8694141dd8b0f3b0fb15a01aee7d62111d3ad94827d11fdd7a1594d567de71",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-rule-index",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-rule-index.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "62a800a6f7661bd468bf54b4bce2ae780ab6bfe73dd1914886f4e2ccb38527cd",
      "source_sha256": "de3082260d5e55b49a0172f0007e5b68f608acee2b2e65d0c0e64150c9984dc1",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-wrong-goal",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-wrong-goal.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "cfa2a6004de661acd93b77d4ef57b85f6038c76dd5e7c72f980bbaff27664168",
      "source_sha256": "98401e4bfc9c12a1bebe01bfc8a7ff87599baaa6739012d6fb1b620d87b0a089",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-carrier",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-carrier.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "915aa590aa519326d323067aef61da98df5c671293d337537af8dde0ad0d45ef",
      "source_sha256": "95fe62eab080be8601b87fe666082c9e0be3dd6ca8876ed03e67715d9572d082",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-closure",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-closure.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "92ec8eece5ebcdc6c006b556f7e1071555b0f9b404693bd726ee970d33d36b4f",
      "source_sha256": "9c20ce41b9a2ebcc6b5154694dbeb11a96460674aad3a97d30ee964437ff402a",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-model-goal",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-model-goal.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "231252f5a310b2ae74d55bd4a6c0c3dff6b701fda0b12e3ce129b5722798ad25",
      "source_sha256": "5c6ac6645d98c20cf53b577e2466fe153253cfd3dc6af85e835ee60a3ceb081d",
      "theorems_checked": 0
    },
    {
      "id": "python-reject-model-facts",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\python-reject-model-facts.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "6e7bcf6642a23fc82a69acbd69d29d30e50a153463ac4a2eeecce9b49a8c6726",
      "source_sha256": "f422b4e40c9d004ba3a7a4e607d515267e99d48b924b5c7f5ccb9331daf4263f",
      "theorems_checked": 0
    },
    {
      "id": "python-live-adapter",
      "status": "KERNEL_ACCEPTED",
      "judgment": "derivable",
      "source_sha256": "73171e25731fb8fd35d7cd75aa120839ad9515dadcb32200570db18300b95ee0",
      "theory_digest": "46f1a6295850d61da3c4c24ee1f21e94728fec0bf08ea2fbf48c041ab9c54015",
      "goal": 1,
      "output_sha256": "ddb11daeaad98f1b8d70c2057d681ceeced946949fe7498cbf52eccfd4533ed7"
    },
    {
      "id": "rust-version",
      "command": [
        "C:\\Users\\a343o\\source\\repos\\.rustup\\toolchains\\stable-x86_64-pc-windows-msvc\\bin\\rustc.exe",
        "--version"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "8dc912acd5bfeafc70b01b1d2a2afb0844afa02f5dba2f1ae8d5c212d005afb6"
    },
    {
      "id": "rust-module",
      "command": [
        "C:\\Users\\a343o\\source\\repos\\.rustup\\toolchains\\stable-x86_64-pc-windows-msvc\\bin\\rustc.exe",
        "--edition=2021",
        "--crate-type=lib",
        "--crate-name=omega_wdp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\selected_native.rs",
        "--out-dir",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    },
    {
      "id": "rust-build-witnessed_reasoning",
      "command": [
        "C:\\Users\\a343o\\source\\repos\\.rustup\\toolchains\\stable-x86_64-pc-windows-msvc\\bin\\rustc.exe",
        "--edition=2021",
        "--test",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine\\crates_rs\\tests\\omega_wdp\\witnessed_reasoning.rs",
        "--extern",
        "omega_wdp=C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\libomega_wdp.rlib",
        "-o",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\witnessed_reasoning_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    },
    {
      "id": "rust-test-witnessed_reasoning",
      "command": [
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\witnessed_reasoning_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e574ceba233d7b96a4d39f2b7f4f3ecb5b3ec18a7e110d90559fd7001b9f701c"
    },
    {
      "id": "rust-build-witnessed_reasoning_replay",
      "command": [
        "C:\\Users\\a343o\\source\\repos\\.rustup\\toolchains\\stable-x86_64-pc-windows-msvc\\bin\\rustc.exe",
        "--edition=2021",
        "--test",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine\\crates_rs\\tests\\omega_wdp\\witnessed_reasoning_replay.rs",
        "--extern",
        "omega_wdp=C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\libomega_wdp.rlib",
        "-o",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\witnessed_reasoning_replay_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    },
    {
      "id": "rust-test-witnessed_reasoning_replay",
      "command": [
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\witnessed_reasoning_replay_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "ddcde23d1b4cccf49297c30ed41d0a1c6d239b53c248c936ae928cde659fac5d"
    },
    {
      "id": "rust-emitter-build",
      "command": [
        "C:\\Users\\a343o\\source\\repos\\.rustup\\toolchains\\stable-x86_64-pc-windows-msvc\\bin\\rustc.exe",
        "--edition=2021",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine\\crates_rs\\omega_wdp\\src\\examples\\witnessed_reasoning_replay.rs",
        "--extern",
        "omega_wdp=C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\libomega_wdp.rlib",
        "-o",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native_replay.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    },
    {
      "id": "rust-emitter",
      "command": [
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native_replay.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-corpus"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "1508e618fbca3039644a604b0d1d825d1ea290aaa00d2796229325eaaf2e9e58"
    },
    {
      "id": "native-accept_duplicate",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-accept_duplicate.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "cc0f8a072b816c7fe8a091015359cdb7d2105c93f8e4abf03c6deb98ed4bc00f",
      "source_sha256": "126fd8e7cfcfda6b739ef5e66fe188b7de3114b83a8801a1e21b8754cd0256bd",
      "theorems_checked": 1
    },
    {
      "id": "native-accept_empty_premise",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-accept_empty_premise.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "cc0f8a072b816c7fe8a091015359cdb7d2105c93f8e4abf03c6deb98ed4bc00f",
      "source_sha256": "3ed344a7460b7d6fee0b04833fe74ea1612ceaa838f9a9630e2b5e601448e932",
      "theorems_checked": 1
    },
    {
      "id": "native-accept_model",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-accept_model.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "f13f9172ad95363e77dbb486e8c1c0378fee3392ba7575340215c6ec22e1d134",
      "source_sha256": "59e8275e066c310ddf64812b3f093041049e8d9bc0adaca8cd0dda227c745bb4",
      "theorems_checked": 1
    },
    {
      "id": "native-accept_proof",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-accept_proof.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_rejection": false,
      "output_sha256": "cc0f8a072b816c7fe8a091015359cdb7d2105c93f8e4abf03c6deb98ed4bc00f",
      "source_sha256": "0eb3f03f7743bb704f14d8d43cd5ef2d28df9b80158b7a933fa0c17ad77442b1",
      "theorems_checked": 1
    },
    {
      "id": "native-reject_closure",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_closure.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "dbfd202cdc965894e72225c3be93ceff8b0fd53f5b272b6b2597ae62b86cafc5",
      "source_sha256": "0d50dbc1a14142286cfe02664506507970f1f65c7fa5fffe27ef4523dce386ef",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_fact",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_fact.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "b263a55fbdd06ca9a29ebf4c3bdaff18e7d9d7e5028189ab08f3d920b928a09c",
      "source_sha256": "c2d9f361c5fb1eb1785e60858c706f6c692c798c5ea19ddcaded5dc1b40a196b",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_forward",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_forward.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "1be47b851315b10e696a8ec0d0234451cd540281fb39443a430c1d112a3798fb",
      "source_sha256": "2772284b103d8547f821da7cbddf8648a2e06731cbb29ffbeecc2af3784d8f73",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_goal",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_goal.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "80127413b18357cbd1383feb7a1bd5cee81379698fc7ff44da5abe524c1f6cb6",
      "source_sha256": "7e702eacb9f6a2f155c0baa55ee56ccc6c5335d1f883452c0098cd5ffdfe7129",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_length",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_length.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "555593159b1d3315a8f2302299cf55f72b713ec854ff063c6c7dd428075c3a22",
      "source_sha256": "2f5c63dad5277a6622fd0a271375193614c2b513fcd409ce2502a954ba1b4186",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_rule",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_rule.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "8529706c3a396f1e3bdf08eee69f14cc67a293996ee66bd1f95737fd819bd014",
      "source_sha256": "cbc4adc4a5dff0a52d39ba0ba4d03a4d9263186f4245f2154e7b870eb758cadc",
      "theorems_checked": 0
    },
    {
      "id": "native-reject_source",
      "command": [
        "C:\\Users\\a343o\\.elan\\toolchains\\leanprover--lean4---v4.34.1\\bin\\lean.exe",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\pr1148-review\\verified\\native-reject_source.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 1,
      "expected_rejection": true,
      "output_sha256": "eb0a3bc2fd0060009a0c3451eeb0f06aa104a0310f480445c0ad292cabc691d2",
      "source_sha256": "ed44faf14f8658b9c81df791bac18f285cf942a859d238be8e8fedb961e35ac8",
      "theorems_checked": 0
    }
  ],
  "python_kernel_cases": 2048,
  "graph_kernel_cases": 64,
  "python_mutation_refusals": 10,
  "native_kernel_cases": 11,
  "formal_declarations": 17,
  "limits": [
    "Lean executable checker refinement is proved for arbitrary finite inputs",
    "Python/Rust serializers and source semantics are tested, not formally verified",
    "Foreign solver termination and completeness are not formally refined here",
    "Selected Rust modules only; no full crate or historical Mathlib build",
    "Toolchain/runtime and compiler trust remain explicit; no publication or authority claim"
  ]
}

```

## `atlas/archive/070_witnessed_difference_programme/manifests/question_encoding_experiment.json`

- original: `atlas/archive/070_witnessed_difference_programme/manifests/question_encoding_experiment.json`
- sha256: `ea07b45b30400a1e0371daca5eaa94fd23bdaf26669f320342e27662cd5fffac`
- words: 6090

```json
{
  "authority_effect": "None",
  "evidence_scope": "Exhaustive bounded integer-quadratic fixture; no empirical or unrestricted soundness claim.",
  "experiment": {
    "audit_task_candidate_pairs": 28125,
    "audit_work_in_strategy_counts": false,
    "authority_effect": "None",
    "candidate_count": 125,
    "closed_wrong_task_candidate_pairs": 28000,
    "closure_only_colliding_tasks": 125,
    "coefficient_bound": 2,
    "compiled_source_sha256": {
      "vendor/engine/Cargo.lock": "4648ef8d089c2bb0c05ca1816bd0566eae0a9fcd2777a717bc2fb7358ce91559",
      "vendor/engine/engine_category_theory/src/finite_report_query.rs": "5a12a5611f124c07cc58203c8a0508863e13d905d8ce7d623bb07a9b9870cd28",
      "vendor/engine/engine_functional/src/gamma2.rs": "928b4eb4b5437e3716fcb0faeb7f1fcc735570bca7c7593df9f4454f1b4d6edd",
      "vendor/engine/engine_wdp/src/examples/question_preserving_encoding.rs": "79e00e976ab8dec87f219bbf1adddbd80c470bdab1ce60c881bba771af60c3d0",
      "vendor/engine/engine_wdp/src/question_preserving_encoding.rs": "25e056b6b492994335c1295dfcdea2af86b1d0a009935dfa82f9e03ef03efd3c",
      "vendor/engine/tests/engine_wdp/test_question_preserving_encoding.rs": "4b5aa5ea85e6263b924f610f932ef1717685e241c3efff2026de966e2a836451"
    },
    "conclusion": "Both reconstruction routes reduce checker calls against enumeration; the cochain route has no checker-call advantage over direct reconstruction and adds parsing/closure data.",
    "controls": {
      "changed_task_refusal": "TASK_MISMATCH",
      "coherent_wrong_rejected": true,
      "correct_accepted": true,
      "corrupt_edge_refusal": "NON_CLOSED_REPORT",
      "same_unanchored_report": true
    },
    "cost_scope": "Logical single-run strategy counts; exhaustive audit and duplicate diagnostic assertions are separate. Task headers, proposal arithmetic, JSON byte costs and wall time are not converted to a common cost.",
    "domain": "integer_quadratic_antiderivative_at_zero_v1",
    "satisfiable_tasks": 125,
    "schema_version": 1,
    "strategies": [
      {
        "candidate_integer_fields_sent": 0,
        "checker_calls": 20375,
        "checker_coefficient_comparisons": 61125,
        "gamma2_evaluations": 0,
        "name": "enumerate_then_check",
        "report_parses": 0
      },
      {
        "candidate_integer_fields_sent": 375,
        "checker_calls": 125,
        "checker_coefficient_comparisons": 375,
        "gamma2_evaluations": 0,
        "name": "direct_reconstruct_then_check",
        "report_parses": 125
      },
      {
        "candidate_integer_fields_sent": 500,
        "checker_calls": 125,
        "checker_coefficient_comparisons": 375,
        "gamma2_evaluations": 125,
        "name": "cochain_reconstruct_then_check",
        "report_parses": 125
      }
    ],
    "task_count": 225,
    "tasks": [
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 1,
        "solution": [
          -2,
          -2,
          -2
        ],
        "task": {
          "derivative": [
            -2,
            -4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 2,
        "solution": [
          -2,
          -2,
          -1
        ],
        "task": {
          "derivative": [
            -2,
            -2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 3,
        "solution": [
          -2,
          -2,
          0
        ],
        "task": {
          "derivative": [
            -2,
            0
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 4,
        "solution": [
          -2,
          -2,
          1
        ],
        "task": {
          "derivative": [
            -2,
            2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 5,
        "solution": [
          -2,
          -2,
          2
        ],
        "task": {
          "derivative": [
            -2,
            4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 6,
        "solution": [
          -2,
          -1,
          -2
        ],
        "task": {
          "derivative": [
            -1,
            -4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 7,
        "solution": [
          -2,
          -1,
          -1
        ],
        "task": {
          "derivative": [
            -1,
            -2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 8,
        "solution": [
          -2,
          -1,
          0
        ],
        "task": {
          "derivative": [
            -1,
            0
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 9,
        "solution": [
          -2,
          -1,
          1
        ],
        "task": {
          "derivative": [
            -1,
            2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 10,
        "solution": [
          -2,
          -1,
          2
        ],
        "task": {
          "derivative": [
            -1,
            4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 11,
        "solution": [
          -2,
          0,
          -2
        ],
        "task": {
          "derivative": [
            0,
            -4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 12,
        "solution": [
          -2,
          0,
          -1
        ],
        "task": {
          "derivative": [
            0,
            -2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 13,
        "solution": [
          -2,
          0,
          0
        ],
        "task": {
          "derivative": [
            0,
            0
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 14,
        "solution": [
          -2,
          0,
          1
        ],
        "task": {
          "derivative": [
            0,
            2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 15,
        "solution": [
          -2,
          0,
          2
        ],
        "task": {
          "derivative": [
            0,
            4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 16,
        "solution": [
          -2,
          1,
          -2
        ],
        "task": {
          "derivative": [
            1,
            -4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 17,
        "solution": [
          -2,
          1,
          -1
        ],
        "task": {
          "derivative": [
            1,
            -2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 18,
        "solution": [
          -2,
          1,
          0
        ],
        "task": {
          "derivative": [
            1,
            0
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 19,
        "solution": [
          -2,
          1,
          1
        ],
        "task": {
          "derivative": [
            1,
            2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 20,
        "solution": [
          -2,
          1,
          2
        ],
        "task": {
          "derivative": [
            1,
            4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 21,
        "solution": [
          -2,
          2,
          -2
        ],
        "task": {
          "derivative": [
            2,
            -4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 22,
        "solution": [
          -2,
          2,
          -1
        ],
        "task": {
          "derivative": [
            2,
            -2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 23,
        "solution": [
          -2,
          2,
          0
        ],
        "task": {
          "derivative": [
            2,
            0
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            1
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 24,
        "solution": [
          -2,
          2,
          1
        ],
        "task": {
          "derivative": [
            2,
            2
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            3
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 25,
        "solution": [
          -2,
          2,
          2
        ],
        "task": {
          "derivative": [
            2,
            4
          ],
          "value_at_zero": -2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 26,
        "solution": [
          -1,
          -2,
          -2
        ],
        "task": {
          "derivative": [
            -2,
            -4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 27,
        "solution": [
          -1,
          -2,
          -1
        ],
        "task": {
          "derivative": [
            -2,
            -2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 28,
        "solution": [
          -1,
          -2,
          0
        ],
        "task": {
          "derivative": [
            -2,
            0
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 29,
        "solution": [
          -1,
          -2,
          1
        ],
        "task": {
          "derivative": [
            -2,
            2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 30,
        "solution": [
          -1,
          -2,
          2
        ],
        "task": {
          "derivative": [
            -2,
            4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 31,
        "solution": [
          -1,
          -1,
          -2
        ],
        "task": {
          "derivative": [
            -1,
            -4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 32,
        "solution": [
          -1,
          -1,
          -1
        ],
        "task": {
          "derivative": [
            -1,
            -2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 33,
        "solution": [
          -1,
          -1,
          0
        ],
        "task": {
          "derivative": [
            -1,
            0
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 34,
        "solution": [
          -1,
          -1,
          1
        ],
        "task": {
          "derivative": [
            -1,
            2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 35,
        "solution": [
          -1,
          -1,
          2
        ],
        "task": {
          "derivative": [
            -1,
            4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 36,
        "solution": [
          -1,
          0,
          -2
        ],
        "task": {
          "derivative": [
            0,
            -4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 37,
        "solution": [
          -1,
          0,
          -1
        ],
        "task": {
          "derivative": [
            0,
            -2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 38,
        "solution": [
          -1,
          0,
          0
        ],
        "task": {
          "derivative": [
            0,
            0
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 39,
        "solution": [
          -1,
          0,
          1
        ],
        "task": {
          "derivative": [
            0,
            2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 40,
        "solution": [
          -1,
          0,
          2
        ],
        "task": {
          "derivative": [
            0,
            4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 41,
        "solution": [
          -1,
          1,
          -2
        ],
        "task": {
          "derivative": [
            1,
            -4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 42,
        "solution": [
          -1,
          1,
          -1
        ],
        "task": {
          "derivative": [
            1,
            -2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 43,
        "solution": [
          -1,
          1,
          0
        ],
        "task": {
          "derivative": [
            1,
            0
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 44,
        "solution": [
          -1,
          1,
          1
        ],
        "task": {
          "derivative": [
            1,
            2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 45,
        "solution": [
          -1,
          1,
          2
        ],
        "task": {
          "derivative": [
            1,
            4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 46,
        "solution": [
          -1,
          2,
          -2
        ],
        "task": {
          "derivative": [
            2,
            -4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 47,
        "solution": [
          -1,
          2,
          -1
        ],
        "task": {
          "derivative": [
            2,
            -2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 48,
        "solution": [
          -1,
          2,
          0
        ],
        "task": {
          "derivative": [
            2,
            0
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            1
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 49,
        "solution": [
          -1,
          2,
          1
        ],
        "task": {
          "derivative": [
            2,
            2
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            3
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 50,
        "solution": [
          -1,
          2,
          2
        ],
        "task": {
          "derivative": [
            2,
            4
          ],
          "value_at_zero": -1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 51,
        "solution": [
          0,
          -2,
          -2
        ],
        "task": {
          "derivative": [
            -2,
            -4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 52,
        "solution": [
          0,
          -2,
          -1
        ],
        "task": {
          "derivative": [
            -2,
            -2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 53,
        "solution": [
          0,
          -2,
          0
        ],
        "task": {
          "derivative": [
            -2,
            0
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 54,
        "solution": [
          0,
          -2,
          1
        ],
        "task": {
          "derivative": [
            -2,
            2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 55,
        "solution": [
          0,
          -2,
          2
        ],
        "task": {
          "derivative": [
            -2,
            4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 56,
        "solution": [
          0,
          -1,
          -2
        ],
        "task": {
          "derivative": [
            -1,
            -4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 57,
        "solution": [
          0,
          -1,
          -1
        ],
        "task": {
          "derivative": [
            -1,
            -2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 58,
        "solution": [
          0,
          -1,
          0
        ],
        "task": {
          "derivative": [
            -1,
            0
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 59,
        "solution": [
          0,
          -1,
          1
        ],
        "task": {
          "derivative": [
            -1,
            2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 60,
        "solution": [
          0,
          -1,
          2
        ],
        "task": {
          "derivative": [
            -1,
            4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 61,
        "solution": [
          0,
          0,
          -2
        ],
        "task": {
          "derivative": [
            0,
            -4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 62,
        "solution": [
          0,
          0,
          -1
        ],
        "task": {
          "derivative": [
            0,
            -2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 63,
        "solution": [
          0,
          0,
          0
        ],
        "task": {
          "derivative": [
            0,
            0
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 64,
        "solution": [
          0,
          0,
          1
        ],
        "task": {
          "derivative": [
            0,
            2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 65,
        "solution": [
          0,
          0,
          2
        ],
        "task": {
          "derivative": [
            0,
            4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 66,
        "solution": [
          0,
          1,
          -2
        ],
        "task": {
          "derivative": [
            1,
            -4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 67,
        "solution": [
          0,
          1,
          -1
        ],
        "task": {
          "derivative": [
            1,
            -2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 68,
        "solution": [
          0,
          1,
          0
        ],
        "task": {
          "derivative": [
            1,
            0
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 69,
        "solution": [
          0,
          1,
          1
        ],
        "task": {
          "derivative": [
            1,
            2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 70,
        "solution": [
          0,
          1,
          2
        ],
        "task": {
          "derivative": [
            1,
            4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 71,
        "solution": [
          0,
          2,
          -2
        ],
        "task": {
          "derivative": [
            2,
            -4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 72,
        "solution": [
          0,
          2,
          -1
        ],
        "task": {
          "derivative": [
            2,
            -2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 73,
        "solution": [
          0,
          2,
          0
        ],
        "task": {
          "derivative": [
            2,
            0
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            1
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 74,
        "solution": [
          0,
          2,
          1
        ],
        "task": {
          "derivative": [
            2,
            2
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            3
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 75,
        "solution": [
          0,
          2,
          2
        ],
        "task": {
          "derivative": [
            2,
            4
          ],
          "value_at_zero": 0
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 76,
        "solution": [
          1,
          -2,
          -2
        ],
        "task": {
          "derivative": [
            -2,
            -4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 77,
        "solution": [
          1,
          -2,
          -1
        ],
        "task": {
          "derivative": [
            -2,
            -2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 78,
        "solution": [
          1,
          -2,
          0
        ],
        "task": {
          "derivative": [
            -2,
            0
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 79,
        "solution": [
          1,
          -2,
          1
        ],
        "task": {
          "derivative": [
            -2,
            2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 80,
        "solution": [
          1,
          -2,
          2
        ],
        "task": {
          "derivative": [
            -2,
            4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 81,
        "solution": [
          1,
          -1,
          -2
        ],
        "task": {
          "derivative": [
            -1,
            -4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 82,
        "solution": [
          1,
          -1,
          -1
        ],
        "task": {
          "derivative": [
            -1,
            -2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 83,
        "solution": [
          1,
          -1,
          0
        ],
        "task": {
          "derivative": [
            -1,
            0
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 84,
        "solution": [
          1,
          -1,
          1
        ],
        "task": {
          "derivative": [
            -1,
            2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 85,
        "solution": [
          1,
          -1,
          2
        ],
        "task": {
          "derivative": [
            -1,
            4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 86,
        "solution": [
          1,
          0,
          -2
        ],
        "task": {
          "derivative": [
            0,
            -4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 87,
        "solution": [
          1,
          0,
          -1
        ],
        "task": {
          "derivative": [
            0,
            -2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 88,
        "solution": [
          1,
          0,
          0
        ],
        "task": {
          "derivative": [
            0,
            0
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 89,
        "solution": [
          1,
          0,
          1
        ],
        "task": {
          "derivative": [
            0,
            2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 90,
        "solution": [
          1,
          0,
          2
        ],
        "task": {
          "derivative": [
            0,
            4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 91,
        "solution": [
          1,
          1,
          -2
        ],
        "task": {
          "derivative": [
            1,
            -4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 92,
        "solution": [
          1,
          1,
          -1
        ],
        "task": {
          "derivative": [
            1,
            -2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 93,
        "solution": [
          1,
          1,
          0
        ],
        "task": {
          "derivative": [
            1,
            0
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 94,
        "solution": [
          1,
          1,
          1
        ],
        "task": {
          "derivative": [
            1,
            2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 95,
        "solution": [
          1,
          1,
          2
        ],
        "task": {
          "derivative": [
            1,
            4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 96,
        "solution": [
          1,
          2,
          -2
        ],
        "task": {
          "derivative": [
            2,
            -4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 97,
        "solution": [
          1,
          2,
          -1
        ],
        "task": {
          "derivative": [
            2,
            -2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 98,
        "solution": [
          1,
          2,
          0
        ],
        "task": {
          "derivative": [
            2,
            0
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            1
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 99,
        "solution": [
          1,
          2,
          1
        ],
        "task": {
          "derivative": [
            2,
            2
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            3
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 100,
        "solution": [
          1,
          2,
          2
        ],
        "task": {
          "derivative": [
            2,
            4
          ],
          "value_at_zero": 1
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 101,
        "solution": [
          2,
          -2,
          -2
        ],
        "task": {
          "derivative": [
            -2,
            -4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 102,
        "solution": [
          2,
          -2,
          -1
        ],
        "task": {
          "derivative": [
            -2,
            -2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            -1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 103,
        "solution": [
          2,
          -2,
          0
        ],
        "task": {
          "derivative": [
            -2,
            0
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 104,
        "solution": [
          2,
          -2,
          1
        ],
        "task": {
          "derivative": [
            -2,
            2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -2,
            3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 105,
        "solution": [
          2,
          -2,
          2
        ],
        "task": {
          "derivative": [
            -2,
            4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 106,
        "solution": [
          2,
          -1,
          -2
        ],
        "task": {
          "derivative": [
            -1,
            -4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 107,
        "solution": [
          2,
          -1,
          -1
        ],
        "task": {
          "derivative": [
            -1,
            -2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            -1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 108,
        "solution": [
          2,
          -1,
          0
        ],
        "task": {
          "derivative": [
            -1,
            0
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 109,
        "solution": [
          2,
          -1,
          1
        ],
        "task": {
          "derivative": [
            -1,
            2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            -1,
            3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 110,
        "solution": [
          2,
          -1,
          2
        ],
        "task": {
          "derivative": [
            -1,
            4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 111,
        "solution": [
          2,
          0,
          -2
        ],
        "task": {
          "derivative": [
            0,
            -4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 112,
        "solution": [
          2,
          0,
          -1
        ],
        "task": {
          "derivative": [
            0,
            -2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            -1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 113,
        "solution": [
          2,
          0,
          0
        ],
        "task": {
          "derivative": [
            0,
            0
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 114,
        "solution": [
          2,
          0,
          1
        ],
        "task": {
          "derivative": [
            0,
            2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            0,
            3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 115,
        "solution": [
          2,
          0,
          2
        ],
        "task": {
          "derivative": [
            0,
            4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 116,
        "solution": [
          2,
          1,
          -2
        ],
        "task": {
          "derivative": [
            1,
            -4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 117,
        "solution": [
          2,
          1,
          -1
        ],
        "task": {
          "derivative": [
            1,
            -2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            -1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 118,
        "solution": [
          2,
          1,
          0
        ],
        "task": {
          "derivative": [
            1,
            0
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 119,
        "solution": [
          2,
          1,
          1
        ],
        "task": {
          "derivative": [
            1,
            2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            1,
            3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 120,
        "solution": [
          2,
          1,
          2
        ],
        "task": {
          "derivative": [
            1,
            4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 121,
        "solution": [
          2,
          2,
          -2
        ],
        "task": {
          "derivative": [
            2,
            -4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 122,
        "solution": [
          2,
          2,
          -1
        ],
        "task": {
          "derivative": [
            2,
            -2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            -1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 123,
        "solution": [
          2,
          2,
          0
        ],
        "task": {
          "derivative": [
            2,
            0
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            1
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 124,
        "solution": [
          2,
          2,
          1
        ],
        "task": {
          "derivative": [
            2,
            2
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      },
      {
        "closure_only_factorable": true,
        "cochain_reconstruction_checker_calls": 0,
        "direct_reconstruction_checker_calls": 0,
        "enumeration_checker_calls": 125,
        "solution": null,
        "task": {
          "derivative": [
            2,
            3
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": true
      },
      {
        "closure_only_factorable": false,
        "cochain_reconstruction_checker_calls": 1,
        "direct_reconstruction_checker_calls": 1,
        "enumeration_checker_calls": 125,
        "solution": [
          2,
          2,
          2
        ],
        "task": {
          "derivative": [
            2,
            4
          ],
          "value_at_zero": 2
        },
        "unanchored_factorable": false
      }
    ],
    "unanchored_colliding_tasks": 101,
    "unsatisfiable_tasks": 100
  },
  "schema_version": 1,
  "source_sha256": {
    "vendor/engine/Cargo.lock": "4648ef8d089c2bb0c05ca1816bd0566eae0a9fcd2777a717bc2fb7358ce91559",
    "vendor/engine/engine_category_theory/src/finite_report_query.rs": "5a12a5611f124c07cc58203c8a0508863e13d905d8ce7d623bb07a9b9870cd28",
    "vendor/engine/engine_functional/src/gamma2.rs": "928b4eb4b5437e3716fcb0faeb7f1fcc735570bca7c7593df9f4454f1b4d6edd",
    "vendor/engine/engine_wdp/src/examples/question_preserving_encoding.rs": "79e00e976ab8dec87f219bbf1adddbd80c470bdab1ce60c881bba771af60c3d0",
    "vendor/engine/engine_wdp/src/question_preserving_encoding.rs": "25e056b6b492994335c1295dfcdea2af86b1d0a009935dfa82f9e03ef03efd3c",
    "vendor/engine/tests/engine_wdp/test_question_preserving_encoding.rs": "4b5aa5ea85e6263b924f610f932ef1717685e241c3efff2026de966e2a836451"
  }
}

```

## `atlas/archive/070_witnessed_difference_programme/manifests/witnessed_reasoning_verification.json`

- original: `atlas/archive/070_witnessed_difference_programme/manifests/witnessed_reasoning_verification.json`
- sha256: `a20ad3578de45179a5b6c98c2c6ee8fdde93fc52a29216eaff1198a14cafd32a`
- words: 913

```json
{
  "schema": "wdp-witnessed-reasoning-verification-v1",
  "date": "2026-10-16",
  "base_commit": "600de4d3c0eb44da1b637f564e649f8c8003ffb8",
  "authority_effect": "None",
  "status": "SCOPED_PASS",
  "scope": "Abstract Lean calculus; Python finite search, graph decoder and certificate checkers; freshly compiled selected Rust certificate module.",
  "limits": [
    "No executable-to-Lean refinement proof",
    "No full omega_wdp crate or historical Mathlib monograph build claimed",
    "Strict planner retains 43 unavailable external citations, excluded from the new theorem evidence",
    "Repository Lean pin is 4.34.0; local targeted build used installed 4.34.1",
    "No empirical adequacy, full programme completion, or Zenodo publication claim"
  ],
  "input_bindings": {
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md": "8fdd73ff147abefb3c521ee9dc38bbfa05768178fcc0eb6a70f795aa9e9dfa39",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md": "124b15a3b0a94ca75e98e7af5c4a7d3fad0bca06564a9953e16010569bcbe9d7",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/docs/derivations/witnessed_reasoning_calculus.md": "1e99b39177375d53ad95d3220552aac7728e4f3b02a352feafbeb80b213ca21b",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/reasoning.py": "8383b5558e079928942bee0098bca287f6ffe3b8027f8bf997bcb6de09e5cea8",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_reasoning.py": "7f1f64b6b4ba4daf4453ff1410bdccc308f73b008f13cf9d4f1feba9ed8f05ba",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/code/tests/python/unit_tests/test_paper_contract.py": "a9166fa001aac5adea9a4bd3311d9683cf56546eb1c02b62cfd3c014dda31bc8",
    "atlas/papers/finite_obstruction_calculus/witnessed_difference_programme/scripts/check_paper_contract.py": "ba5fd8239865f835770ba6ec9b68b6d159b3b6a3095df455f3aa77b5324f3d99",
    "lean4/lakefile.lean": "85a4e471cb0d4c09e3a54fade3b15239072fb12d3f70ca618216d061fba17596",
    "lean4/lean-toolchain": "8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632",
    "lean4/research_programs/wdp_reasoning/WitnessedReasoning.lean": "f063fd17bccdcfe8d5fea07a0032a3bc171c35b2a4dae76879fbf0b14c71eda0",
    "lean4/research_programs/wdp_reasoning/ReasoningAxioms.lean": "3478e5702a14e75a0824563206dc52fd6a095556c99d192f887dc5880f0cda4f",
    "omega_engine/crates_rs/omega_wdp/src/witnessed_reasoning.rs": "ce2fe633cddd1bad4e4c4c94916e726e29b5a8b550239f19f3f1ccbdbb2c83da",
    "omega_engine/crates_rs/tests/omega_wdp/witnessed_reasoning.rs": "356d754dec1f13adbc1d8b7c4bcd6eba8b0fdf6437327eae1a098b0af7dfe0d6",
    "omega_engine/crates_rs/omega_wdp/Cargo.toml": "9cff985656a8ff87bfbb3bdce1636c8b03e5a45f90e4e64195728cb005fd8725",
    "omega_engine/crates_rs/omega_wdp/src/lib.rs": "0372d1d2686c6d8dc5e908a5a94e30117196d3e3206ffe42f91dfc32e7aa0d51",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/goal_dag.py": "0329ffd027c0a71a29d8d64c02f6f7aeab299961ace5b86af04dbf5db4f27fd2",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/test_goal_dag.py": "9fd08a3288648912b50c93465f7466587d61e8370047cd3f8e08981017d777e7",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/goal_dag.jsonl": "09c82a8f813353e3624b0f8957ce9cc3980ce5c42191096e1daa104d7afafdec",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/implementation_links.py": "06c35a6b54b2d569dced58344f091f244a95d2b0301b59e7cf7bece484fdc377",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/wdp_rust_routes.jsonl": "06795df7261462227e8f45c64b79290eb04222dad51ac531ea89c4fc10e3dc1e",
    "omega_engine_atlas/coda_atlas/F004_papers/plans/paper_math_dags/paper_dag.jsonl": "274ddecec59394cfdae78785faa99e45dbe562f9103f2c6d00a3329997a28c38"
  },
  "checks": [
    {
      "id": "python",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "-p",
        "no:cacheprovider",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\final-python-temp",
        "code/unit_tests/test_reasoning.py",
        "code/tests/python/unit_tests/test_paper_contract.py",
        "-q"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\finite_obstruction_calculus\\witnessed_difference_programme",
      "exit_code": 0,
      "output_sha256": "b172bbe520a7e3923aeb3dbed69278ed1f4489c96e1e18a7ae1a1c3db705033d",
      "result_tail": [
        "........................................................................ [ 92%]",
        "......                                                                   [100%]",
        "78 passed in 61.75s (0:01:01)"
      ],
      "note": "Completed run on unchanged final inputs; retained through planner retry."
    },
    {
      "id": "planner-tests",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "-m",
        "pytest",
        "-o",
        "addopts=",
        "-o",
        "faulthandler_timeout=45",
        "-p",
        "no:cacheprovider",
        "--basetemp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\planner-fresh-3",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\plans\\test_goal_dag.py",
        "-q"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "output_sha256": "c8f03fd276ad177835a33fb1c6d87fa0a560083d541135b0c5e5f9f3a2d74583",
      "result_tail": [
        "........................................................................ [ 94%]",
        "....                                                                     [100%]",
        "76 passed in 133.56s (0:02:13)"
      ],
      "note": "Completed run on unchanged final inputs; retained through planner retry."
    },
    {
      "id": "planner",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\plans\\goal_dag.py",
        "check"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "0c8fab28cc889cd91744114ed2c8037df06d283575d293629515306a5b4508f3",
      "result_tail": [
        "  unverified REV-SMRM-P2-NUMERAL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified REV-SMRM-P3-MINE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified REV-SMRM-P4-FUTURE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified WDP-CHS-O03: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified WDP-CHS-O03-CONTROL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "PASS"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "planner-strict",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\plans\\goal_dag.py",
        "check",
        "--strict"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 1,
      "expected_exit_code": 1,
      "output_sha256": "a0d03de7c391408c82c4849f6119ed9c71d44c84072aa4e31cf0388e4c3277a8",
      "result_tail": [
        "  unverified REV-SMRM-P2-NUMERAL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified REV-SMRM-P3-MINE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified REV-SMRM-P4-FUTURE: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified WDP-CHS-O03: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "  unverified WDP-CHS-O03-CONTROL: external:wdp-product-notes@2026-10-07:wdp/product_notes/self_maintaining_reasoning_machine.md",
        "FAIL"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "lean-version",
      "command": [
        "C:/Users/a343o/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean.exe",
        "--version"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "caa538834571fbbf53913bbde24b9fd3d9deac746137443a1c712d820e6a5b38",
      "result_tail": [
        "Lean (version 4.34.1, x86_64-w64-windows-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "lean-build",
      "command": [
        "C:/Users/a343o/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lake.exe",
        "build",
        "WdpReasoning"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "91bf5d4fceff2d1df69e28180d121f4087edeee0171a99c287bf1ce3926e5675",
      "result_tail": [
        "info: research_programs/wdp_reasoning/ReasoningAxioms.lean:13:0: 'WitnessedReasoning.theory_weakening' does not depend on any axioms",
        "info: research_programs/wdp_reasoning/ReasoningAxioms.lean:14:0: 'WitnessedReasoning.report_collision' does not depend on any axioms",
        "info: research_programs/wdp_reasoning/ReasoningAxioms.lean:15:0: 'WitnessedReasoning.processing_preserves_collision' does not depend on any axioms",
        "info: research_programs/wdp_reasoning/ReasoningAxioms.lean:16:0: 'WitnessedReasoning.history_collision' depends on axioms: [Quot.sound]",
        "info: research_programs/wdp_reasoning/ReasoningAxioms.lean:17:0: 'WitnessedReasoning.constant_question_needs_no_injective_report' does not depend on any axioms",
        "Build completed successfully (4 jobs)."
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "lean-axioms",
      "command": [
        "C:/Users/a343o/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lake.exe",
        "env",
        "lean",
        "research_programs/wdp_reasoning/ReasoningAxioms.lean"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\lean4",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "533cd1dc341f28fce5fad884ab6d9f036ce3cfe7ae3644c2d547b3ee7e6b0590",
      "result_tail": [
        "'WitnessedReasoning.derivation_substitution' does not depend on any axioms",
        "'WitnessedReasoning.theory_weakening' does not depend on any axioms",
        "'WitnessedReasoning.report_collision' does not depend on any axioms",
        "'WitnessedReasoning.processing_preserves_collision' does not depend on any axioms",
        "'WitnessedReasoning.history_collision' depends on axioms: [Quot.sound]",
        "'WitnessedReasoning.constant_question_needs_no_injective_report' does not depend on any axioms"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "rust-version",
      "command": [
        "C:/Users/a343o/source/repos/.rustup/toolchains/stable-x86_64-pc-windows-msvc/bin/rustc.exe",
        "--version"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "8dc912acd5bfeafc70b01b1d2a2afb0844afa02f5dba2f1ae8d5c212d005afb6",
      "result_tail": [
        "rustc 1.99.0 (b940084d7 2026-09-28)"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "rust-module",
      "command": [
        "C:/Users/a343o/source/repos/.rustup/toolchains/stable-x86_64-pc-windows-msvc/bin/rustc.exe",
        "--edition=2021",
        "--crate-type=lib",
        "--crate-name=omega_wdp",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\selected_module.rs",
        "--out-dir",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
      "result_tail": [],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "rust-test-build",
      "command": [
        "C:/Users/a343o/source/repos/.rustup/toolchains/stable-x86_64-pc-windows-msvc/bin/rustc.exe",
        "--edition=2021",
        "--test",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine\\crates_rs\\tests\\omega_wdp\\witnessed_reasoning.rs",
        "--extern",
        "omega_wdp=C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\libomega_wdp.rlib",
        "-o",
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\witnessed_reasoning_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
      "result_tail": [],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "rust-tests",
      "command": [
        "C:\\Users\\a343o\\.codex\\visualizations\\2026\\10\\16\\01a145cd-4246-7653-965f-396e1a731f67\\wdp-reasoning-verification\\witnessed_reasoning_tests.exe"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "2e6c3c741afe3566dd7684c8bb62f5f41b56185ea91a418f682fbdada285aa69",
      "result_tail": [
        "running 2 tests",
        "test stale_cyclic_forged_and_ill_typed_certificates_refuse ... ok",
        "test all_two_atom_theories_match_valuations ... ok",
        "",
        "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.07s",
        ""
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "ruff",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "-m",
        "ruff",
        "check",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\finite_obstruction_calculus\\witnessed_difference_programme\\code\\witnessed_difference\\reasoning.py",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\finite_obstruction_calculus\\witnessed_difference_programme\\code\\unit_tests\\test_reasoning.py"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "82b3e6a6c090a57601d22943bd23fca9218d1031dbe5a7b754092f9a156b4f18",
      "result_tail": [
        "All checks passed!"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "contract-inspect",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\finite_obstruction_calculus\\witnessed_difference_programme\\scripts\\check_paper_contract.py",
        "inspect"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "1dce3c55ed9e38ed6b0748161960b9cb5e6cbd12821fa91469f21b3c6e23e629",
      "result_tail": [
        "  \"sections\": 439,",
        "  \"equations\": 5412,",
        "  \"canonical_claims\": 154,",
        "  \"supplement_claims\": 9,",
        "  \"issues\": []",
        "}"
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    },
    {
      "id": "republication-checklist",
      "command": [
        "C:/Users/a343o/source/repos/the_symbol_game/.venv/Scripts/python.exe",
        "-m",
        "omega_engine_operations.use_cases.cicd.republication_checklist_gate"
      ],
      "cwd": "C:\\Users\\a343o\\.codex\\worktrees\\222a\\the_symbol_game",
      "exit_code": 0,
      "expected_exit_code": 0,
      "output_sha256": "29f77566e93d881fa87f63bb4120f5f3671a2aafc3480f55aca099502426fedd",
      "result_tail": [
        "Checks Verified    : 52 / 52",
        "Dual-Home Parity   : PASS",
        "Runtime Bindings   : PASS",
        "AuthorityEffect    : None",
        "======================================================================",
        ""
      ],
      "note": "Assembled from the completed invocation after receipt-directory absence prevented its final write; no check rerun is claimed."
    }
  ]
}

```

## `atlas/archive/070_witnessed_difference_programme/scripts/obstruction-preamble.tex`

- original: `atlas/archive/070_witnessed_difference_programme/scripts/obstruction-preamble.tex`
- sha256: `135554cc4085ccf396a21c0e0d281d34a87d588b60eb2c80542759b5aa02e024`
- words: 253

```tex
% House preamble for the primitive-axiomatics paper line.
%
%  Typesetting is not evidence for any claim.
%
% Built 2026-09-08.
%
% xelatex, not pdflatex: the manuscript uses unicode characters that pdflatex
% cannot set without per-character declarations.

\PassOptionsToPackage{protrusion=false}{microtype}
\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Latin Modern Roman}
\setmonofont{Latin Modern Mono}[Scale=0.85]
\setmathfont{Latin Modern Math}
\newfontfamily\wdpsymbolfont{Latin Modern Math}

\usepackage{amsmath,amssymb,amsthm}
\usepackage{newunicodechar}
\newcommand{\um}[1]{\ensuremath{#1}}
\newunicodechar{ℝ}{\um{\mathbb{R}}}
\newunicodechar{⁰}{\um{^0}}
\newunicodechar{₀}{\um{_0}}
\newunicodechar{₁}{\um{_1}}
\newunicodechar{₂}{\um{_2}}
\newunicodechar{¹}{\um{^1}}
\newunicodechar{²}{\um{^2}}
\newunicodechar{∘}{\um{\circ}}
\newunicodechar{δ}{\um{\delta}}
\newunicodechar{⟨}{\um{\langle}}
\newunicodechar{⟩}{\um{\rangle}}
\newunicodechar{φ}{\um{\varphi}}
\newunicodechar{ᵀ}{\um{^\top}}
\newunicodechar{𝛷}{\um{\Phi}}
\newunicodechar{Φ}{\um{\Phi}}
\newunicodechar{Γ}{\um{\Gamma}}
\newunicodechar{α}{\um{\alpha}}
\newunicodechar{β}{\um{\beta}}
\newunicodechar{κ}{\um{\kappa}}
\newunicodechar{∂}{\um{\partial}}
\newunicodechar{∈}{\um{\in}}
\newunicodechar{−}{\um{-}}
\newunicodechar{∞}{\um{\infty}}
\newunicodechar{≠}{\um{\neq}}
\newunicodechar{≤}{\um{\le}}
\newunicodechar{≥}{\um{\ge}}
\newunicodechar{⟺}{\um{\iff}}
\newunicodechar{→}{\um{\to}}
\newunicodechar{─}{-}
\newunicodechar{│}{|}
\newunicodechar{┌}{+}
\newunicodechar{┐}{+}
\newunicodechar{└}{+}
\newunicodechar{┘}{+}
\newunicodechar{┬}{+}
\newunicodechar{┴}{+}
\newunicodechar{▼}{v}
\newunicodechar{ℓ}{\um{\ell}}
\newunicodechar{Ω}{\um{\Omega}}
\newunicodechar{Σ}{\um{\Sigma}}
\newunicodechar{·}{\um{\cdot}}
\newunicodechar{×}{\um{\times}}
\newunicodechar{⊂}{\um{\subset}}
\newunicodechar{ₙ}{\um{_n}}
\newunicodechar{∎}{\um{\blacksquare}}
\newunicodechar{∼}{\um{\sim}}
\newunicodechar{∖}{\um{\setminus}}
\newunicodechar{∩}{\um{\cap}}
\newunicodechar{ε}{\um{\varepsilon}}
\newunicodechar{⁻}{\um{^-}}
\newunicodechar{↦}{\um{\mapsto}}
\newunicodechar{∅}{\um{\emptyset}}
\newunicodechar{⋯}{\um{\cdots}}
\newunicodechar{⊆}{\um{\subseteq}}
\newunicodechar{₅}{\um{_5}}
% Draw the remaining mathematical characters from Latin Modern Math.
% Slot numbers avoid recursion through unicode-math's active characters.
% Modifier letters and the two primes use ordinary super/subscripts because
% Latin Modern Math has no glyph for those code points. Primes are declared
% at begin-document because unicode-math reclaims them.
\newunicodechar{∥}{\ensuremath{\text{\wdpsymbolfont\char"2225}}}
\newunicodechar{σ}{\ensuremath{\text{\wdpsymbolfont\char"03C3}}}
\newunicodechar{ρ}{\ensuremath{\text{\wdpsymbolfont\char"03C1}}}
\newunicodechar{θ}{\ensuremath{\text{\wdpsymbolfont\char"03B8}}}
\newunicodechar{⊗}{\ensuremath{\text{\wdpsymbolfont\char"2297}}}
\newunicodechar{⪰}{\ensuremath{\text{\wdpsymbolfont\char"2AB0}}}
\newunicodechar{ψ}{\ensuremath{\text{\wdpsymbolfont\char"03C8}}}
\newunicodechar{ν}{\ensuremath{\text{\wdpsymbolfont\char"03BD}}}
\newunicodechar{⋃}{\ensuremath{\text{\wdpsymbolfont\char"22C3}}}
\newunicodechar{τ}{\ensuremath{\text{\wdpsymbolfont\char"03C4}}}
\newunicodechar{⇒}{\ensuremath{\text{\wdpsymbolfont\char"21D2}}}
\newunicodechar{η}{\ensuremath{\text{\wdpsymbolfont\char"03B7}}}
\newunicodechar{⪯}{\ensuremath{\text{\wdpsymbolfont\char"2AAF}}}
\newunicodechar{⇐}{\ensuremath{\text{\wdpsymbolfont\char"21D0}}}
\newunicodechar{⊕}{\ensuremath{\text{\wdpsymbolfont\char"2295}}}
\newunicodechar{⇔}{\ensuremath{\text{\wdpsymbolfont\char"21D4}}}
\newunicodechar{∣}{\ensuremath{\text{\wdpsymbolfont\char"2223}}}
\newunicodechar{λ}{\ensuremath{\text{\wdpsymbolfont\char"03BB}}}
\newunicodechar{∪}{\ensuremath{\text{\wdpsymbolfont\char"222A}}}
\newunicodechar{≡}{\ensuremath{\text{\wdpsymbolfont\char"2261}}}
\newunicodechar{π}{\ensuremath{\text{\wdpsymbolfont\char"03C0}}}
\newunicodechar{∫}{\ensuremath{\text{\wdpsymbolfont\char"222B}}}
\newunicodechar{∉}{\ensuremath{\text{\wdpsymbolfont\char"2209}}}
\newunicodechar{ω}{\ensuremath{\text{\wdpsymbolfont\char"03C9}}}
\newunicodechar{⊇}{\ensuremath{\text{\wdpsymbolfont\char"2287}}}
\newunicodechar{∏}{\ensuremath{\text{\wdpsymbolfont\char"220F}}}
\newunicodechar{⌊}{\ensuremath{\text{\wdpsymbolfont\char"230A}}}
\newunicodechar{⌋}{\ensuremath{\text{\wdpsymbolfont\char"230B}}}
\newunicodechar{μ}{\ensuremath{\text{\wdpsymbolfont\char"03BC}}}
\newunicodechar{⁺}{\textsuperscript{+}}
\newunicodechar{ⁿ}{\textsuperscript{n}}
\newunicodechar{ᵖ}{\textsuperscript{p}}
\newunicodechar{ᵐ}{\textsuperscript{m}}
\newunicodechar{ᵉ}{\textsuperscript{e}}
\newunicodechar{ʳ}{\textsuperscript{r}}
\newunicodechar{⁴}{\textsuperscript{4}}
\newunicodechar{⁵}{\textsuperscript{5}}
\newunicodechar{⁶}{\textsuperscript{6}}
\newunicodechar{⁷}{\textsuperscript{7}}
\newunicodechar{₃}{\textsubscript{3}}
\newunicodechar{₄}{\textsubscript{4}}
\newunicodechar{↝}{\ensuremath{\rightsquigarrow}}
\AtBeginDocument{%
  \newunicodechar{′}{\textsuperscript{\ensuremath{\prime}}}%
  \newunicodechar{″}{\textsuperscript{\ensuremath{\prime\prime}}}%
}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{pdflscape}
\usepackage[protrusion=false]{microtype}
\microtypesetup{protrusion=false}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
% Reserve enough TOC space for this monograph's three-digit page numbers.
\makeatletter
\renewcommand{\@pnumwidth}{2.5em}
\renewcommand{\@tocrmarg}{3.5em}
\makeatother
\emergencystretch=3em
\sloppy

\newenvironment{nonclaim}{\begin{quote}\textbf{Non-claim:\ }}{\end{quote}}
\newenvironment{claimblock}{\begin{quote}}{\end{quote}}

```
