---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: seed_03_openai_gpt62_sol
record_kind: symbol_game_run
prompt_id: SEED_03_OPERAD_ALL_SEVEN_SECTORS
generation_id: 2
family_name: triangle_copy_family
parents:
- SEED_01_LOCAL_N2_MARGINALS
- SEED_02_OPERAD_N2_THREE_SECTOR_PINCH
provider: openai
model: gpt-6.2-sol
status: completed
---

# seed_03_openai_gpt62_sol

| Field | Value |
|---|---|
| `generation_id` | `2` |
| `prompt_id` | `SEED_03_OPERAD_ALL_SEVEN_SECTORS` |
| `family_name` | `triangle_copy_family` |
| `parents` | `['SEED_01_LOCAL_N2_MARGINALS', 'SEED_02_OPERAD_N2_THREE_SECTOR_PINCH']` |
| `record_kind` | `symbol_game_run` |
| `provider` | `openai` |
| `model` | `gpt-6.2-sol` |
| `status` | `completed` |
| `source_files` | `fugu/runs/seed_03_openai_gpt62_sol/host_exact_qsqrt2i_receipt.json, fugu/runs/seed_03_openai_gpt62_sol/raw_output.txt, fugu/runs/seed_03_openai_gpt62_sol/receipt.json, fugu/runs/seed_03_openai_gpt62_sol/rendered_prompt.json, fugu/runs/seed_03_openai_gpt62_sol/response.json` |

## Operads

- **Mode:** `operad_packet`
- **Source Packet:** `fugu/packets/seed_03_operad_all_seven_sectors.yaml`
- **Template:** `templates/operad_family.yaml`

### Licensed Operators

- Op_edge_bell_lift: on each oriented edge e=(i->j), |0>_e=|00>_i|11>_j, |1>_e=(|10>_i|01>_j+|01>_i|10>_j)/sqrt(2), |2>_e=|11>_i|00>_j
- Op_helstrom_eigenspace_orthogonality: for any global sector s with Helstrom eigenvectors |H_{s,+}> and |H_{s,-}>, attaining the sector Helstrom bound requires every nonzero product outcome F = f^{(A)} ⊗ f^{(B)} ⊗ f^{(C)} to satisfy <H_{s,+}|F><H_{s,-}|F> = 0 (equivalently <U_s|F> = ±<V_s|F> up to the fixed global phase convention)
- Op_partial_trace_cross_annihilator: summing over two labs forces Tr(E^{(v,n)}_x Tr_{-v}(|H_{s,-}><H_{s,+}|)) = 0 on every single-lab effect
- Op_completeness_sum: ∑_x |f^{(v,1)}_x><f^{(v,1)}_x| = I_4, ∑_x |f^{(v,2)}_x><f^{(v,2)}_x| = I_6, ∑_x |f^{(v,3)}_x><f^{(v,3)}_x| = I_4 for each v in {A,B,C}
- Op_operator_commutator_or_holonomy_invariant: ansatz-free trace/rank/unitary/nullspace identities across all 7 sectors

### Operad Wireframe Layers

```yaml
layer_0_environment:
  graph: Oriented triangle (AB, BC, CA) with 2 labeled copies per edge; phase triples
    H_0=(0,0,0) vs H_pi=(0,0,pi), equal prior 1/2
  joint_sector_benchmark: (9 + 3*sqrt(2))/16 (9/10 on (2,2,2) of weight 10/64; 1/2
    + sqrt(2)/3 on each of the 6 Perm(1,2,3) sectors of weight 6/64; 1/2 on the remaining
    12/64 + 6/64 weight)
  known_single_protocol_lower_bound: (16 + 7*sqrt(2))/32 across all sectors
  verified_gen1_lemma: Every local N_v=2 effect f=(ℓ, M, r) in 1 ⊕ 4 ⊕ 1 optimal in
    both peripheral sectors with N_v=2 satisfies |ℓ|^2 = |r|^2 = ||M||_F^2 / 4.
layer_1_tree_skeleton:
  operators:
  - g1 := State explicit copy-label basis for N_v=1 (2 ⊕ 2), N_v=2 (1 ⊕ 4 ⊕ 1), and
    N_v=3 (2 ⊕ 2) at each lab v in {A, B, C}
  - 'g2 := Write the exact outcome-wise Helstrom attainment equations <H_{s,+}|F><H_{s,-}|F>
    = 0 for all 7 informative sectors: (2,2,2) and all 6 sectors of Perm(1,2,3)'
  - g3 := Determine what operator/isometry structure the 6 Perm(1,2,3) equations +
    completeness force on the local N=1, N=2, N=3 effects at A, B, C
  - g4 := Combine g3 with the (2,2,2) equation (or across all 6 Perm(1,2,3) sectors)
    to either construct an explicit 7-sector-optimal local POVM family or prove an
    exact ansatz-free algebraic contradiction
layer_2_congruence_ideals:
- 'IDEAL_COMPLETENESS_ALL_LABS: ∑_x E^{(v,1)}_x = I_4, ∑_x E^{(v,2)}_x = I_6, ∑_x
  E^{(v,3)}_x = I_4 for v=A,B,C'
- 'IDEAL_ALL_SEVEN_SECTORS_EXACT: Either verify <H_{s,+}|F><H_{s,-}|F> = 0 for all
  product outcomes in all 7 sectors, OR exhibit an exact algebraic identity derived
  from completeness + a subset of sector equations that contradicts another sector
  equation for EVERY possible POVM.'
```

### Antibody Injections

- `[AB_MINED_01_NO_1_1_1_ANALOGY]` Keep the 4-dimensional split-edge copy-label Bell multiplicity (1 ⊕ 4 ⊕ 1 on N=2, and 2 ⊕ 2 on N=1 and N=3). Never collapse the two labeled copies into a single qutrit mode.

- `[AB_MINED_02_SUBNORMALIZED_EFFECTS]` Rank-one POVM effects |f><f| are generally subnormalized (with arbitrary outcome count), constrained only by positivity and summing to the identity on each local number sector.

- `[AB_MINED_03_ALGEBRAIC_WITNESS_ONLY]` A numerical gap or SDP value alone earns NO verdict. Either give explicit copy-labeled effects attaining (9+3*sqrt(2))/16 across all sectors at once, or derive an exact, ansatz-free algebraic incompatibility.

- `[AB_MINED_04_NO_ANSATZ_ONLY_IMPOSSIBILITY]` Host residual warning: showing that one particular parameterized ansatz (such as Pauli/D(theta) matrices or projective 4-outcome bases) fails across both cyclic orientations does NOT establish general impossibility! An OBSTRUCTED verdict must hold for ALL rank-one refinements of arbitrary local number-conserving POVMs (allowing different POVMs at A, B, C and different POVMs on N=1, N=2, N=3).

- `[AB_MINED_05_THREE_SECTOR_SUBSET_IS_COMPATIBLE]` Host-verified fact from Generation 1: the 3-sector subset {(2,2,2), (2,1,3), (2,3,1)} IS simultaneously attainable when B and C are not also required to be optimal in {(1,2,3), (3,2,1), (1,3,2), (3,1,2)}. Therefore any genuine incompatibility MUST use sectors where at least two different labs occupy N=2 (or couple all 6 permutations of (1,2,3) with (2,2,2)).

- `[AB_MINED_06_MATCHED_VS_OCCUPIED_COPY_LABELS]` Track copy-label contraction carefully on |1>_e = (|10>_i|01>_j + |01>_i|10>_j)/sqrt(2): if basis states at i and j are indexed by which copy (1 or 2) is occupied locally, the Bell contraction between i_out and j_in includes the swap X = [[0,1],[1,0]] (or identity if tail uses unoccupied-copy index). State your basis convention explicitly.


### Operators Used

- `Op_edge_bell_lift`
- `Op_helstrom_eigenspace_orthogonality`
- `Op_completeness_sum`
- `Op_operator_commutator_or_holonomy_invariant`

### Intermediate Bindings

- **`g1` (Copy-labeled local number bases):** Use incoming modes before outgoing modes at every lab. On a split incoming edge, e_j (j=0,1) labels unoccupied copy j+1; on a split outgoing edge, e_j labels occupied copy j+1. Thus a split edge contracts matching indices with coefficient 1/√2. Write local occupation pairs as (incoming,outgoing). The N=1 effect vector (a,b) has a on (1,0) and b on (0,1). The N=2 vector (ℓ,M,r) has ℓ on (2,0), M on (1,1) with incoming row and outgoing column, and r on (0,2). The N=3 vector (c,d) has c on (2,1) and d on (1,2). Each (1,1) block retains all four copy-labeled entries. The effect for a vector f is |f⟩⟨f|.
- **`g2` (Seven exact outcome equations):** For each cyclic (v,w,z)=(A,B,C),(B,C,A),(C,A,B), the edge occupations on v→w,w→z,z→v are (k,k+1,k) in local sector (N_v,N_w,N_z)=(2,3,1), and (k,k−1,k) in sector (2,1,3). The two allowed shifts in each sector have opposite phase parity. Their normalized contractions give, respectively, (b_z^T M_v d_w)^2=2(ℓ_v c_w^T a_z)^2 and (c_z^T M_v a_w)^2=2(r_v b_w^T d_z)^2. These are six equations, one per sector, required for every product outcome. In (2,2,2), the even branch is the normalized sum of the all-0 and all-2 edge terms, and the odd branch is the all-split term. Their contractions are (ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)/√2 and tr(M_A M_B M_C)/√8, giving tr(M_A M_B M_C)^2=4(ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)^2, where the left side means the square of the trace. All seven equalities use complex squares, not absolute squares: the two branch contractions must agree up to a sign.
- **`g3` (Forced norm, frame, and isometry identities):** Taking absolute squares in the sign equations and summing over both peripheral labs with completeness gives ||M||_F²=4|ℓ|²=4|r|². Summing instead over the N=2 lab and one peripheral lab gives ||a||=||b|| and ||c||=||d|| for every local outcome. For nonzero N=2 effects put T=M/(√2ℓ), ρ=r/ℓ, and μ=|ℓ|². Then |ρ|=1, ||T||_F²=2, and at each lab Σμ=1, Σμρ=0, Σμ vec(T)=Σμ conj(ρ) vec(T)=0, and Σμ vec(T)vec(T)†=I_4/2. The six equations become b_z^T T_v d_w=±c_w^T a_z and c_z^T T_v a_w=±ρ_v b_w^T d_z. Summing over one peripheral lab gives ||T_v d_w||=||d_w||, ||T_v a_w||=||a_w||, ||T_v^T b_z||=||b_z||, and ||T_v^T c_z||=||c_z|| on the corresponding outcome vectors. Averaging the squared magnitudes over the N=2 lab gives |c_w^T a_z|²=||c_w||²||a_z||²/2 and |b_w^T d_z|²=||b_w||²||d_z||²/2. In particular, two independent b_z vectors and two independent d_w vectors give four complex-linear coordinates for T_v: divide each contraction b_z^T T_v d_w by its nonzero c_w^T a_z. In these coordinates all outcomes are real signs. Using c_z and a_w in the other orientation gives the corresponding real-coordinate restriction on T_v/ρ_v. No assumption that an arbitrary T_v is unitary is needed.
- **`g4` (Explicit fixed POVMs):** Set W=[[1,1],[1,−1]]/√2, h_j=W e_j, Z=diag(1,−1), D_A=diag(1,i), and D_B=D_C=I_2. Write u_{v,j}=(D_v)_{jj}. Set λ_A=(1+i)/√2 and λ_B=λ_C=1. At each v the four N=1 outcomes are (a,b)=(u_{v,j} e_j, σ h_j)/√2, and the four N=3 outcomes are (c,d)=(σ h_j, λ_v u_{v,j} e_j)/√2, with j=0,1 and σ=±1 chosen independently on each sector. At each v, with successor w and predecessor z, take eight N=2 outcomes indexed by p,q∈{0,1}, ε∈{−1,+1}. Define Q_v=W D_z Z^p W Z^q D_w†, T_v=ε conj(λ_w) Q_v, and ρ_v=conj(λ_z λ_w)(−1)^(p+q). The effect vector is (ℓ_v,M_v,r_v)=(1/√8,T_v/2,ρ_v/√8). Use the identity effect on each one-dimensional N=0 and N=4 space. All choices are fixed by the lab and its own number sector.

### Congruence / Invariant Checks

- **`IDEAL_COMPLETENESS_ALL_LABS`** [`PASS`]: `At N=1 and N=3, summing over σ cancels the mixed blocks; summing over j gives the identity on each two-dimensional block. At N=2, the ℓ and r sums each equal 8/8=1. The ℓ–r mixed sum vanishes by parity of p+q, and both mixed sums involving M vanish by the paired ε signs. Put X=WZW. For each lab Q_v=(W D_z W)X^p Z^q D_w†; the four X^p Z^q have squared Frobenius norm 2 and are pairwise trace-orthogonal. The fixed unitary factors preserve these pairings, so Σ_{p,q} vec(Q_v)vec(Q_v)†=2I_4. The M block sum is (2/4) times that sum, hence I_4.` == `At each of A, B, and C, the effect sums are I_4 on N=1, I_6 on N=2, and I_4 on N=3.`
- **`IDEAL_ALL_SEVEN_SECTORS_EXACT`** [`PASS`]: `Peripheral check: for indices j at z and k at w, h_j^T Q_v e_k=u_{z,j} conj(u_{w,k})(−1)^(pj+qk) W_{jk}. In b_z^T T_v d_w, the factor λ_w cancels conj(λ_w); the remaining complex factor is u_{z,j} W_{jk}/2, up to a real sign. The same factor occurs in c_w^T a_z because W_{kj}=W_{jk}. In c_z^T T_v a_w, the factor is conj(λ_w)u_{z,j} W_{jk}/2, up to sign. In ρ_v b_w^T d_z the factor ρ_v λ_z equals conj(λ_w) up to sign, giving the same contraction up to sign. This checks both orientations at each of A, B, and C. Central check: put P=D_A, R=W P W, and L_v=X^{p_v} Z^{q_v}. Then Q_A Q_B Q_C=L_A R L_B L_C P†. Here R=((1+i)I+(1−i)X)/2 and P†=((1−i)I+(1+i)Z)/2. In the four-term expansion of the trace, exactly one term has both total exponents even and contributes trace ±2 times its coefficient; the other three terms are traceless. Each coefficient has magnitude 1/2, so the trace has magnitude 1. The product is unitary with determinant δ=(−1)^(Σ_v(p_v+q_v)). For a 2×2 unitary S, tr(S)=det(S) conj(tr(S)), so tr(Q_A Q_B Q_C)^2=δ. With Λ=λ_Aλ_Bλ_C, it follows that tr(T_A T_B T_C)^2=conj(Λ)^2 δ=ρ_Aρ_Bρ_C. This phase is ±i, so it also equals (1+ρ_Aρ_Bρ_C)^2/2. Substituting M_v=√2ℓ_v T_v gives the central equation in g2.` == `For every product outcome in each of the seven informative sectors, the two normalized branch contractions agree up to sign, so ⟨H_{s,+}|F⟩⟨H_{s,−}|F⟩=0.`

### Candidate Antibodies Mined

- AB_CANDIDATE_07_CENTRAL_TRACE_PHASE: A unit-modulus trace is insufficient. Check its square against the product of the same ρ phases used in the peripheral equations.
- AB_CANDIDATE_08_MIXED_BLOCK_COMPLETENESS: Identity sums on the diagonal blocks are insufficient. In this family ε pairing cancels the M mixed blocks, while p+q parity cancels the ℓ–r block.

## Prompt

### System Prompt

````text
Policy: SPK-001 | AuthorityEffect: None
You are a restrained SymSys operad solver operating under policy SPK-001. Treat the task strictly through its declared Layer 0 carriers, Layer 1 operator signatures and grafting tree, and Layer 2 congruence ideals and annihilators.

Core Rules:
1. AuthorityEffect is None: candidate derivations mint no authority; host replay certifies.
2. Do not import unlicensed jargon or structures outside Layer 0 and Licensed Operators.
3. Evaluate every graft in Layer 1 in planar slot order and record each intermediate binding.
4. Verify every congruence ideal in Layer 2 before emitting terminal_witness; if an ideal fails, set status to OBSTRUCTED and name the failing ideal and witness.
5. Treat every entry in antibody_injections as an active annihilator (NullTree on match).
6. Claim discipline: avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).
7. Return ONLY a single JSON object matching the attached JSON schema.

Licensed Operators:
- Op_edge_bell_lift: on each oriented edge e=(i->j), |0>_e=|00>_i|11>_j, |1>_e=(|10>_i|01>_j+|01>_i|10>_j)/sqrt(2), |2>_e=|11>_i|00>_j
- Op_helstrom_eigenspace_orthogonality: for any global sector s with Helstrom eigenvectors |H_{s,+}> and |H_{s,-}>, attaining the sector Helstrom bound requires every nonzero product outcome F = f^{(A)} ⊗ f^{(B)} ⊗ f^{(C)} to satisfy <H_{s,+}|F><H_{s,-}|F> = 0 (equivalently <U_s|F> = ±<V_s|F> up to the fixed global phase convention)
- Op_partial_trace_cross_annihilator: summing over two labs forces Tr(E^{(v,n)}_x Tr_{-v}(|H_{s,-}><H_{s,+}|)) = 0 on every single-lab effect
- Op_completeness_sum: ∑_x |f^{(v,1)}_x><f^{(v,1)}_x| = I_4, ∑_x |f^{(v,2)}_x><f^{(v,2)}_x| = I_6, ∑_x |f^{(v,3)}_x><f^{(v,3)}_x| = I_4 for each v in {A,B,C}
- Op_operator_commutator_or_holonomy_invariant: ansatz-free trace/rank/unitary/nullspace identities across all 7 sectors

Antibody Injections (Forbidden Decoys / Failure Modes):
- [AB_MINED_01_NO_1_1_1_ANALOGY] Keep the 4-dimensional split-edge copy-label Bell multiplicity (1 ⊕ 4 ⊕ 1 on N=2, and 2 ⊕ 2 on N=1 and N=3). Never collapse the two labeled copies into a single qutrit mode.

- [AB_MINED_02_SUBNORMALIZED_EFFECTS] Rank-one POVM effects |f><f| are generally subnormalized (with arbitrary outcome count), constrained only by positivity and summing to the identity on each local number sector.

- [AB_MINED_03_ALGEBRAIC_WITNESS_ONLY] A numerical gap or SDP value alone earns NO verdict. Either give explicit copy-labeled effects attaining (9+3*sqrt(2))/16 across all sectors at once, or derive an exact, ansatz-free algebraic incompatibility.

- [AB_MINED_04_NO_ANSATZ_ONLY_IMPOSSIBILITY] Host residual warning: showing that one particular parameterized ansatz (such as Pauli/D(theta) matrices or projective 4-outcome bases) fails across both cyclic orientations does NOT establish general impossibility! An OBSTRUCTED verdict must hold for ALL rank-one refinements of arbitrary local number-conserving POVMs (allowing different POVMs at A, B, C and different POVMs on N=1, N=2, N=3).

- [AB_MINED_05_THREE_SECTOR_SUBSET_IS_COMPATIBLE] Host-verified fact from Generation 1: the 3-sector subset {(2,2,2), (2,1,3), (2,3,1)} IS simultaneously attainable when B and C are not also required to be optimal in {(1,2,3), (3,2,1), (1,3,2), (3,1,2)}. Therefore any genuine incompatibility MUST use sectors where at least two different labs occupy N=2 (or couple all 6 permutations of (1,2,3) with (2,2,2)).

- [AB_MINED_06_MATCHED_VS_OCCUPIED_COPY_LABELS] Track copy-label contraction carefully on |1>_e = (|10>_i|01>_j + |01>_i|10>_j)/sqrt(2): if basis states at i and j are indexed by which copy (1 or 2) is occupied locally, the Bell contraction between i_out and j_in includes the swap X = [[0,1],[1,0]] (or identity if tail uses unoccupied-copy index). State your basis convention explicitly.
````

### User Prompt

````text
Packet ID: SEED_03_OPERAD_ALL_SEVEN_SECTORS

Operad Wireframe Layers:
layer_0_environment:
  graph: Oriented triangle (AB, BC, CA) with 2 labeled copies per edge; phase triples
    H_0=(0,0,0) vs H_pi=(0,0,pi), equal prior 1/2
  joint_sector_benchmark: (9 + 3*sqrt(2))/16 (9/10 on (2,2,2) of weight 10/64; 1/2
    + sqrt(2)/3 on each of the 6 Perm(1,2,3) sectors of weight 6/64; 1/2 on the remaining
    12/64 + 6/64 weight)
  known_single_protocol_lower_bound: (16 + 7*sqrt(2))/32 across all sectors
  verified_gen1_lemma: "Every local N_v=2 effect f=(\u2113, M, r) in 1 \u2295 4 \u2295\
    \ 1 optimal in both peripheral sectors with N_v=2 satisfies |\u2113|^2 = |r|^2\
    \ = ||M||_F^2 / 4."
layer_1_tree_skeleton:
  operators:
  - "g1 := State explicit copy-label basis for N_v=1 (2 \u2295 2), N_v=2 (1 \u2295\
    \ 4 \u2295 1), and N_v=3 (2 \u2295 2) at each lab v in {A, B, C}"
  - 'g2 := Write the exact outcome-wise Helstrom attainment equations <H_{s,+}|F><H_{s,-}|F>
    = 0 for all 7 informative sectors: (2,2,2) and all 6 sectors of Perm(1,2,3)'
  - g3 := Determine what operator/isometry structure the 6 Perm(1,2,3) equations +
    completeness force on the local N=1, N=2, N=3 effects at A, B, C
  - g4 := Combine g3 with the (2,2,2) equation (or across all 6 Perm(1,2,3) sectors)
    to either construct an explicit 7-sector-optimal local POVM family or prove an
    exact ansatz-free algebraic contradiction
layer_2_congruence_ideals:
- "IDEAL_COMPLETENESS_ALL_LABS: \u2211_x E^{(v,1)}_x = I_4, \u2211_x E^{(v,2)}_x =\
  \ I_6, \u2211_x E^{(v,3)}_x = I_4 for v=A,B,C"
- 'IDEAL_ALL_SEVEN_SECTORS_EXACT: Either verify <H_{s,+}|F><H_{s,-}|F> = 0 for all
  product outcomes in all 7 sectors, OR exhibit an exact algebraic identity derived
  from completeness + a subset of sector equations that contradicts another sector
  equation for EVERY possible POVM.'

Seed Task:
Close the full 2-copy triangle shared-measurement problem:
Two labeled copies per edge on oriented cycle (AB, BC, CA), phase triples (0,0,0) vs (0,0,pi) equally likely.
One simultaneous local number-conserving POVM per lab (each lab v in {A,B,C} chooses one fixed POVM on each of its local number sectors N_v in {0,1,2,3,4}), followed by classical pooling of all three labs' outcomes.
Can one family of local effects attain EVERY sector Helstrom optimum at once (achieving the full joint benchmark (9 + 3*sqrt(2))/16)?
- If YES (status = DERIVED): give explicit copy-labeled effects for A, B, C on N=1, N=2, N=3 and verify all 7 informative sectors ((2,2,2) and all 6 permutations of (1,2,3)) plus completeness.
- If NO (status = OBSTRUCTED): derive ansatz-free, incompatible equality conditions forced on the local effects across the global sectors (keeping the split-edge copy-label Bell multiplicity). A numerical gap or restricted-ansatz check earns no verdict.
````

## Response

- **Status:** `completed`

- **Verdict Status:** `DERIVED`
- **Evidence Level:** `F3`
- **Narrowest Defensible Claim:** The explicit four-, eight-, and four-outcome POVMs on local N=1, N=2, and N=3 attain the stated joint benchmark for this oriented two-copy triangle. The construction does not classify all optimal POVMs.

### Terminal Witness

Yes. The fixed copy-labeled POVMs in g4 attain all seven sector Helstrom optima at once. After pooling, assign each informative outcome to the Helstrom eigenvector with nonzero overlap; if both overlaps vanish, the assignment is immaterial. The other sectors contribute their equal-prior success probability 1/2. The total is (10/64)(9/10)+(36/64)(1/2+√2/3)+(18/64)(1/2)=(9+3√2)/16.

## Host Verifications

- `host_exact_qsqrt2i_receipt.json`: `PASS`

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "seed_03_openai_gpt62_sol",
  "record_kind": "symbol_game_run",
  "generation_id": 2,
  "prompt_id": "SEED_03_OPERAD_ALL_SEVEN_SECTORS",
  "lineage": {
    "family_name": "triangle_copy_family",
    "generation_id": 2,
    "parents": [
      "SEED_01_LOCAL_N2_MARGINALS",
      "SEED_02_OPERAD_N2_THREE_SECTOR_PINCH"
    ],
    "mutation_kind": "full_7_sector_closure_with_host_residual"
  },
  "source_files": [
    "fugu/runs/seed_03_openai_gpt62_sol/host_exact_qsqrt2i_receipt.json",
    "fugu/runs/seed_03_openai_gpt62_sol/raw_output.txt",
    "fugu/runs/seed_03_openai_gpt62_sol/receipt.json",
    "fugu/runs/seed_03_openai_gpt62_sol/rendered_prompt.json",
    "fugu/runs/seed_03_openai_gpt62_sol/response.json"
  ],
  "operads": {
    "mode": "operad_packet",
    "source_packet_yaml": "fugu/packets/seed_03_operad_all_seven_sectors.yaml",
    "template": "templates/operad_family.yaml",
    "licensed_operators": [
      "Op_edge_bell_lift: on each oriented edge e=(i->j), |0>_e=|00>_i|11>_j, |1>_e=(|10>_i|01>_j+|01>_i|10>_j)/sqrt(2), |2>_e=|11>_i|00>_j",
      "Op_helstrom_eigenspace_orthogonality: for any global sector s with Helstrom eigenvectors |H_{s,+}> and |H_{s,-}>, attaining the sector Helstrom bound requires every nonzero product outcome F = f^{(A)} ⊗ f^{(B)} ⊗ f^{(C)} to satisfy <H_{s,+}|F><H_{s,-}|F> = 0 (equivalently <U_s|F> = ±<V_s|F> up to the fixed global phase convention)",
      "Op_partial_trace_cross_annihilator: summing over two labs forces Tr(E^{(v,n)}_x Tr_{-v}(|H_{s,-}><H_{s,+}|)) = 0 on every single-lab effect",
      "Op_completeness_sum: ∑_x |f^{(v,1)}_x><f^{(v,1)}_x| = I_4, ∑_x |f^{(v,2)}_x><f^{(v,2)}_x| = I_6, ∑_x |f^{(v,3)}_x><f^{(v,3)}_x| = I_4 for each v in {A,B,C}",
      "Op_operator_commutator_or_holonomy_invariant: ansatz-free trace/rank/unitary/nullspace identities across all 7 sectors"
    ],
    "operad_layers": {
      "layer_0_environment": {
        "graph": "Oriented triangle (AB, BC, CA) with 2 labeled copies per edge; phase triples H_0=(0,0,0) vs H_pi=(0,0,pi), equal prior 1/2",
        "joint_sector_benchmark": "(9 + 3*sqrt(2))/16 (9/10 on (2,2,2) of weight 10/64; 1/2 + sqrt(2)/3 on each of the 6 Perm(1,2,3) sectors of weight 6/64; 1/2 on the remaining 12/64 + 6/64 weight)",
        "known_single_protocol_lower_bound": "(16 + 7*sqrt(2))/32 across all sectors",
        "verified_gen1_lemma": "Every local N_v=2 effect f=(ℓ, M, r) in 1 ⊕ 4 ⊕ 1 optimal in both peripheral sectors with N_v=2 satisfies |ℓ|^2 = |r|^2 = ||M||_F^2 / 4."
      },
      "layer_1_tree_skeleton": {
        "operators": [
          "g1 := State explicit copy-label basis for N_v=1 (2 ⊕ 2), N_v=2 (1 ⊕ 4 ⊕ 1), and N_v=3 (2 ⊕ 2) at each lab v in {A, B, C}",
          "g2 := Write the exact outcome-wise Helstrom attainment equations <H_{s,+}|F><H_{s,-}|F> = 0 for all 7 informative sectors: (2,2,2) and all 6 sectors of Perm(1,2,3)",
          "g3 := Determine what operator/isometry structure the 6 Perm(1,2,3) equations + completeness force on the local N=1, N=2, N=3 effects at A, B, C",
          "g4 := Combine g3 with the (2,2,2) equation (or across all 6 Perm(1,2,3) sectors) to either construct an explicit 7-sector-optimal local POVM family or prove an exact ansatz-free algebraic contradiction"
        ]
      },
      "layer_2_congruence_ideals": [
        "IDEAL_COMPLETENESS_ALL_LABS: ∑_x E^{(v,1)}_x = I_4, ∑_x E^{(v,2)}_x = I_6, ∑_x E^{(v,3)}_x = I_4 for v=A,B,C",
        "IDEAL_ALL_SEVEN_SECTORS_EXACT: Either verify <H_{s,+}|F><H_{s,-}|F> = 0 for all product outcomes in all 7 sectors, OR exhibit an exact algebraic identity derived from completeness + a subset of sector equations that contradicts another sector equation for EVERY possible POVM."
      ]
    },
    "antibody_injections": [
      {
        "id": "AB_MINED_01_NO_1_1_1_ANALOGY",
        "rule": "Keep the 4-dimensional split-edge copy-label Bell multiplicity (1 ⊕ 4 ⊕ 1 on N=2, and 2 ⊕ 2 on N=1 and N=3). Never collapse the two labeled copies into a single qutrit mode.\n"
      },
      {
        "id": "AB_MINED_02_SUBNORMALIZED_EFFECTS",
        "rule": "Rank-one POVM effects |f><f| are generally subnormalized (with arbitrary outcome count), constrained only by positivity and summing to the identity on each local number sector.\n"
      },
      {
        "id": "AB_MINED_03_ALGEBRAIC_WITNESS_ONLY",
        "rule": "A numerical gap or SDP value alone earns NO verdict. Either give explicit copy-labeled effects attaining (9+3*sqrt(2))/16 across all sectors at once, or derive an exact, ansatz-free algebraic incompatibility.\n"
      },
      {
        "id": "AB_MINED_04_NO_ANSATZ_ONLY_IMPOSSIBILITY",
        "rule": "Host residual warning: showing that one particular parameterized ansatz (such as Pauli/D(theta) matrices or projective 4-outcome bases) fails across both cyclic orientations does NOT establish general impossibility! An OBSTRUCTED verdict must hold for ALL rank-one refinements of arbitrary local number-conserving POVMs (allowing different POVMs at A, B, C and different POVMs on N=1, N=2, N=3).\n"
      },
      {
        "id": "AB_MINED_05_THREE_SECTOR_SUBSET_IS_COMPATIBLE",
        "rule": "Host-verified fact from Generation 1: the 3-sector subset {(2,2,2), (2,1,3), (2,3,1)} IS simultaneously attainable when B and C are not also required to be optimal in {(1,2,3), (3,2,1), (1,3,2), (3,1,2)}. Therefore any genuine incompatibility MUST use sectors where at least two different labs occupy N=2 (or couple all 6 permutations of (1,2,3) with (2,2,2)).\n"
      },
      {
        "id": "AB_MINED_06_MATCHED_VS_OCCUPIED_COPY_LABELS",
        "rule": "Track copy-label contraction carefully on |1>_e = (|10>_i|01>_j + |01>_i|10>_j)/sqrt(2): if basis states at i and j are indexed by which copy (1 or 2) is occupied locally, the Bell contraction between i_out and j_in includes the swap X = [[0,1],[1,0]] (or identity if tail uses unoccupied-copy index). State your basis convention explicitly.\n"
      }
    ],
    "operators_used": [
      "Op_edge_bell_lift",
      "Op_helstrom_eigenspace_orthogonality",
      "Op_completeness_sum",
      "Op_operator_commutator_or_holonomy_invariant"
    ],
    "intermediate_bindings": [
      {
        "slot_id": "g1",
        "colour": "Copy-labeled local number bases",
        "expression": "Use incoming modes before outgoing modes at every lab. On a split incoming edge, e_j (j=0,1) labels unoccupied copy j+1; on a split outgoing edge, e_j labels occupied copy j+1. Thus a split edge contracts matching indices with coefficient 1/√2. Write local occupation pairs as (incoming,outgoing). The N=1 effect vector (a,b) has a on (1,0) and b on (0,1). The N=2 vector (ℓ,M,r) has ℓ on (2,0), M on (1,1) with incoming row and outgoing column, and r on (0,2). The N=3 vector (c,d) has c on (2,1) and d on (1,2). Each (1,1) block retains all four copy-labeled entries. The effect for a vector f is |f⟩⟨f|."
      },
      {
        "slot_id": "g2",
        "colour": "Seven exact outcome equations",
        "expression": "For each cyclic (v,w,z)=(A,B,C),(B,C,A),(C,A,B), the edge occupations on v→w,w→z,z→v are (k,k+1,k) in local sector (N_v,N_w,N_z)=(2,3,1), and (k,k−1,k) in sector (2,1,3). The two allowed shifts in each sector have opposite phase parity. Their normalized contractions give, respectively, (b_z^T M_v d_w)^2=2(ℓ_v c_w^T a_z)^2 and (c_z^T M_v a_w)^2=2(r_v b_w^T d_z)^2. These are six equations, one per sector, required for every product outcome. In (2,2,2), the even branch is the normalized sum of the all-0 and all-2 edge terms, and the odd branch is the all-split term. Their contractions are (ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)/√2 and tr(M_A M_B M_C)/√8, giving tr(M_A M_B M_C)^2=4(ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)^2, where the left side means the square of the trace. All seven equalities use complex squares, not absolute squares: the two branch contractions must agree up to a sign."
      },
      {
        "slot_id": "g3",
        "colour": "Forced norm, frame, and isometry identities",
        "expression": "Taking absolute squares in the sign equations and summing over both peripheral labs with completeness gives ||M||_F²=4|ℓ|²=4|r|². Summing instead over the N=2 lab and one peripheral lab gives ||a||=||b|| and ||c||=||d|| for every local outcome. For nonzero N=2 effects put T=M/(√2ℓ), ρ=r/ℓ, and μ=|ℓ|². Then |ρ|=1, ||T||_F²=2, and at each lab Σμ=1, Σμρ=0, Σμ vec(T)=Σμ conj(ρ) vec(T)=0, and Σμ vec(T)vec(T)†=I_4/2. The six equations become b_z^T T_v d_w=±c_w^T a_z and c_z^T T_v a_w=±ρ_v b_w^T d_z. Summing over one peripheral lab gives ||T_v d_w||=||d_w||, ||T_v a_w||=||a_w||, ||T_v^T b_z||=||b_z||, and ||T_v^T c_z||=||c_z|| on the corresponding outcome vectors. Averaging the squared magnitudes over the N=2 lab gives |c_w^T a_z|²=||c_w||²||a_z||²/2 and |b_w^T d_z|²=||b_w||²||d_z||²/2. In particular, two independent b_z vectors and two independent d_w vectors give four complex-linear coordinates for T_v: divide each contraction b_z^T T_v d_w by its nonzero c_w^T a_z. In these coordinates all outcomes are real signs. Using c_z and a_w in the other orientation gives the corresponding real-coordinate restriction on T_v/ρ_v. No assumption that an arbitrary T_v is unitary is needed."
      },
      {
        "slot_id": "g4",
        "colour": "Explicit fixed POVMs",
        "expression": "Set W=[[1,1],[1,−1]]/√2, h_j=W e_j, Z=diag(1,−1), D_A=diag(1,i), and D_B=D_C=I_2. Write u_{v,j}=(D_v)_{jj}. Set λ_A=(1+i)/√2 and λ_B=λ_C=1. At each v the four N=1 outcomes are (a,b)=(u_{v,j} e_j, σ h_j)/√2, and the four N=3 outcomes are (c,d)=(σ h_j, λ_v u_{v,j} e_j)/√2, with j=0,1 and σ=±1 chosen independently on each sector. At each v, with successor w and predecessor z, take eight N=2 outcomes indexed by p,q∈{0,1}, ε∈{−1,+1}. Define Q_v=W D_z Z^p W Z^q D_w†, T_v=ε conj(λ_w) Q_v, and ρ_v=conj(λ_z λ_w)(−1)^(p+q). The effect vector is (ℓ_v,M_v,r_v)=(1/√8,T_v/2,ρ_v/√8). Use the identity effect on each one-dimensional N=0 and N=4 space. All choices are fixed by the lab and its own number sector."
      }
    ],
    "congruence_checks": [
      {
        "ideal_id": "IDEAL_COMPLETENESS_ALL_LABS",
        "lhs": "At N=1 and N=3, summing over σ cancels the mixed blocks; summing over j gives the identity on each two-dimensional block. At N=2, the ℓ and r sums each equal 8/8=1. The ℓ–r mixed sum vanishes by parity of p+q, and both mixed sums involving M vanish by the paired ε signs. Put X=WZW. For each lab Q_v=(W D_z W)X^p Z^q D_w†; the four X^p Z^q have squared Frobenius norm 2 and are pairwise trace-orthogonal. The fixed unitary factors preserve these pairings, so Σ_{p,q} vec(Q_v)vec(Q_v)†=2I_4. The M block sum is (2/4) times that sum, hence I_4.",
        "rhs": "At each of A, B, and C, the effect sums are I_4 on N=1, I_6 on N=2, and I_4 on N=3.",
        "verdict": "PASS"
      },
      {
        "ideal_id": "IDEAL_ALL_SEVEN_SECTORS_EXACT",
        "lhs": "Peripheral check: for indices j at z and k at w, h_j^T Q_v e_k=u_{z,j} conj(u_{w,k})(−1)^(pj+qk) W_{jk}. In b_z^T T_v d_w, the factor λ_w cancels conj(λ_w); the remaining complex factor is u_{z,j} W_{jk}/2, up to a real sign. The same factor occurs in c_w^T a_z because W_{kj}=W_{jk}. In c_z^T T_v a_w, the factor is conj(λ_w)u_{z,j} W_{jk}/2, up to sign. In ρ_v b_w^T d_z the factor ρ_v λ_z equals conj(λ_w) up to sign, giving the same contraction up to sign. This checks both orientations at each of A, B, and C. Central check: put P=D_A, R=W P W, and L_v=X^{p_v} Z^{q_v}. Then Q_A Q_B Q_C=L_A R L_B L_C P†. Here R=((1+i)I+(1−i)X)/2 and P†=((1−i)I+(1+i)Z)/2. In the four-term expansion of the trace, exactly one term has both total exponents even and contributes trace ±2 times its coefficient; the other three terms are traceless. Each coefficient has magnitude 1/2, so the trace has magnitude 1. The product is unitary with determinant δ=(−1)^(Σ_v(p_v+q_v)). For a 2×2 unitary S, tr(S)=det(S) conj(tr(S)), so tr(Q_A Q_B Q_C)^2=δ. With Λ=λ_Aλ_Bλ_C, it follows that tr(T_A T_B T_C)^2=conj(Λ)^2 δ=ρ_Aρ_Bρ_C. This phase is ±i, so it also equals (1+ρ_Aρ_Bρ_C)^2/2. Substituting M_v=√2ℓ_v T_v gives the central equation in g2.",
        "rhs": "For every product outcome in each of the seven informative sectors, the two normalized branch contractions agree up to sign, so ⟨H_{s,+}|F⟩⟨H_{s,−}|F⟩=0.",
        "verdict": "PASS"
      }
    ],
    "invariant_witnesses": [],
    "candidate_antibodies_mined": [
      "AB_CANDIDATE_07_CENTRAL_TRACE_PHASE: A unit-modulus trace is insufficient. Check its square against the product of the same ρ phases used in the peripheral equations.",
      "AB_CANDIDATE_08_MIXED_BLOCK_COMPLETENESS: Identity sums on the diagonal blocks are insufficient. In this family ε pairing cancels the M mixed blocks, while p+q parity cancels the ℓ–r block."
    ]
  },
  "prompt": {
    "packet_id": "SEED_03_OPERAD_ALL_SEVEN_SECTORS",
    "system_prompt": "Policy: SPK-001 | AuthorityEffect: None\nYou are a restrained SymSys operad solver operating under policy SPK-001. Treat the task strictly through its declared Layer 0 carriers, Layer 1 operator signatures and grafting tree, and Layer 2 congruence ideals and annihilators.\n\nCore Rules:\n1. AuthorityEffect is None: candidate derivations mint no authority; host replay certifies.\n2. Do not import unlicensed jargon or structures outside Layer 0 and Licensed Operators.\n3. Evaluate every graft in Layer 1 in planar slot order and record each intermediate binding.\n4. Verify every congruence ideal in Layer 2 before emitting terminal_witness; if an ideal fails, set status to OBSTRUCTED and name the failing ideal and witness.\n5. Treat every entry in antibody_injections as an active annihilator (NullTree on match).\n6. Claim discipline: avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).\n7. Return ONLY a single JSON object matching the attached JSON schema.\n\nLicensed Operators:\n- Op_edge_bell_lift: on each oriented edge e=(i->j), |0>_e=|00>_i|11>_j, |1>_e=(|10>_i|01>_j+|01>_i|10>_j)/sqrt(2), |2>_e=|11>_i|00>_j\n- Op_helstrom_eigenspace_orthogonality: for any global sector s with Helstrom eigenvectors |H_{s,+}> and |H_{s,-}>, attaining the sector Helstrom bound requires every nonzero product outcome F = f^{(A)} ⊗ f^{(B)} ⊗ f^{(C)} to satisfy <H_{s,+}|F><H_{s,-}|F> = 0 (equivalently <U_s|F> = ±<V_s|F> up to the fixed global phase convention)\n- Op_partial_trace_cross_annihilator: summing over two labs forces Tr(E^{(v,n)}_x Tr_{-v}(|H_{s,-}><H_{s,+}|)) = 0 on every single-lab effect\n- Op_completeness_sum: ∑_x |f^{(v,1)}_x><f^{(v,1)}_x| = I_4, ∑_x |f^{(v,2)}_x><f^{(v,2)}_x| = I_6, ∑_x |f^{(v,3)}_x><f^{(v,3)}_x| = I_4 for each v in {A,B,C}\n- Op_operator_commutator_or_holonomy_invariant: ansatz-free trace/rank/unitary/nullspace identities across all 7 sectors\n\nAntibody Injections (Forbidden Decoys / Failure Modes):\n- [AB_MINED_01_NO_1_1_1_ANALOGY] Keep the 4-dimensional split-edge copy-label Bell multiplicity (1 ⊕ 4 ⊕ 1 on N=2, and 2 ⊕ 2 on N=1 and N=3). Never collapse the two labeled copies into a single qutrit mode.\n\n- [AB_MINED_02_SUBNORMALIZED_EFFECTS] Rank-one POVM effects |f><f| are generally subnormalized (with arbitrary outcome count), constrained only by positivity and summing to the identity on each local number sector.\n\n- [AB_MINED_03_ALGEBRAIC_WITNESS_ONLY] A numerical gap or SDP value alone earns NO verdict. Either give explicit copy-labeled effects attaining (9+3*sqrt(2))/16 across all sectors at once, or derive an exact, ansatz-free algebraic incompatibility.\n\n- [AB_MINED_04_NO_ANSATZ_ONLY_IMPOSSIBILITY] Host residual warning: showing that one particular parameterized ansatz (such as Pauli/D(theta) matrices or projective 4-outcome bases) fails across both cyclic orientations does NOT establish general impossibility! An OBSTRUCTED verdict must hold for ALL rank-one refinements of arbitrary local number-conserving POVMs (allowing different POVMs at A, B, C and different POVMs on N=1, N=2, N=3).\n\n- [AB_MINED_05_THREE_SECTOR_SUBSET_IS_COMPATIBLE] Host-verified fact from Generation 1: the 3-sector subset {(2,2,2), (2,1,3), (2,3,1)} IS simultaneously attainable when B and C are not also required to be optimal in {(1,2,3), (3,2,1), (1,3,2), (3,1,2)}. Therefore any genuine incompatibility MUST use sectors where at least two different labs occupy N=2 (or couple all 6 permutations of (1,2,3) with (2,2,2)).\n\n- [AB_MINED_06_MATCHED_VS_OCCUPIED_COPY_LABELS] Track copy-label contraction carefully on |1>_e = (|10>_i|01>_j + |01>_i|10>_j)/sqrt(2): if basis states at i and j are indexed by which copy (1 or 2) is occupied locally, the Bell contraction between i_out and j_in includes the swap X = [[0,1],[1,0]] (or identity if tail uses unoccupied-copy index). State your basis convention explicitly.",
    "user_prompt": "Packet ID: SEED_03_OPERAD_ALL_SEVEN_SECTORS\n\nOperad Wireframe Layers:\nlayer_0_environment:\n  graph: Oriented triangle (AB, BC, CA) with 2 labeled copies per edge; phase triples\n    H_0=(0,0,0) vs H_pi=(0,0,pi), equal prior 1/2\n  joint_sector_benchmark: (9 + 3*sqrt(2))/16 (9/10 on (2,2,2) of weight 10/64; 1/2\n    + sqrt(2)/3 on each of the 6 Perm(1,2,3) sectors of weight 6/64; 1/2 on the remaining\n    12/64 + 6/64 weight)\n  known_single_protocol_lower_bound: (16 + 7*sqrt(2))/32 across all sectors\n  verified_gen1_lemma: \"Every local N_v=2 effect f=(\\u2113, M, r) in 1 \\u2295 4 \\u2295\\\n    \\ 1 optimal in both peripheral sectors with N_v=2 satisfies |\\u2113|^2 = |r|^2\\\n    \\ = ||M||_F^2 / 4.\"\nlayer_1_tree_skeleton:\n  operators:\n  - \"g1 := State explicit copy-label basis for N_v=1 (2 \\u2295 2), N_v=2 (1 \\u2295\\\n    \\ 4 \\u2295 1), and N_v=3 (2 \\u2295 2) at each lab v in {A, B, C}\"\n  - 'g2 := Write the exact outcome-wise Helstrom attainment equations <H_{s,+}|F><H_{s,-}|F>\n    = 0 for all 7 informative sectors: (2,2,2) and all 6 sectors of Perm(1,2,3)'\n  - g3 := Determine what operator/isometry structure the 6 Perm(1,2,3) equations +\n    completeness force on the local N=1, N=2, N=3 effects at A, B, C\n  - g4 := Combine g3 with the (2,2,2) equation (or across all 6 Perm(1,2,3) sectors)\n    to either construct an explicit 7-sector-optimal local POVM family or prove an\n    exact ansatz-free algebraic contradiction\nlayer_2_congruence_ideals:\n- \"IDEAL_COMPLETENESS_ALL_LABS: \\u2211_x E^{(v,1)}_x = I_4, \\u2211_x E^{(v,2)}_x =\\\n  \\ I_6, \\u2211_x E^{(v,3)}_x = I_4 for v=A,B,C\"\n- 'IDEAL_ALL_SEVEN_SECTORS_EXACT: Either verify <H_{s,+}|F><H_{s,-}|F> = 0 for all\n  product outcomes in all 7 sectors, OR exhibit an exact algebraic identity derived\n  from completeness + a subset of sector equations that contradicts another sector\n  equation for EVERY possible POVM.'\n\nSeed Task:\nClose the full 2-copy triangle shared-measurement problem:\nTwo labeled copies per edge on oriented cycle (AB, BC, CA), phase triples (0,0,0) vs (0,0,pi) equally likely.\nOne simultaneous local number-conserving POVM per lab (each lab v in {A,B,C} chooses one fixed POVM on each of its local number sectors N_v in {0,1,2,3,4}), followed by classical pooling of all three labs' outcomes.\nCan one family of local effects attain EVERY sector Helstrom optimum at once (achieving the full joint benchmark (9 + 3*sqrt(2))/16)?\n- If YES (status = DERIVED): give explicit copy-labeled effects for A, B, C on N=1, N=2, N=3 and verify all 7 informative sectors ((2,2,2) and all 6 permutations of (1,2,3)) plus completeness.\n- If NO (status = OBSTRUCTED): derive ansatz-free, incompatible equality conditions forced on the local effects across the global sectors (keeping the split-edge copy-label Bell multiplicity). A numerical gap or restricted-ansatz check earns no verdict.",
    "response_schema": {
      "name": "spk001_operad_family_packet",
      "strict": true,
      "schema": {
        "type": "object",
        "additionalProperties": false,
        "required": [
          "derived_under_policy",
          "authority_effect",
          "prompt_family_id",
          "generation_id",
          "status",
          "operators_used",
          "intermediate_bindings",
          "congruence_checks",
          "terminal_witness",
          "candidate_antibodies_mined",
          "self_grade",
          "best_three_next_moves"
        ],
        "properties": {
          "derived_under_policy": {
            "type": "string",
            "enum": [
              "SPK-001"
            ]
          },
          "authority_effect": {
            "type": "string",
            "enum": [
              "None"
            ]
          },
          "prompt_family_id": {
            "type": "string"
          },
          "generation_id": {
            "type": "integer"
          },
          "status": {
            "type": "string",
            "enum": [
              "DERIVED",
              "OBSTRUCTED",
              "TYPED_REFUSAL"
            ]
          },
          "operators_used": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "intermediate_bindings": {
            "type": "array",
            "items": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "slot_id",
                "colour",
                "expression"
              ],
              "properties": {
                "slot_id": {
                  "type": "string"
                },
                "colour": {
                  "type": "string"
                },
                "expression": {
                  "type": "string"
                }
              }
            }
          },
          "congruence_checks": {
            "type": "array",
            "items": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "ideal_id",
                "lhs",
                "rhs",
                "verdict"
              ],
              "properties": {
                "ideal_id": {
                  "type": "string"
                },
                "lhs": {
                  "type": "string"
                },
                "rhs": {
                  "type": "string"
                },
                "verdict": {
                  "type": "string",
                  "enum": [
                    "PASS",
                    "FAIL"
                  ]
                }
              }
            }
          },
          "terminal_witness": {
            "type": "string"
          },
          "candidate_antibodies_mined": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "self_grade": {
            "type": "object",
            "additionalProperties": false,
            "required": [
              "evidence_level",
              "narrowest_defensible_claim",
              "weakest_step",
              "seed_allows_refutation"
            ],
            "properties": {
              "evidence_level": {
                "type": "string",
                "enum": [
                  "F0",
                  "F1",
                  "F2",
                  "F3"
                ]
              },
              "narrowest_defensible_claim": {
                "type": "string"
              },
              "weakest_step": {
                "type": "string"
              },
              "seed_allows_refutation": {
                "type": "boolean"
              }
            }
          },
          "best_three_next_moves": {
            "type": "array",
            "items": {
              "type": "string"
            }
          }
        }
      }
    }
  },
  "response": {
    "status": "completed",
    "parsed": {
      "derived_under_policy": "SPK-001",
      "authority_effect": "None",
      "prompt_family_id": "SEED_03_OPERAD_ALL_SEVEN_SECTORS",
      "generation_id": 3,
      "status": "DERIVED",
      "operators_used": [
        "Op_edge_bell_lift",
        "Op_helstrom_eigenspace_orthogonality",
        "Op_completeness_sum",
        "Op_operator_commutator_or_holonomy_invariant"
      ],
      "intermediate_bindings": [
        {
          "slot_id": "g1",
          "colour": "Copy-labeled local number bases",
          "expression": "Use incoming modes before outgoing modes at every lab. On a split incoming edge, e_j (j=0,1) labels unoccupied copy j+1; on a split outgoing edge, e_j labels occupied copy j+1. Thus a split edge contracts matching indices with coefficient 1/√2. Write local occupation pairs as (incoming,outgoing). The N=1 effect vector (a,b) has a on (1,0) and b on (0,1). The N=2 vector (ℓ,M,r) has ℓ on (2,0), M on (1,1) with incoming row and outgoing column, and r on (0,2). The N=3 vector (c,d) has c on (2,1) and d on (1,2). Each (1,1) block retains all four copy-labeled entries. The effect for a vector f is |f⟩⟨f|."
        },
        {
          "slot_id": "g2",
          "colour": "Seven exact outcome equations",
          "expression": "For each cyclic (v,w,z)=(A,B,C),(B,C,A),(C,A,B), the edge occupations on v→w,w→z,z→v are (k,k+1,k) in local sector (N_v,N_w,N_z)=(2,3,1), and (k,k−1,k) in sector (2,1,3). The two allowed shifts in each sector have opposite phase parity. Their normalized contractions give, respectively, (b_z^T M_v d_w)^2=2(ℓ_v c_w^T a_z)^2 and (c_z^T M_v a_w)^2=2(r_v b_w^T d_z)^2. These are six equations, one per sector, required for every product outcome. In (2,2,2), the even branch is the normalized sum of the all-0 and all-2 edge terms, and the odd branch is the all-split term. Their contractions are (ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)/√2 and tr(M_A M_B M_C)/√8, giving tr(M_A M_B M_C)^2=4(ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)^2, where the left side means the square of the trace. All seven equalities use complex squares, not absolute squares: the two branch contractions must agree up to a sign."
        },
        {
          "slot_id": "g3",
          "colour": "Forced norm, frame, and isometry identities",
          "expression": "Taking absolute squares in the sign equations and summing over both peripheral labs with completeness gives ||M||_F²=4|ℓ|²=4|r|². Summing instead over the N=2 lab and one peripheral lab gives ||a||=||b|| and ||c||=||d|| for every local outcome. For nonzero N=2 effects put T=M/(√2ℓ), ρ=r/ℓ, and μ=|ℓ|². Then |ρ|=1, ||T||_F²=2, and at each lab Σμ=1, Σμρ=0, Σμ vec(T)=Σμ conj(ρ) vec(T)=0, and Σμ vec(T)vec(T)†=I_4/2. The six equations become b_z^T T_v d_w=±c_w^T a_z and c_z^T T_v a_w=±ρ_v b_w^T d_z. Summing over one peripheral lab gives ||T_v d_w||=||d_w||, ||T_v a_w||=||a_w||, ||T_v^T b_z||=||b_z||, and ||T_v^T c_z||=||c_z|| on the corresponding outcome vectors. Averaging the squared magnitudes over the N=2 lab gives |c_w^T a_z|²=||c_w||²||a_z||²/2 and |b_w^T d_z|²=||b_w||²||d_z||²/2. In particular, two independent b_z vectors and two independent d_w vectors give four complex-linear coordinates for T_v: divide each contraction b_z^T T_v d_w by its nonzero c_w^T a_z. In these coordinates all outcomes are real signs. Using c_z and a_w in the other orientation gives the corresponding real-coordinate restriction on T_v/ρ_v. No assumption that an arbitrary T_v is unitary is needed."
        },
        {
          "slot_id": "g4",
          "colour": "Explicit fixed POVMs",
          "expression": "Set W=[[1,1],[1,−1]]/√2, h_j=W e_j, Z=diag(1,−1), D_A=diag(1,i), and D_B=D_C=I_2. Write u_{v,j}=(D_v)_{jj}. Set λ_A=(1+i)/√2 and λ_B=λ_C=1. At each v the four N=1 outcomes are (a,b)=(u_{v,j} e_j, σ h_j)/√2, and the four N=3 outcomes are (c,d)=(σ h_j, λ_v u_{v,j} e_j)/√2, with j=0,1 and σ=±1 chosen independently on each sector. At each v, with successor w and predecessor z, take eight N=2 outcomes indexed by p,q∈{0,1}, ε∈{−1,+1}. Define Q_v=W D_z Z^p W Z^q D_w†, T_v=ε conj(λ_w) Q_v, and ρ_v=conj(λ_z λ_w)(−1)^(p+q). The effect vector is (ℓ_v,M_v,r_v)=(1/√8,T_v/2,ρ_v/√8). Use the identity effect on each one-dimensional N=0 and N=4 space. All choices are fixed by the lab and its own number sector."
        }
      ],
      "congruence_checks": [
        {
          "ideal_id": "IDEAL_COMPLETENESS_ALL_LABS",
          "lhs": "At N=1 and N=3, summing over σ cancels the mixed blocks; summing over j gives the identity on each two-dimensional block. At N=2, the ℓ and r sums each equal 8/8=1. The ℓ–r mixed sum vanishes by parity of p+q, and both mixed sums involving M vanish by the paired ε signs. Put X=WZW. For each lab Q_v=(W D_z W)X^p Z^q D_w†; the four X^p Z^q have squared Frobenius norm 2 and are pairwise trace-orthogonal. The fixed unitary factors preserve these pairings, so Σ_{p,q} vec(Q_v)vec(Q_v)†=2I_4. The M block sum is (2/4) times that sum, hence I_4.",
          "rhs": "At each of A, B, and C, the effect sums are I_4 on N=1, I_6 on N=2, and I_4 on N=3.",
          "verdict": "PASS"
        },
        {
          "ideal_id": "IDEAL_ALL_SEVEN_SECTORS_EXACT",
          "lhs": "Peripheral check: for indices j at z and k at w, h_j^T Q_v e_k=u_{z,j} conj(u_{w,k})(−1)^(pj+qk) W_{jk}. In b_z^T T_v d_w, the factor λ_w cancels conj(λ_w); the remaining complex factor is u_{z,j} W_{jk}/2, up to a real sign. The same factor occurs in c_w^T a_z because W_{kj}=W_{jk}. In c_z^T T_v a_w, the factor is conj(λ_w)u_{z,j} W_{jk}/2, up to sign. In ρ_v b_w^T d_z the factor ρ_v λ_z equals conj(λ_w) up to sign, giving the same contraction up to sign. This checks both orientations at each of A, B, and C. Central check: put P=D_A, R=W P W, and L_v=X^{p_v} Z^{q_v}. Then Q_A Q_B Q_C=L_A R L_B L_C P†. Here R=((1+i)I+(1−i)X)/2 and P†=((1−i)I+(1+i)Z)/2. In the four-term expansion of the trace, exactly one term has both total exponents even and contributes trace ±2 times its coefficient; the other three terms are traceless. Each coefficient has magnitude 1/2, so the trace has magnitude 1. The product is unitary with determinant δ=(−1)^(Σ_v(p_v+q_v)). For a 2×2 unitary S, tr(S)=det(S) conj(tr(S)), so tr(Q_A Q_B Q_C)^2=δ. With Λ=λ_Aλ_Bλ_C, it follows that tr(T_A T_B T_C)^2=conj(Λ)^2 δ=ρ_Aρ_Bρ_C. This phase is ±i, so it also equals (1+ρ_Aρ_Bρ_C)^2/2. Substituting M_v=√2ℓ_v T_v gives the central equation in g2.",
          "rhs": "For every product outcome in each of the seven informative sectors, the two normalized branch contractions agree up to sign, so ⟨H_{s,+}|F⟩⟨H_{s,−}|F⟩=0.",
          "verdict": "PASS"
        }
      ],
      "terminal_witness": "Yes. The fixed copy-labeled POVMs in g4 attain all seven sector Helstrom optima at once. After pooling, assign each informative outcome to the Helstrom eigenvector with nonzero overlap; if both overlaps vanish, the assignment is immaterial. The other sectors contribute their equal-prior success probability 1/2. The total is (10/64)(9/10)+(36/64)(1/2+√2/3)+(18/64)(1/2)=(9+3√2)/16.",
      "candidate_antibodies_mined": [
        "AB_CANDIDATE_07_CENTRAL_TRACE_PHASE: A unit-modulus trace is insufficient. Check its square against the product of the same ρ phases used in the peripheral equations.",
        "AB_CANDIDATE_08_MIXED_BLOCK_COMPLETENESS: Identity sums on the diagonal blocks are insufficient. In this family ε pairing cancels the M mixed blocks, while p+q parity cancels the ℓ–r block."
      ],
      "self_grade": {
        "evidence_level": "F3",
        "narrowest_defensible_claim": "The explicit four-, eight-, and four-outcome POVMs on local N=1, N=2, and N=3 attain the stated joint benchmark for this oriented two-copy triangle. The construction does not classify all optimal POVMs.",
        "weakest_step": "Replay should check the copy-index transpose and the λ conjugations in the two peripheral orientations before checking the central phase.",
        "seed_allows_refutation": true
      },
      "best_three_next_moves": [
        "Replay the two peripheral identities in the declared copy basis for all three cyclic placements.",
        "Replay the four-term central trace expansion and compare its square with the product of the ρ phases.",
        "Replay all mixed-block completeness sums and the pooled success probability."
      ]
    },
    "raw_output": "{\n  \"derived_under_policy\": \"SPK-001\",\n  \"authority_effect\": \"None\",\n  \"prompt_family_id\": \"SEED_03_OPERAD_ALL_SEVEN_SECTORS\",\n  \"generation_id\": 3,\n  \"status\": \"DERIVED\",\n  \"operators_used\": [\n    \"Op_edge_bell_lift\",\n    \"Op_helstrom_eigenspace_orthogonality\",\n    \"Op_completeness_sum\",\n    \"Op_operator_commutator_or_holonomy_invariant\"\n  ],\n  \"intermediate_bindings\": [\n    {\n      \"slot_id\": \"g1\",\n      \"colour\": \"Copy-labeled local number bases\",\n      \"expression\": \"Use incoming modes before outgoing modes at every lab. On a split incoming edge, e_j (j=0,1) labels unoccupied copy j+1; on a split outgoing edge, e_j labels occupied copy j+1. Thus a split edge contracts matching indices with coefficient 1/√2. Write local occupation pairs as (incoming,outgoing). The N=1 effect vector (a,b) has a on (1,0) and b on (0,1). The N=2 vector (ℓ,M,r) has ℓ on (2,0), M on (1,1) with incoming row and outgoing column, and r on (0,2). The N=3 vector (c,d) has c on (2,1) and d on (1,2). Each (1,1) block retains all four copy-labeled entries. The effect for a vector f is |f⟩⟨f|.\"\n    },\n    {\n      \"slot_id\": \"g2\",\n      \"colour\": \"Seven exact outcome equations\",\n      \"expression\": \"For each cyclic (v,w,z)=(A,B,C),(B,C,A),(C,A,B), the edge occupations on v→w,w→z,z→v are (k,k+1,k) in local sector (N_v,N_w,N_z)=(2,3,1), and (k,k−1,k) in sector (2,1,3). The two allowed shifts in each sector have opposite phase parity. Their normalized contractions give, respectively, (b_z^T M_v d_w)^2=2(ℓ_v c_w^T a_z)^2 and (c_z^T M_v a_w)^2=2(r_v b_w^T d_z)^2. These are six equations, one per sector, required for every product outcome. In (2,2,2), the even branch is the normalized sum of the all-0 and all-2 edge terms, and the odd branch is the all-split term. Their contractions are (ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)/√2 and tr(M_A M_B M_C)/√8, giving tr(M_A M_B M_C)^2=4(ℓ_Aℓ_Bℓ_C+r_Ar_Br_C)^2, where the left side means the square of the trace. All seven equalities use complex squares, not absolute squares: the two branch contractions must agree up to a sign.\"\n    },\n    {\n      \"slot_id\": \"g3\",\n      \"colour\": \"Forced norm, frame, and isometry identities\",\n      \"expression\": \"Taking absolute squares in the sign equations and summing over both peripheral labs with completeness gives ||M||_F²=4|ℓ|²=4|r|². Summing instead over the N=2 lab and one peripheral lab gives ||a||=||b|| and ||c||=||d|| for every local outcome. For nonzero N=2 effects put T=M/(√2ℓ), ρ=r/ℓ, and μ=|ℓ|². Then |ρ|=1, ||T||_F²=2, and at each lab Σμ=1, Σμρ=0, Σμ vec(T)=Σμ conj(ρ) vec(T)=0, and Σμ vec(T)vec(T)†=I_4/2. The six equations become b_z^T T_v d_w=±c_w^T a_z and c_z^T T_v a_w=±ρ_v b_w^T d_z. Summing over one peripheral lab gives ||T_v d_w||=||d_w||, ||T_v a_w||=||a_w||, ||T_v^T b_z||=||b_z||, and ||T_v^T c_z||=||c_z|| on the corresponding outcome vectors. Averaging the squared magnitudes over the N=2 lab gives |c_w^T a_z|²=||c_w||²||a_z||²/2 and |b_w^T d_z|²=||b_w||²||d_z||²/2. In particular, two independent b_z vectors and two independent d_w vectors give four complex-linear coordinates for T_v: divide each contraction b_z^T T_v d_w by its nonzero c_w^T a_z. In these coordinates all outcomes are real signs. Using c_z and a_w in the other orientation gives the corresponding real-coordinate restriction on T_v/ρ_v. No assumption that an arbitrary T_v is unitary is needed.\"\n    },\n    {\n      \"slot_id\": \"g4\",\n      \"colour\": \"Explicit fixed POVMs\",\n      \"expression\": \"Set W=[[1,1],[1,−1]]/√2, h_j=W e_j, Z=diag(1,−1), D_A=diag(1,i), and D_B=D_C=I_2. Write u_{v,j}=(D_v)_{jj}. Set λ_A=(1+i)/√2 and λ_B=λ_C=1. At each v the four N=1 outcomes are (a,b)=(u_{v,j} e_j, σ h_j)/√2, and the four N=3 outcomes are (c,d)=(σ h_j, λ_v u_{v,j} e_j)/√2, with j=0,1 and σ=±1 chosen independently on each sector. At each v, with successor w and predecessor z, take eight N=2 outcomes indexed by p,q∈{0,1}, ε∈{−1,+1}. Define Q_v=W D_z Z^p W Z^q D_w†, T_v=ε conj(λ_w) Q_v, and ρ_v=conj(λ_z λ_w)(−1)^(p+q). The effect vector is (ℓ_v,M_v,r_v)=(1/√8,T_v/2,ρ_v/√8). Use the identity effect on each one-dimensional N=0 and N=4 space. All choices are fixed by the lab and its own number sector.\"\n    }\n  ],\n  \"congruence_checks\": [\n    {\n      \"ideal_id\": \"IDEAL_COMPLETENESS_ALL_LABS\",\n      \"lhs\": \"At N=1 and N=3, summing over σ cancels the mixed blocks; summing over j gives the identity on each two-dimensional block. At N=2, the ℓ and r sums each equal 8/8=1. The ℓ–r mixed sum vanishes by parity of p+q, and both mixed sums involving M vanish by the paired ε signs. Put X=WZW. For each lab Q_v=(W D_z W)X^p Z^q D_w†; the four X^p Z^q have squared Frobenius norm 2 and are pairwise trace-orthogonal. The fixed unitary factors preserve these pairings, so Σ_{p,q} vec(Q_v)vec(Q_v)†=2I_4. The M block sum is (2/4) times that sum, hence I_4.\",\n      \"rhs\": \"At each of A, B, and C, the effect sums are I_4 on N=1, I_6 on N=2, and I_4 on N=3.\",\n      \"verdict\": \"PASS\"\n    },\n    {\n      \"ideal_id\": \"IDEAL_ALL_SEVEN_SECTORS_EXACT\",\n      \"lhs\": \"Peripheral check: for indices j at z and k at w, h_j^T Q_v e_k=u_{z,j} conj(u_{w,k})(−1)^(pj+qk) W_{jk}. In b_z^T T_v d_w, the factor λ_w cancels conj(λ_w); the remaining complex factor is u_{z,j} W_{jk}/2, up to a real sign. The same factor occurs in c_w^T a_z because W_{kj}=W_{jk}. In c_z^T T_v a_w, the factor is conj(λ_w)u_{z,j} W_{jk}/2, up to sign. In ρ_v b_w^T d_z the factor ρ_v λ_z equals conj(λ_w) up to sign, giving the same contraction up to sign. This checks both orientations at each of A, B, and C. Central check: put P=D_A, R=W P W, and L_v=X^{p_v} Z^{q_v}. Then Q_A Q_B Q_C=L_A R L_B L_C P†. Here R=((1+i)I+(1−i)X)/2 and P†=((1−i)I+(1+i)Z)/2. In the four-term expansion of the trace, exactly one term has both total exponents even and contributes trace ±2 times its coefficient; the other three terms are traceless. Each coefficient has magnitude 1/2, so the trace has magnitude 1. The product is unitary with determinant δ=(−1)^(Σ_v(p_v+q_v)). For a 2×2 unitary S, tr(S)=det(S) conj(tr(S)), so tr(Q_A Q_B Q_C)^2=δ. With Λ=λ_Aλ_Bλ_C, it follows that tr(T_A T_B T_C)^2=conj(Λ)^2 δ=ρ_Aρ_Bρ_C. This phase is ±i, so it also equals (1+ρ_Aρ_Bρ_C)^2/2. Substituting M_v=√2ℓ_v T_v gives the central equation in g2.\",\n      \"rhs\": \"For every product outcome in each of the seven informative sectors, the two normalized branch contractions agree up to sign, so ⟨H_{s,+}|F⟩⟨H_{s,−}|F⟩=0.\",\n      \"verdict\": \"PASS\"\n    }\n  ],\n  \"terminal_witness\": \"Yes. The fixed copy-labeled POVMs in g4 attain all seven sector Helstrom optima at once. After pooling, assign each informative outcome to the Helstrom eigenvector with nonzero overlap; if both overlaps vanish, the assignment is immaterial. The other sectors contribute their equal-prior success probability 1/2. The total is (10/64)(9/10)+(36/64)(1/2+√2/3)+(18/64)(1/2)=(9+3√2)/16.\",\n  \"candidate_antibodies_mined\": [\n    \"AB_CANDIDATE_07_CENTRAL_TRACE_PHASE: A unit-modulus trace is insufficient. Check its square against the product of the same ρ phases used in the peripheral equations.\",\n    \"AB_CANDIDATE_08_MIXED_BLOCK_COMPLETENESS: Identity sums on the diagonal blocks are insufficient. In this family ε pairing cancels the M mixed blocks, while p+q parity cancels the ℓ–r block.\"\n  ],\n  \"self_grade\": {\n    \"evidence_level\": \"F3\",\n    \"narrowest_defensible_claim\": \"The explicit four-, eight-, and four-outcome POVMs on local N=1, N=2, and N=3 attain the stated joint benchmark for this oriented two-copy triangle. The construction does not classify all optimal POVMs.\",\n    \"weakest_step\": \"Replay should check the copy-index transpose and the λ conjugations in the two peripheral orientations before checking the central phase.\",\n    \"seed_allows_refutation\": true\n  },\n  \"best_three_next_moves\": [\n    \"Replay the two peripheral identities in the declared copy basis for all three cyclic placements.\",\n    \"Replay the four-term central trace expansion and compare its square with the product of the ρ phases.\",\n    \"Replay all mixed-block completeness sums and the pooled success probability.\"\n  ]\n}",
    "candidate_lean": null
  },
  "receipt": {
    "provider": "openai",
    "response_id": "resp_09126ef02db4433d006b016d113d9887d298dd04cb5faeeef2",
    "model": "gpt-6.2-sol",
    "requested_model": "gpt-6.2-sol",
    "reasoning_effort": "xhigh",
    "max_output_tokens": 64000,
    "status": "completed",
    "elapsed_seconds": 219.772,
    "elapsed_ms": 219772.4,
    "usage": {
      "input_tokens": 2575,
      "input_tokens_details": {
        "cached_tokens": 0,
        "cache_write_tokens": 2572,
        "cache_write_tokens_details": {
          "ttl_12h_tokens": 0,
          "ttl_30m_tokens": 2572
        }
      },
      "output_tokens": 17107,
      "output_tokens_details": {
        "reasoning_tokens": 14418
      },
      "total_tokens": 19682
    },
    "schema_json_parsed": true
  },
  "host_verifications": {
    "host_exact_qsqrt2i_receipt.json": {
      "AuthorityEffect": "None",
      "verifier": "fugu/exact_qsqrt2i_verifier.py",
      "domain": "Q(sqrt(2), i) over fractions.Fraction (zero floating-point operations)",
      "hilbert_space_dim": 4096,
      "outcomes_per_lab": 18,
      "joint_outcomes_checked": 5832,
      "completeness_A_I16": true,
      "completeness_B_I16": true,
      "completeness_C_I16": true,
      "total_prob_H0": "1",
      "total_prob_Hpi": "1",
      "global_psucc_exact": "9/16 + (3/16)*sqrt(2)",
      "matches_joint_benchmark_9_plus_3sqrt2_over_16": true,
      "sectors": {
        "(0, 2, 4)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(0, 3, 3)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(0, 4, 2)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(1, 1, 4)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(1, 2, 3)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(1, 3, 2)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(1, 4, 1)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(2, 0, 4)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(2, 1, 3)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(2, 2, 2)": {
          "weight": "5/32",
          "cond_psucc": "9/10 + (0)*sqrt(2)"
        },
        "(2, 3, 1)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(2, 4, 0)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(3, 0, 3)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(3, 1, 2)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(3, 2, 1)": {
          "weight": "3/32",
          "cond_psucc": "1/2 + (1/3)*sqrt(2)"
        },
        "(3, 3, 0)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(4, 0, 2)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(4, 1, 1)": {
          "weight": "1/32",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        },
        "(4, 2, 0)": {
          "weight": "1/64",
          "cond_psucc": "1/2 + (0)*sqrt(2)"
        }
      }
    }
  }
}
````
<!-- PFP_RECORD_JSON_END -->
