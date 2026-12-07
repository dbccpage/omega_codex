# Residue-class square and the Woland V1 replay

**Statement** On the two normalized rational profiles below, closure has one value while the demanded increments differ. One extra Boolean observation suffices on that roster. A third profile breaks the first decoder and supplies a regression case for the next repair.

**Holds On (Terms)** The finite task is to recover \(F(6)-F(5)\) for the declared profiles. The initial report is \(d_2d_1F(0,5,6)\). The extra observations available to the replay are the positivity of \(F(2)\) and of \(F(3)\), in that order. Cost counts additional Boolean observations. Lean supplies rational arithmetic and natural indexing. The binary Rust packet and the analytic question have their own carriers.

**Discharges / Extends** `no_closure_decoder`, `sample_two_decodes_original`, `sample_two_collision` and `sample_three_decodes_extended` verify the failure and both finite decoders. The historical higher-power theorem has explicit terms for the logarithm, the character contribution and the square root. [Lean controls](ResidueCocycle.lean) · [Higher-power terms](HigherPowerMajorant.lean)

**Counterexamples / Excluded Scope** The delayed profile agrees with the flat profile at the first added observation. The unrestricted prime-cancellation estimate and the implication for actual zeros remain open in this derivation.

**Lean / Rust / Receipt Pointers** [Obstruction DAG](residue_square_obstruction_dag.json) · [Executable replay](replay_residue_dag.py) · [Verification receipt](residue_square_receipt.json) · [Woland V1](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md)

countermodel: The flat profile and \(F(n)=n-1\) both report zero closure. Their increments into 6 are 0 and 1.

obstructs: A function of that closure value alone cannot return the increment for both profiles.

countermodel: On the enlarged roster \(F(n)=\max(n-2,0)\) agrees with the flat profile at cutoff 2, yet their increments into 6 differ.

obstructs: Reusing the two-profile decoder after changing its roster gives an incorrect answer.

## 1. Witness and obstruction

| Profile \(F\) | Closure | \(F(2)>0\) | \(F(3)>0\) | Demanded increment |
| --- | ---: | ---: | ---: | ---: |
| \(0\) | 0 | 0 | 0 | 0 |
| \(n-1\) | 0 | 1 | 1 | 1 |
| \(\max(n-2,0)\) | 0 | 0 | 1 | 1 |

The original `linear_pair_against_prime_support` checked a single profile and that 6 is not a prime power. The table supplies the missing second input. For actual arithmetic, the raw von Mangoldt increment into 6 is zero. After subtracting \(n-1\) at modulus one, the centered increment is \(-1\). The `Unit` reindexing lemma fixes the single residue label. Neither computation establishes a growth bound.

## 2. Same-carrier repairs and structure

The replay exhausts decoders on the old report by exhibiting incompatible demands in one fiber. It then reads the first available observation that separates a conflicting pair, preserves the old report, and checks **every** input. On the original roster it adds the cutoff-2 bit. With the delayed profile added, it retains that bit, rechecks the witness and adds the cutoff-3 bit. Removing the new bit restores the corresponding collision. The second repair costs one additional bit under the requirement to keep the first. With only the old bit available, the replay returns the unresolved pair. The labels used to choose a bit come from Lean on this complete finite roster. The resulting decoder reads only its observations. These are Woland Mode 3A report refinements. The candidate observations are supplied by the finite profiles.

For the separate binary work packet, \(d_0u=(u,u)\), \(d_1(a,b)=a+b\bmod2\), and \(\omega=(1,0)\). Both possible gauge corrections leave weight 1 and curl 1. The gate gives `ActiveClosureFailure` in V1 terminology with \((\Phi_1,\Gamma_2)=(1,1)\) using binary unit Hamming cost. The theorem `no_face_faithful_repair` applies to every target complex on its stated terms. A commuting transport faithful on the old face satisfies \(d'_1F_1\omega=F_2d_1\omega=F_2(1)\ne0\). Repeating this transport cannot make the preserved residual exact. A Mode 3B lift needs a named new obligation, the exhaustion witness, the transport and loss ledger, all nine V1 checks and detector replay on the target. This run supplies no such lift. The binary diagnostic supplies no arithmetic mass.

## 3. Append-only tape audit

The submitted word is `CMCIMDR`. Its bytes and seven hashes are preserved. V1 reached `main` after the submitted commit. This comparison uses its pinned phase and operation rules. The live prompt now requires a failure DAG for every problem. [V1 at review](https://github.com/dbccpage/omega_codex/blob/c7d54b0c7553cbe9abec5a592b8a6fd793e3dea4/experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md) [Historical tape](residue_square_ddc_trace.jsonl) · [V1 operation laws](../../../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md#L195-L213)

| Submitted evidence | V1 finding |
| --- | --- |
| Rows 1–4 | The word omits the opening `C I R I` basis and witness sequence. The change to a `C1` report is a context claim. |
| Rows 2 and 5, `M`, and row 4, `I` | Each stored before-state differs from its after-state. V1 requires the same state on these operations. |
| Row 6, `D` | It follows a refusal without an explicit restart. It supplies an integer inequality but no sealed loss ledger, no transport, and no measured decrease. |
| Row 7, `R` | Its witness is the historical next-operation field. Rust verified one `R` on the separately bound work packet and proposal, with `OpenObstruction`, authority `None` and promotion disabled. The row hashes authenticate the text and order. |

The seven rows lack the V1 per-step diagnostic fields. The finite report repairs above are new, replayed evidence and are recorded in the DAG with their controls. There is no submitted `Λ`. [Work packet](residue_square_work.json) · [Proposal](residue_square_proposal.json)

## 4. Scope and next work

For a real cutoff \(x\ge2\), every character has \(|\chi(p^k)|\le1\). If a prime contributes \(m\ge1\) higher powers, the exponents are \(2,\ldots,m+1\), hence \(p^m\le x\). The triangle inequality bounds its entire contribution by \(m\log p\le\log x\). At most \(\lfloor\sqrt x\rfloor\) primes contribute. Summing gives the real bound \(\sqrt x\log x\). This is an ordinary mathematical proof. The Lean gap is instantiating the actual character, its finite sum, the real logarithm and the real cutoff together. The three saved fields below record that formalization frontier.

The global arithmetic obligation is square-root-scale cancellation across **distinct primes in the same reduced residue class**, for each modulus and every cutoff. `DiagonalBudget.diagonal_fits` bounds a natural-number expression in \(\log_2 x\) after clearing powers. At modulus one, even the prime-only estimate concerns \(\theta(x)-(x-1)\). The shared charge of `[4]` and `[3,1]` is a comparison of presentation lengths. `CLAIM-RH` remains open on this independent route. [Diagonal theorem](DiagonalBudget.lean) · [Charge example](AggregateLiftBudget.lean)

The real diagonal sum is at most \(x(\log x)^2\) because at most \(\lfloor x\rfloor\) primes contribute and each squared logarithm is at most \((\log x)^2\).

Run the following from this directory in a checkout with the pinned Lean and Rust toolchains. The replay derives the observations from Lean, checks the DAG and runs the Rust gate on the deposited bytes. `--gate-bin PATH` selects an already built `dda_gate` with matching sources. `--receipt PATH` writes fresh evidence.

```sh
python3 replay_residue_dag.py
python3 -m unittest test_residue_dag.py
```

### Strongest proved lemmas

GRH.HigherPower.per_prime_at_most_log {α : Type} (L : GRH.HigherPower.Law α) (p m x : Nat) (hp : 0 < p) (hm : p ^ m ≤ x)
  (hx : 1 ≤ x) : L.le (GRH.HigherPower.nsmul L.add L.zero m (L.log p)) (L.log x)
GRH.HigherPower.prime_slots (x : Nat) (ps : List Nat) (hN : ps.Nodup) (h1 : ∀ (p : Nat), p ∈ ps → 1 ≤ p)
  (hB : ∀ (p : Nat), p ∈ ps → p * p ≤ x) : ps.length ≤ x.sqrt
GRH.HigherPower.higher_power_majorant {α : Type} (L : GRH.HigherPower.Law α) (x : Nat) (hx : 2 ≤ x)
  (ps : List (Nat × Nat)) (contrib : Nat × Nat → α)
  (hterms : ∀ (t : Nat × Nat), t ∈ ps → 2 ≤ t.fst ∧ t.snd = GRH.HigherPower.higherCount t.fst x ∧ t.fst * t.fst ≤ x)
  (hchar : ∀ (t : Nat × Nat), t ∈ ps → L.le (contrib t) (GRH.HigherPower.nsmul L.add L.zero t.snd (L.log t.fst)))
  (hdistinct : (List.map Prod.fst ps).Nodup) :
  L.le (GRH.HigherPower.sumOf L.add L.zero (List.map contrib ps)) (L.sqrtLog x)
GRH.HigherPower.Law.floor_le_sqrt {α : Type} (self : GRH.HigherPower.Law α) (x : Nat) :
  self.le (GRH.HigherPower.nsmul self.add self.zero x.sqrt (self.log x)) (self.sqrtLog x)

### First unproved line

For every integer `q ≥ 1`, every Dirichlet character `χ` modulo `q`, and every real `x ≥ 2`,
`|∑_{p^k ≤ x, k ≥ 2} χ(p^k) log p| ≤ √x log x`.

### One next operation

From `|χ| ≤ 1`, bound each higher-power contribution by `m log p`: for every Dirichlet character `χ`, every prime `p`, and `m = higherCount p x`, the absolute value of `∑_{k ≥ 2, p^k ≤ x} χ(p^k) log p` is at most `m log p`. The analytic step is not discharged.
