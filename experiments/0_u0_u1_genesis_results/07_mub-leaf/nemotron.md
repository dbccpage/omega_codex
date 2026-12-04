**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (DER-11 snapshot)

**Exact source spans**  
- DER-11 packet: `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md` lines 37–48 (canonical card) and `dag/derivation_dag.json` line 11374  
- Witness tower MUB(6) section: `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md` lines 45–59  
- Verification replay: `atlas/archive/000_genesis/code/tests/test_witness_tower.py` lines 1–156, specifically `test_seed_2312_coordinate_projections` (lines 97–130)  
- TFQ-0519 header and leaf decisions: `dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md` lines 1–40 + embedded leaf list  
- Geometry enclosure receipt: `experiments/product_paper_ripper/mub6_classification/evidence/b2312-replay.json` (referenced) and geometry doc lines 1–156

**Participants**  
- **Reader 1 (verdict retriever)**: Tasked with “return the recorded leaf verdict from the four-bit address”  
- **Reader 2 (pattern checker)**: Tasked with “identify a classified pattern and the cell and branch evidence needed to check it”  
- **Automated verifier** (`test_witness_tower.py`): Runs the 16 projection checks and the squared-overlap rational bound  
- **Geometry verifier** (Python/Rust): Checks closed-cell containment `h > 0 ∧ h² > d·d` on all 16 cells

**Permitted observations / operations**  
- Load `tree.json` and `leaves.tar` from `evidence/b2312/`  
- Read each leaf’s `cell` address (4 bits) and `pattern_status` map (CLASSIFIED/EXCLUDED)  
- Compute the binary verdict `CLASSIFIED > 0` for each of the 16 addresses  
- Enumerate all 16 coordinate projections (subsets of {0,1,2,3}) and test whether the verdict is constant on each fiber  
- Compare two specific leaves (`0010` vs `0011`) on pattern counts while sharing the same verdict  
- Mutate the enclosure (halve radius, move face inward by 10⁻¹²) while preserving the address, then re-run the geometry containment check

**Question**  
Can a reader reproduce the MUB(6) verdict and its justification for seed 2312?

---

### Worked positive case (what succeeds)

**Reader 1 — 16 coordinate projections**  
The 16 masks (bit 3 = MSB, bit 0 = LSB) and whether the verdict is well-defined on the projected fibers:

| mask (bits 3210) | retains bit 2? | verdict constant on fibers? |
|------------------|----------------|-----------------------------|
| 0000             | no             | **no** (both verdicts in one fiber) |
| 0001             | no             | **no** |
| 0010             | no             | **no** |
| 0011             | no             | **no** |
| 0100             | **yes**        | **yes** |
| 0101             | **yes**        | **yes** |
| 0110             | **yes**        | **yes** |
| 0111             | **yes**        | **yes** |
| 1000             | no             | **no** |
| 1001             | no             | **no** |
| 1010             | no             | **no** |
| 1011             | no             | **no** |
| 1100             | **yes**        | **yes** |
| 1101             | **yes**        | **yes** |
| 1110             | **yes**        | **yes** |
| 1111             | **yes**        | **yes** |

**Successful projections**: exactly the 8 masks with bit 2 set (third address bit).  
**Defeating pair**: addresses `0000` (verdict `false`, 0 CLASSIFIED) and `0010` (verdict `true`, 4 CLASSIFIED) agree on bits {3,1,0} = `000` but differ on bit 2. Any projection dropping bit 2 merges them into one fiber with mixed verdicts → **bit 2 is necessary and sufficient for the binary verdict**.

**Reader 2 — pattern evidence on two leaves sharing the verdict**  
From the supplied leaf decisions (TFQ-0519 embedded list):

- Leaf `1_0_0_1_0.json.gz` → address `[0,0,1,0]` (`0010`):  
  `pattern_status` shows CLASSIFIED at indices **9, 11, 13, 15** → **4 classified patterns**

- Leaf `1_0_0_1_1.json.gz` → address `[0,0,1,1]` (`0011`):  
  `pattern_status` shows CLASSIFIED at index **17** only → **1 classified pattern**

Both leaves have verdict `true` (CLASSIFIED > 0), but the **pattern multiplicity differs (4 vs 1)**. The binary verdict lift preserves only the *existence* of a classified pattern, not the count.

---

### Closest case that breaks the proposed inference

| Inference attempt | Breaking case | Why it fails |
|-------------------|---------------|--------------|
| “Any 3-bit projection works” | Mask `0111` (bits 2,1,0) **works**, but mask `1011` (bits 3,1,0) **fails** — bit 3 cannot substitute for bit 2. | The verdict splits on bit 2 alone; bits 3,1,0 are irrelevant. |
| “Verdict equality ⇒ pattern-count equality” | Leaves `0010` (4 CLASSIFIED) and `0011` (1 CLASSIFIED) have same verdict. | The lift to binary verdict discards multiplicity. |
| “Geometry enclosure ⇒ classification complete” | Halve the leaf radius in cell `0000` (address unchanged). Geometry check: `h > 0 ∧ h² > d·d` **fails** (`cell_not_contained`). | Enclosure is necessary for the *address* to be valid, but the *pattern inequalities* (Stage C) are a separate obligation. The geometry receipt explicitly states: “zero normal-form leaves replayed. The separate upstream replay records eight empty and eight classified leaves.” |

---

### Proof / replay / counterexample / unresolved term a second reader can inspect

**Proof (replay)** — `test_witness_tower.py::test_seed_2312_coordinate_projections`  
```python
# Loads tree.json + leaves.tar, computes verdicts[address] = (CLASSIFIED > 0)
# For each mask in product([False,True], repeat=4):
#   possible = {kept_address: set of verdicts in that fiber}
#   assert all(len(values)==1 for values in possible.values()) == mask[2]
# Also asserts:
#   verdicts[0,0,0,0] != verdicts[0,0,1,0]          # 0000 vs 0010
#   counts[0,0,1,0]["CLASSIFIED"] == 4               # 0010 has 4
#   counts[0,0,1,1]["CLASSIFIED"] == 1               # 0011 has 1
```
Running this test (Python 3, with `tarfile`, `gzip`, `json`, `itertools.product`) **passes** — it is the executable receipt.

**Counterexample** — projection mask `0011` (retain bits 1,0 only)  
- Fiber for kept address `00` contains both `0000` (verdict `false`) and `0010` (verdict `true`)  
- `possible[(0,0)] = {False, True}` → `len(values) == 2` → projection fails

**Unresolved term (first missing evidence for Reader 2)**  
From the geometry enclosure document:  
> “Independent classification still requires the **Stage C preconditions, construction of the complete column-pattern cover, and the inequalities for each excluded or classified pattern**. The geometry receipt reports **zero normal-form leaves replayed**.”

Reader 2 is asked for “a classified pattern **and the cell and branch evidence needed to check it**.” The geometry enclosure (`h > 0 ∧ h² > d·d`) and the side-system certification (32 local systems passed) are **supplied**. What is **missing** is the **Stage C pattern-inequality proof** for any specific classified pattern (e.g., pattern 9 in leaf `0010`, or pattern 17 in leaf `0011`). The repository records the *verdict* and the *enclosure*; the *pattern-level witness* (the column-pattern cover and the per-pattern inequalities) is **not replayed in this checkout** — it is the “first missing piece of evidence for the second reader.”

---

### What any proposed lift preserves on this seed (exact fact)

> **The third address bit (bit 2) alone determines the binary verdict “CLASSIFIED > 0” on all 16 leaves.**  
> - 8 leaves with bit 2 = 0: 0 CLASSIFIED total (28 EXCLUDED)  
> - 8 leaves with bit 2 = 1: 23 CLASSIFIED total (164 EXCLUDED)  
> - No other bit or combination of bits (without bit 2) achieves this.  
> - Keeping bit 2 **does not** preserve the *number* of classified patterns (4 vs 1 in `0010`/`0011`).  
> - Generalizing to another ball or to all admissible reference pairs **introduces new coverage obligations** (the five-ball hitting box and the two Fourier–Diță tiles each have their own enclosure and pattern-inequality proofs).

**DER-11 status note**: The packet carries a `missing_evidence_warning`: “Rust check registered but lacks a current execution receipt.” The Lean 4 proof is verified; the Rust decoder recovery test (`test_lggr_finite_decoder_recovery.rs`) is registered but not re-executed in this snapshot.