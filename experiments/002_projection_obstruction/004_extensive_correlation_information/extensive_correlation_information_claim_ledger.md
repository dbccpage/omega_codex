Claim Ledger — PO-004: Extensive Correlation Information
========================================================

**Paper Key:** `002_projection_obstruction/004_extensive_correlation_information`  
**Paper Identity:** `PO-004` (`004_extensive_correlation_information.md`, canonical version: `v1.0`)  
**Legacy Paper Identity:** `Paper 004` / `Paper 001I`  
**Authority:** None.

This ledger catalogs every claim in `PO-004` with its type, governing hypotheses, proof location, mechanization status, and open obligations.

---

1. Claim-by-Claim Matrix

---

| ID | Claim | Type | Hypotheses | Proof / support | Mechanization | Open obligation |
| --- | --- | --- | --- | --- | --- | --- |
| I-A1 | Product defect $D_e(t) = \|\rho_{ab}(t) - \rho_a(t)\otimes\rho_b(t)\|_1$ and rate $\nu_e$ defined. | DEFINITION | Finite quantum lattice, 1-/2-local terms | §1 | Defined | None |
| I-A2 | Independent edge matching $M \subseteq E$ constructed with $\|M\| \ge \|E\|/(2\Delta-1)$. | PROVEN | Maximum degree $\Delta$; greedy matching | §2 | Mechanized-Partial (`PO004Matching.matching_lower_bound_ratio`) | None |
| I-A3 | Quantum Pinsker inequality: $D(p \| q) \ge \frac{1}{2\ln b} \|p - q\|_1^2$. | STANDARD | Standard QI import (Hiai et al. 1981) | §2 | Imported | None |
| I-A4 | Quantum data processing inequality for partial trace. | STANDARD | Standard QI import (Nielsen-Chuang) | §2 | Imported | None |
| I-B1 | Total correlation lower bound $\mathrm{TC}_b(\rho) \ge \sum_{e \in M} D(\rho_{ab} \| \rho_a \otimes \rho_b)$. | PROVEN, CONDITIONAL | Matching $M$ and partial trace monotonicity | §3 | Prose-proved | None |
| I-B2 | Theorem 4.1: $\frac{\mathrm{TC}_b(\rho(t))}{N} \ge \frac{a \eta \nu^2}{8(2\Delta-1)\ln b} t^2$ on $0 \le t \le \frac{\nu}{48g^2}$. | PROVEN, CONDITIONAL | Active edge density $a\eta$, $g$-norm lower bound | §4 | Prose-proved | PO-011 (Entanglement Witnesses) |
| I-C1 | Host quantum lattice is imported; physical QM not derived. | SCOPE FENCE | Oracle import boundary | §5 | None | None |
| I-C2 | Proves entanglement rather than classical correlation. | REFUSED | Requires separability witness | §5 | None | PO-011 |
