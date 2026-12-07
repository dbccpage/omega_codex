# U0 to the L1–Hilbert boundary

program_id: l1-hilbert
role: program

This is a reading line over the signed-mixing, quarter-turn, and holonomy material already in the folder. It stops where those notes stop. It does not produce a unique Hilbert geometry from marks.

## Start

The shared U0 comparison is the pair of maps D: X → X → R and Z: R → Prop in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md). N(x, y) := Z(D(x, y)) is the zero test. The picture sheet and the L1 source map start from a declared comparison, not from an unstructured mark.

[The L1 source map](../ana_001_to_l1_hilbert/07_l1_hilbert_source_map.md) gives the order it is willing to teach: comparison, then allowed reference changes, then an invariant remainder, then a report that loses direction, then the same operation exposing that loss, then repeated turning, then explicitly supplied dynamics. [The finite-QM crosswalk](../ana_001_to_finite_qm_wdp/09_finite_qm_and_wdp_source_connections.md) states the same chain with the hypotheses left visible: declared comparisons, composable histories, signed differences, reports that may forget needed distinctions, an observer-relative pairing, a compatible quarter-turn, and only then conditional quantum states. Each arrow has a hypothesis. Those texts do not claim that the hypotheses follow from an unstructured mark.

## Steps

1. Comparison, composition, and cancellation, as [math sheet v5](../ana_001_to_dynamics/math_sheet_v5.md) rows 1–2 state them. Supply an oriented affine plane and comparison by translation. Tip-to-tail joining is vector addition. A step followed by its reverse has zero net displacement. The sheet says WDP §§1.1–1.4 requires a declared comparison structure, and that geometric reverse steps do not prove every physical operation reversible. From a supplied additive report L, the sheet records g(a, b) = L(a)^T L(b), with radical ker L. That pairing is observer-relative. The crosswalk's §2 says the same: the observer and the coordinate pairing are inputs.

2. A report can forget what the next move needs. Sheet row 3 takes ψ± = (3, ±4) / 5. The square reports agree: (9/25, 16/25). The same orthogonal matrix U = ((3, 4), (−4, 3)) / 5 sends ψ+ to (1, 0) and ψ− to (−7, −24) / 25, whose first square reports are 1 and 49/625. Equal old reports give different new ones. The source map's integer witness is the same hinge: r(a, b) = (a^2, b^2) and M(a, b) = (a + b, a − b) give r(1, 1) = r(1, −1) = (1, 1), while r(M(1, 1)) = (4, 0) and r(M(1, −1)) = (0, 4). No function of the old report reproduces both later reports. The information loss belongs to the chosen report. A signed vector with an l1 norm still retains its signs. The integer matrix satisfies M^T M = 2I and is an addition and mixing construction. The source map says it is not itself a norm-preserving quantum time evolution. The square report is declared. This is not Born uniqueness.

3. Balance, kept distinct from Noether. Sheet rows 4–5 and the crosswalk's §1 record z_{k+1} = z_k + d_0^* j_k, which preserves the vertex sum because each internal edge contributes opposite signs. For a closed cycle γ, ⟨A + d_0 λ, γ⟩ = ⟨A, γ⟩. These are balance and repair-invariance identities. The sheet and the crosswalk both say they are not Noether's theorem. An edge that leaves the drawn system requires the omitted endpoint. Internal cancellation is then not conservation of the restricted subsystem.

4. The quarter-turn is a supplied move. J(x, y) = (−y, x), so J^2 = −I and J^4 = I. With a rational pairing g that satisfies g(Jx, y) = −g(x, Jy), the sheet says the cited passage derives the scalar action (a + ib)x = ax + bJx and the Hermitian form h = g + i g(J·, ·). J and that compatibility are inputs. The opposite move −J reverses the complex orientation. Four quarter-turns give only four positions. Admitting every rational turn adds Q/Z. Its completion in a supplied circle metric is R/Z, not the time line. A full-turn clock reading does not retain the number of completed turns. The source map's multiplication rule (aI + bJ)(cI + dJ) = (ac − bd)I + (ad + bc)J teaches the arithmetic of the move. Over integers this is Gaussian-integer algebra. It does not show that nature uniquely uses this host.

5. Holonomy stays a separate sentence from intensity. The source map's firm algebraic statement is that an exact phase cochain telescopes to zero around a closed walk. The connection from phase transport to interference is marked interpretive or imported in the chapter it cites. Loop holonomy and detected intensity are not the same quantity. Zero relative phase can sit inside constructive interference, and intensity also depends on the supplied magnitudes, the mixing, and the readout. The source map says this passage is not a Noether theorem. Specifying the maps and proving a relationship would be a further derivation. This program does not add that derivation.

## Terms

Parties to the report step agree on the signed carrier, the square report, and the mixing operation. Parties to the pairing agree on an additive observer L, or on a rational pairing g together with the compatibility g(Jx, y) = −g(x, Jy). Parties to the quarter-turn agree that J is supplied. Parties to the circle-versus-line correction agree on the supplied circle metric. An unwrapped time parameter is a further choice.

The source map's scale boundary is a term of the integer witness: a normalized Hadamard uses an extra factor 1/√2 in a host that has that scalar. The diagram in that note is an addition and mixing construction unless that factor is supplied.

## Checked and paper

This line is a bounded reading. The L1 source map says no source was edited and no Lean verification was performed for the two Paper 080 issues it records. The crosswalk says the exact current Lean status of the later finite-QM texts was not checked in that reading. This program does not run Lean or Cargo.

What those notes treat as derived inside their stated hypotheses is the unique-extension property they attribute to additive maps, the radical identity Rad(g_L) = ker L, and the Hermitian form h once J and the compatibility law are supplied. What they treat as input is the comparison structure, the report, the mixing rule, J, the pairing, the circle metric, and any continuous reversible transport. Born, Everett, and Bell remain other constructions. The source map says they cannot be obtained by renaming a leftover of this line.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

It also does not derive a unique Hilbert geometry. Signed mixing, the quarter-turn, and the holonomy sentence are the line. The classical equations of motion are the dynamics program. The action equation is the Hamilton–Jacobi program. Records and the worlds verdict are the Everett program. The historical sentence in [start_here.md](../archive/start_here.md) stays in place. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), U0 comparison
- [07_l1_hilbert_source_map.md](../ana_001_to_l1_hilbert/07_l1_hilbert_source_map.md)
- [09_finite_qm_and_wdp_source_connections.md](../ana_001_to_finite_qm_wdp/09_finite_qm_and_wdp_source_connections.md), opening sequence, §§1–3, and the circle correction in §7
- [math_sheet_v5.md](../ana_001_to_dynamics/math_sheet_v5.md), rows 1–5
- [the folder README](../archive/README.md), package bound
