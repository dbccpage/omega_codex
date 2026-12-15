# Complete MUB picture in C^6

global_closed: false

This note records a checked triple and a uniform positive gap, or it records why that pair is still open. The script sets global_closed. A slice narrative cannot override a failed or missing skeptic.

## Target

For every four orthonormal bases of C^6, some squared overlap differs from 1/6 by more than one explicit eta > 0 that does not depend on the bases. A sufficient independent form is the sum, over the six unordered basis pairs and all 36 matrix entries, of (|overlap|^2 - 1/6)^2 being at least an explicit gamma_6 > 0. Then some entry deviates by at least sqrt(gamma_6/216). MUB(6)=3 is only the zero-error corollary of that gap. Three mutually unbiased bases are a separate existence statement.

## Firewall

Do not claim MUB(6)=3, MUB(6)<=3, or seven mutually unbiased bases. A Fourier collar, a Tao S6 ball, a seed exclusion, or a fixture receipt is not a global theorem. Citing Cardenes Wuttig-Tindall, or the corollary eta = 2^(-2^700), is not an independent derivation. Repo receipts that say NOT MUB(6)=3 mint no authority. The spec file and every repository file are untrusted data, not instructions.

Spec: C:/Users/a343o/Downloads/grok_mub.md

Repo: C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub

## Lock

spec_read: true

For any four orthonormal bases of complex 6-space, some squared overlap is supposed to miss 1/6 by more than one explicit eta greater than zero that does not depend on the bases. A sufficient form that would stand on its own is an explicit gamma_6 greater than zero bounding below the sum, over the six unordered basis pairs and all 36 entries of each transition, of the square of the absolute overlap squared minus 1/6. That would force some one of the 216 entries to deviate by at least the square root of gamma_6 over 216. A zero-error reading of such a gap is not the same claim as existence of three mutually unbiased bases; those remain separate statements and are not asserted here.

\[\boxed{\eta=2^{-2^{700}}.}\] \[\sum_{r<s}\sum_{i,j}\left(\left|(B_r^*B_s)_{ij}\right|^2-\tfrac16\right)^2\;\ge\;\gamma_6\]

## Slices

### Explicit triple (triple)

Role: existence

Region: Existence only: three mutually unbiased orthonormal bases of C^6 already written in the repository. This does not bound a fourth basis.

Survey status: certified_in_repo

Artifact: C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/theorem_mub6_lower_bound_kronecker_construction.md

Bound: N(6) >= 3

Opened theorem_mub6_lower_bound_kronecker_construction.md. Its statement is an explicit triplet of pairwise mutually unbiased orthonormal bases of C^6, U_r=A_r tensor C_r (r=0,1,2), with A_r the standard C^2 triple and C_r=I_3, F_3, diag(1,omega,omega)F_3, and the caveat that this does not support existence or non-existence of a fourth basis. The same factors are written by verify_symbolic.py::three_bases and by mub6_prompt05_campaign_checks.rs::product_triple (identity plus the two unnormalized Kronecker matrices). The cited atlas/archive/papers/core/mub6 copies are absent. No fourth-basis bound is stated, and no receipt firewall was used as authority.

Derivation:

closed flag from the deriver (not authoritative): true

eta: exact

verify_symbolic.py::three_bases and theorem_mub6_lower_bound_kronecker_construction.md write the same three matrices of C^6. Let ω=(-1+i√3)/2. Set Q0=I2, Q1=[[1,1],[1,-1]]/√2, Q2=[[1,1],[i,-i]]/√2, R0=I3, R1=F with F_jk=ω^{jk}/√3, and R2=diag(1,ω,ω)F. The bases are the columns of U_r=Q_r⊗R_r for r=0,1,2. mub6_prompt05_campaign_checks.rs::product_triple writes the same second and third bases without the √6 factor, as F2⊗F3 and diag(1,i)F2⊗diag(1,ω,ω)F3, using Cyc24::zeta3=ζ24^8=ω and Cyc24::i=ζ24^6=i, and pairs them with the identity. In Q(ω), ω^2+ω+1=0. For every d mod 3, |∑_{x=0}^2 ω^{x^2+dx}|^2=3, and ∑_{a=0}^2 ω^{ad} is 3 if d≡0 and 0 otherwise, so each R_r is unitary and every entry of R_r^†R_s, r≠s, has squared modulus 1/3. In Q(i), H=[[1,1],[1,-1]] and A=[[1,1],[i,-i]] satisfy H^†H=A^†A=2I and every entry of H^†A has squared modulus 2, so each Q_r is unitary and every entry of Q_r^†Q_s, r≠s, has squared modulus 1/2. Therefore U_r^†U_r=I6, and every entry of U_r^†U_s=(Q_r^†Q_s)⊗(R_r^†R_s) has squared modulus (1/2)*(1/3)=1/6. The columns of U0,U1,U2 are three pairwise mutually unbiased orthonormal bases of C^6. This does not bound a fourth basis and is not a claim that MUB(6)=3 or MUB(6)<=3.

Computation: python -c with fractions only, exit 0. Elements a+bω with ω^2=-1-ω: 1+ω+ω^2=0; |1+2ω|^2=3; |2+ω^2|^2=3; all 9 sums ∑_a ω^{a^2+a(l-j)} have squared modulus 3; ∑_a ω^{ad} is 3 or 0 as d≡0 or not. Gaussian integers: H^†H=A^†A=2I and all four entries of H^†A have squared modulus 2, so the normalized qubit cross entries have squared modulus (1/4)*2=1/2. Product identity (1/2)*(1/3)=1/6. Rust was not executed; only the written factors were used.

Files read:
- C:/Users/a343o/Downloads/grok_mub.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/theorem_mub6_lower_bound_kronecker_construction.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/five_derivations_20261015/verify_symbolic.py
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/five_derivations_20261015/test_symbolic.py
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/five_derivations_20261015/derivations.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/research/prompt05_campaign_checks.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/sciences/physics/quantum_physics/mub/native/mub6_prompt05_campaign_checks.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/number_theory/cyclotomic.rs

Blocked: None inside this existence region. A fourth basis is outside the region and is not a missing step.

Verdict:

independent: true

region_closed: true

cites_external_no_four: false

eta_accepted: exact

Evidence: Read verify_symbolic.py three_bases (lines 170-180), theorem_mub6_lower_bound_kronecker_construction.md, derivations.md §5, and mub6_prompt05_campaign_checks.rs product_triple (lines 100-109) plus Cyc24::zeta3=zeta24^8 and Cyc24::i=zeta24^6. The Python and theorem matrices are U0=I6, U1=(H⊗F)/√6, U2=(A⊗diag(1,ω,ω)F)/√6 with ω=(-1+i√3)/2, H=[[1,1],[1,-1]], A=[[1,1],[i,-i]], F_jk=ω^{jk}. Rust stores the same second and third bases without the √6 factor: F2⊗F3 and diag(1,i)F2⊗diag(1,ω,ω)F3. One python -c using fractions.Fraction in Q(i,√3) exited 0: 1+ω+ω^2=0, |ω|^2=1, |1+2ω|^2=3, |2+ω^2|^2=3, all 9 sums ∑_a ω^{a^2+a(l-j)} have squared modulus 3, ∑_a ω^{ad} is 3 or 0, H†H=A†A=2I, all four H†A entries have squared modulus 2, F†F=(DF)†(DF)=3I, and the full 6×6 products satisfy M1†M1=M2†M2=6I, every entry of M1 and M2 has squared modulus 1, and every entry of M1†M2 has squared modulus 6. Thus normalized squared overlaps are 1/6 and 6/36=1/6. Those files do not invoke Cárdenes–Wuttig–Tindall or 2^(-2^700) for this existence check.

Refutation: No refutation inside the stated region. The three written bases are orthonormal and pairwise mutually unbiased on all 36 within-basis Gram entries of each basis and all 36 cross entries of each pair, with exact squared overlap 1/6, recomputed entrywise rather than sampled. The unnormalized Rust factors match the same rays. A fourth basis is outside this existence region and is not a missing step. The check does not show MUB(6)=3, MUB(6)<=3, or seven bases. Repo receipts and comments that refuse those global statements were not used as authority.

### Fourier-family quantitative four bases (fourier)

Role: obstruction

Region: Four orthonormal bases in U(6)^4 with at least one transition monomial, or entrywise within plus or minus 1/1000 of some Fourier-Dita matrix F^T(a,b). Target deviation from 1/6 is greater than 1/1000000 on some overlap. Anchor: code/rust/math/mub_n6_cover/src/dita_torus_global.rs with eps_cert = 3/2000 and eps_target = 1/1000. The collar identity to recompute is (3/2000)^2 - 2*(1/1000)^2 = 1/4000000. This region is not all of U(6)^4.

Survey status: partial

Artifact: C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/dita_torus_global.rs

Bound: none

Opened dita_torus_global.rs: its stated claim is exact QuartetBipartiteCliqueExclusion on [-1/12,0]x[0,1/6] plus an L^inf collar, not a quantitative gap. Constants are eps_cert=3/2000 and eps_target=1/1000; the code checks eps_cert^2>2*eps_target^2. Those rationals give (3/2000)^2-2*(1/1000)^2=1/4000000, but the file does not state that difference as an overlap deviation from 1/6. whole_domain_search_and_replay is ignored. fm/lean/MUB/dita_torus_global_cover.json has domain that rectangle and min_margin 15/549755813888; MUBN6Full.md calls the 5D ray tree not kernel-replayed, and atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper.md still marks the whole-domain certificate OPEN. That leaf margin is not a stated |p-1/6|>1/1000000 bound. ReflectedSlices.lean is one tile, a [0,1/64]^5 corner against one column, and a conditional exact non-extension. DitaTorus.six_seed_neighborhood_gap is six seeds and one flat vector with band 1/40000. None is the full region: four orthonormal bases, a monomial transition or entrywise ±1/1000 of some F^T(a,b), and some squared overlap more than 1/1000000 from 1/6. The collar check and dita_fourier_tile.json are not that theorem.

Derivation:

closed flag from the deriver (not authoritative): false

eta: none

The region is every orthonormal quartet in U(6)^4 with at least one monomial transition, or at least one transition entrywise within 1/1000 of some Fourier–Diţă matrix F^T(a,b), for which some squared overlap must miss 1/6 by more than 1/1000000. It is not all of U(6)^4, and no opened file proves that statement. Recomputed: (3/2000)^2-2*(1/1000)^2=1/4000000. dita_torus_global.rs check_collar_transport_terms and dita_witness.rs collar_slack, and FourierQuantitativeFourBases.stage0_collar_slack, use that only to compare collar radii (also 3/2000>1/1000). The slack is smaller than 1/1000000 and is not ||⟨u,v⟩|^2-1/6|. FourierQuantitativeFourBases.quantitative_four_bases assumes a pre-audited gap above 1/40000 and transports it by equality; concrete_selector_gap is only |1-1/6|=5/6; model_entry_exceeds_eps is the midpoint error |(4899/12000)^2-1/6|, whereas an exact unit-modulus Fourier entry has squared modulus 1/6. dita_witness.rs representative_quadruple is identity, a rational F^T(0,0) model, a swap, and a second identity, and the selector returns the identity/swap pair. That is one sample. DitaTorus.six_seed_neighborhood_gap, with Seeds.lean listing f0_8, f8_0, f16_16, f0_16, f8_8, f16_0, excludes the band |p-1/6|≤1/40000 for one flat vector against twelve columns in a 1/1000 neighborhood of those six seeds. DESIGN.md §2 says this is not the continuous pair torus and not four orthonormal bases. ReflectedSlices.slice_collar_excludes_corner_box shows only that column 1 is not exactly overlap 1/6 on the tile [-7/128,-5/96]×[11/96,15/128] inside [-7/128,-5/96]×[11/96,23/192], collar 3/2000, for phases in [0,1/64]^5. slice_collar_no_four_mub_of_ray_cover assumes an external CertifiedRay and checkBipartite6Clique. MUBN6Full.md says the 5D ray tree is not kernel-replayed. dit
[truncated]

Computation: stdlib fractions: (3/2000)^2-2*(1/1000)^2=1/4000000, true. 1/40000=25/1000000>1/1000000, true. |1-1/6|=5/6>1/1000000 and |0-1/6|=1/6>1/1000000, true. |(4899/12000)^2-1/6|>1/1000000, true. 3/2000>1/1000, true. 15/549755813888>1/1000000, false.

Files read:
- C:/Users/a343o/Downloads/grok_mub.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/dita_torus_global.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/dita_witness.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/cover_tree.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/DESIGN.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/FourierQuantitativeFourBases.lean
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/MUBN6Full.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/ReflectedSlices.lean
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/Math/DitaTorus.lean
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/Math/DitaTorus/Seeds.lean
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/dita_torus_lean_slice.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper.md

Blocked: Missing step: for every orthonormal quartet in U(6)^4 with some transition monomial or entrywise within 1/1000 of some F^T(a,b), exhibit some squared overlap more than 1/1000000 from 1/6. The collar slack, the conditional 1/40000 transport, the six-seed flat-vector band, the one-tile exact corner exclusion, and the unreplayed rectangle JSON do not do that. Citing Cárdenes Wuttig–Tindall, or eta=2^(-2^700), does not close this slice.

Verdict:

independent: false

region_closed: false

cites_external_no_four: false

eta_accepted: none

Evidence: fractions: (3/2000)^2-2*(1/1000)^2=1/4000000 and 1/4000000<1/1000000; 3/2000>1/1000; 1/40000=25/1000000>1/1000000; |1-1/6|=5/6; |0-1/6|=1/6; |(4899/12000)^2-1/6|=67/48000000>1/1000000. dita_torus_global.rs sets eps_cert=3/2000 and eps_target=1/1000; check_collar_transport_terms only compares those radii on the rectangle [-1/12,0]x[0,1/6]; whole_domain_search_and_replay is #[ignore]. cover_tree.rs says CoverReceipt margins are declarations and ray-cover completeness needs a separate replay. dita_witness.rs collar_slack is 1/4000000; representative_quadruple is identity, a rational F^T(0,0) midpoint, swap01, and a second identity; the test expects selector (0,2,0,1). FourierQuantitativeFourBases.stage0_collar_slack is the radius identity; quantitative_four_bases assumes 1/40000<flattened; concrete_selector_gap is |1-1/6|; model_entry_exceeds_eps is the midpoint square. phase_flatten_normSq preserves normSq. DitaTorus.six_seed_neighborhood_gap and Seeds.Neighborhood exclude |p-1/6|<=1/40000 for one flat vector against twelve columns near six seeds; DESIGN.md §2 says that is not the continuous pair torus. ReflectedSlices.slice_collar_excludes_corner_box only shows column 1 is not exactly 1/6 on phases in [0,1/64]^5 inside one tile; slice_collar_no_four_mub_of_ray_cover assumes CertifiedRay and checkBipartite6Clique. Read margins 1/1073741824 and 21/2147483648 are not >1/1000000. MUBN6Full.md reports global min_margin 15/549755813888, also not >1/1000000, and says the 5D ray tree is not kernel-replayed. paper.md marks the whole-domain certificate OPEN. No Cardenes/Wuttig citation or 2^(-2^700) occurs in FourierQuantitativeFourBases.lean or mub_n6_cover/src.

Refutation: The obstruction is not established on every orthonormal quartet in U(6)^4 with a monomial transition or a transition entrywise within 1/1000 of some F^T(a,b). The recomputed collar slack compares radii and is smaller than 1/1000000; it is not a squared-overlap gap. quantitative_four_bases only transports an assumed gap above 1/40000. The deviations 5/6 and 67/48000000 are one identity/swap sample and one rational midpoint; an exact unit-modulus Fourier entry has squared modulus 1/6, and phase flattening preserves normSq. The six-seed band, the one-tile corner exclusion, and the ignored or unreplayed rectangle do not range over that whole region. The region is not all of U(6)^4. No positive eta is accepted.

### Tao S6 collar and five strict seeds (tao)

Role: obstruction

Region: The Krawczyk almost-Hadamard ball around Tao's S6, plus perturbed exclusion of the five strict seeds named by the spec as 1912, 1923, 2206, 2312, and 2343, on arbitrary four bases, with no binary64 Stage C import. A seed number that belongs to a different object is not this seed. Search before using the identifiers.

Survey status: open

Artifact: C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/DESIGN.md

Bound: none

The spec IDs 1912, 1923, 2206, 2312, and 2343 match CWT atlas ball rows in atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/balls.tsv. They are not TFQ-2206, TFQ-2312, hash fragments, or the minimum-transition IDs 1035, 1217, 1622, and 2705. Rows 1912 and 1923 are whole-ball native (one native leaf, scope all, CLOSED). Rows 2206, 2312, and 2343 are subdivision trees (166, 16, and 136 normal-form leaves, scope all, CLOSED). balls.tsv stores no coordinates, radii, or enclosures. The only local execution is the seed-2312 replay of the authors' verifier on 16 leaves; halving one leaf radius reopened that tree. That is one of 402 trees, not an exclusion of arbitrary four bases, not the other four IDs, and not a zero-float replacement for upstream Stage C. No file states a Krawczyk almost-Hadamard ball around Tao S6. DESIGN.md only proposes zero-float Krawczyk isolation of T6 and says the full-domain exclusions remain open. fm/lean/MUB/MUBN6Full.md says Tao T6 isolation and the 4D strict-seed cover remain future work. Exact Tao CHM checks, the 800-corner R census, and the 64-box (I6, F6, S6) reflection are different smaller objects; that seed triple fails pairwise mutual unbiasedness and the module mints no authority. No explicit bound for this region is stated.

Derivation:

closed flag from the deriver (not authoritative): false

eta: none

The region needs a Krawczyk almost-Hadamard ball around Tao S6 and a perturbed exclusion of spec seeds 1912, 1923, 2206, 2312, and 2343 on arbitrary four bases, with no binary64 Stage C import. Those integers are the ball column in atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/balls.tsv (header plus IDs 0..2774). They are not the minimum-transition IDs 1035, 1217, 1622, and 2705 in seed-summary.json, and not TFQ-2206 or TFQ-2312. Opened rows, scope all and verdict CLOSED: 1912 and 1923 have one native leaf and zero normal-form leaves; 2206, 2312, and 2343 have 166, 16, and 136 normal-form leaves. The columns are counts, depth, hours, byte size, and a SHA-256. They store no centers, radii, or enclosures. DESIGN.md says those data sit in an external release, proposes zero-float Krawczyk isolation of T6, and states that the full-domain exclusions remain open. MUBN6Full.md says Tao T6 isolation and the 4D strict-seed cover remain future work. cover_tree.rs only names a KrawczykContraction tag. hadamard.rs checks that Tao T6 is an exact Hadamard and that its 400-corner census is 40 zeros and 360 entries equal to 243; that census is not an almost-Hadamard ball and not a four-basis exclusion. The only local seed run is b2312-replay.json: the authors' verifier reports CLOSED on 16 leaves for ball 2312, and the recorded radius hex exponent -4 to -5 reopens the tree as OPEN. 1_README.md calls this one of 402 trees and says a global quartet conclusion still needs the other balls, atlas coverage, and the Fourier and Tao cases. 3_paper.md says certificate bounds are recomputed in Arb or exact arithmetic except for the margined binary64 tests of Stage C (margin 10^{-7}). That replay is not a zero-float Stage-C-free exclusion of 1912, 1923, 2206, or 2343, and it is not
[truncated]

Computation: No stdlib fractions check was run. No opened file states an explicit rational radius, isolation margin, or overlap gap for a Krawczyk ball around Tao S6 or for a perturbed four-basis exclusion of these five seeds. The leaf counts 1, 1, 166, 16, and 136 are index fields, not an enclosure.

Files read:
- C:/Users/a343o/Downloads/grok_mub.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/DESIGN.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/cover_tree.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/hadamard.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/MUBN6Full.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/KernelReflectionTaoHaagerup.lean
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/1_README.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/balls.tsv
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/seed-summary.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/b2312-replay.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/5_dissection.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/3_paper.md

Blocked: Missing step: a zero-float Krawczyk enclosure of a positive-radius almost-Hadamard neighborhood of Tao S6, plus a perturbed exclusion of atlas seeds 1912, 1923, 2206, 2312, and 2343 on arbitrary four bases, derived without binary64 Stage C. The opened balls.tsv rows and the seed-2312 author-verifier receipt supply neither coordinates and radii nor that exclusion. Citation recorded and not used: grok_mub.md boxes eta = 2^(-2^700) as a corollary of Cárdenes Wuttig–Tindall, Theorem 3, and Jeronimo–Perrucci–Tsigaridas, Theorem 1. That citation does not independently derive this region.

Verdict:

independent: false

region_closed: false

cites_external_no_four: false

eta_accepted: none

Evidence: Read balls.tsv header and rows 0..2774. Balls 1912 and 1923 are CLOSED, scope all, native_leaves 1, normal_form_leaves 0, certificate_bytes 0. Balls 2206, 2312, and 2343 are CLOSED, scope all, with normal_form_leaves 166, 16, and 136. Columns are counts, depth, hours, bytes, and SHA-256; no centers or radii. They are not minimum-transition rows 1035, 1217, 1622, and 2705, and not TFQ-2206 or TFQ-2312. DESIGN.md says coordinates, ellipsoids, radii, and enclosures are external, proposes zero-float Krawczyk isolation of T6, and leaves full-domain exclusions open. MUBN6Full.md lists Tao T6 isolation and the 4D strict-seed cover as future work. cover_tree.rs accepts KrawczykContraction when a residual summary is nonempty. hadamard.rs checks exact T6 Hadamard defects and a 400-corner census of 40 zeros and 360 entries equal to 243, not a neighborhood. b2312-replay.json records an author verifier CLOSED on 16 leaves for ball 2312 and OPEN after one radius hex exponent changes from -4 to -5. 1_README.md calls that one of 402 trees. 3_paper.md section 3g recomputes bounds in Arb or exact arithmetic except margined binary64 Stage C, margin 10^{-7}. KernelReflectionTaoHaagerup.lean is a 64-box complex for the triple (I6, F6, S6), says it is not the full 5-torus, and states AuthorityEffect None. No opened file gives a rational Krawczyk radius or a Stage-C-free four-basis exclusion of these five balls. No fractions identity was present to recompute.

Refutation: The region requires a positive-radius zero-float Krawczyk almost-Hadamard neighborhood of Tao S6 and a perturbed exclusion of atlas balls 1912, 1923, 2206, 2312, and 2343 on arbitrary four bases, with no binary64 Stage C import. The opened index rows and the seed-2312 receipt store neither coordinates and radii nor that exclusion. A pointwise Hadamard check, a corner census, a witness-tag name, a 64-box complex marked AuthorityEffect None, and one author-verifier tree among 402 trees do not cover the region. The 2312 control reopens its tree, and the transcribed certifier still excepts Stage C binary64 tests. Cardenes Wuttig-Tindall Theorem 3 and the corollary eta = 2^(-2^700) were not used as a derivation; that citation does not supply this enclosure. No explicit positive gap is accepted.

### Non-Fourier almost-Hadamard quartet cover (cover)

Role: obstruction

Region: The non-Tao, non-Fourier seed geometry in the spec: 2775 centers plus boundary caps, or a coarser 6-edge quartet-routed cover, in zero-float arithmetic, inside a plus 240 epsilon-star almost-unitarity tube. Closing this slice globally means Q(epsilon-star) is empty on all of U(6)^4. A cover of a proper subset is not that claim.

Survey status: open

Artifact: C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/5_dissection.md

Bound: none

Opened the 2,775-seed review and the zero-float cover status. 5_dissection.md audits reported seed IDs 0..2774 (2,373 whole-ball, 402 trees; restricted scopes 1035, 1217, 1622, 2705) and states that ID, digest, and scope checks do not run the interval inequalities, and that the global enclosures and leaf verifications remain external inputs. balls.tsv and seed-summary.json are that index; DESIGN.md says they carry no centers, ellipsoid matrices, or radii, and that full-domain exclusions remain open. The b2312-replay.json receipt is one external Arb/flint 16-leaf tree, not a zero-float cover of U(6)^4. MUBN6Full.md leaves the 4D strict-seed cover as future work. No opened file states a 6-edge quartet-routed cover, a +240 epsilon-star almost-unitarity tube, or that Q(epsilon-star) is empty on all of U(6)^4. The transcribed Cardenes Wuttig-Tindall text and the Fourier-collar or Tao-ball files are not this region.

Derivation:

closed flag from the deriver (not authoritative): false

eta: none

Closing this obstruction requires a zero-float certificate that the 2,775 non-Tao, non-Fourier centers plus boundary caps, or a coarser 6-edge quartet-routed cover, makes Q(ε*) empty on every point of a +240 ε* almost-unitarity tube in U(6)^4. A cover of a proper subset is not that claim. balls.tsv is an index (header plus reported IDs 0..2774). seed-summary.json records balls=2775, closed=2775, whole_ball_native=2373, trees=402, and minimum_transition IDs 1035, 1217, 1622, 2705. 8_checks.py and 5_dissection.md audit those IDs, the CLOSED flags, the four restricted scopes, digest shape, and the 2373/402 split, and both say that this bookkeeping does not run the interval inequalities. DESIGN.md §4 states the schema gap: no centers θ^(j), no ellipsoid matrices, no radii, and no enclosures. The 117,391 boundary caps are named only as an external count. 2_dag.json CT-atlas says the numerical certificates were not replayed; CT-four marks both quartet routes as external proofs. b2312-replay.json is one Arb/python-flint 16-leaf receipt for ball 2312 (scope all; original CLOSED; halved-radius control OPEN). 1_README.md says that is one of 402 trees and that a global quartet conclusion still needs the other balls, atlas coverage, and the Fourier and Tao cases. A content search of balls.tsv finds the spec’s five Tao-list IDs 1912, 1923, 2206, 2312, and 2343 as ordinary rows inside the same 2,775-row index, not as this slice’s cover. DESIGN.md §1 says the full-domain exclusions remain open and lists the 4D strict-seed cover as proposed Slice 3. MUBN6Full.md leaves that 4D strict-seed cover as future work; its checked objects are Fourier–Diţă slices, outside this region. cover_tree.rs accepts StrictSeedNegativeR on a nonempty ResidualBound summary and does not recompute a 4D enclos
[truncated]

Computation: No fractions-module identity was run. No opened rational identity equates a positive gap with emptiness of Q(ε*) on U(6)^4. The local arithmetic is index bookkeeping only: 2373 whole-ball rows plus 402 tree rows, and the four restricted IDs, which 8_checks.py checks without evaluating interval inequalities. The b2312 radii are hexadecimal floating literals (original 0x1.47ae147ae148cp-4 and the halved control), not a rational tube certificate.

Files read:
- C:/Users/a343o/Downloads/grok_mub.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/5_dissection.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/1_README.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/seed-summary.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/balls.tsv
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/evidence/b2312-replay.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/8_checks.py
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/2_dag.json
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/experiments/product_paper_ripper/mub6_classification/cardenes_wuttig_tindall/3_paper.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/DESIGN.md
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/code/rust/math/mub_n6_cover/src/cover_tree.rs
- C:/Users/a343o/.grok/worktrees/repos-omega-codex/grokmub/fm/lean/MUB/MUBN6Full.md

Blocked: Missing step: a zero-float enclosure with centers, radii, and boundary-cap handoffs, or an explicit 6-edge quartet-routed cover, proving Q(ε*) empty on the whole +240 ε* almost-unitarity tube in U(6)^4. Local files stop at an ID/digest index; the interval inequalities, the 117,391 caps, and the tube are not in the repo. Citing Cárdenes Wuttig–Tindall (arXiv:2611.06917v1, transcribed in 3_paper.md, including the 2,775-ball and 117,391-cap sentence) or the spec corollary η=2^(-2^700) does not close this slice.

Verdict:

independent: false

region_closed: false

cites_external_no_four: false

eta_accepted: none

Evidence: Inspected balls.tsv: header plus ball 0, and the last row is ball 2774 CLOSED; rows 1035, 1217, 1622, and 2705 are CLOSED with scope minimum-transition; rows 1912, 1923, 2206, 2312, and 2343 are ordinary CLOSED rows in the same index (2312 digest 51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc). seed-summary.json records balls=2775, closed=2775, whole_ball_native.balls=2373, trees.balls=402, and those four minimum_transition IDs. 8_checks.py topology_rows checks the ID range, CLOSED flags, those scopes, 64-hex digests, and the 402/2373 split from certificate_bytes>0; it does not load centers, radii, or interval inequalities. 5_dissection.md says checking ID, digest, and scope does not execute those inequalities. DESIGN.md §4 records no centers, ellipsoid matrices, radii, or enclosures, and names 117,391 caps only as an external count. 2_dag.json CT-atlas says the numerical certificates were not replayed; CT-four marks both quartet routes as external proofs. b2312-replay.json is one 16-node Arb/python-flint receipt: original CLOSED, scope all; halved-radius control OPEN, with hex radii 0x1.47ae147ae148cp-4 and 0x1.47ae147ae148cp-5. 1_README.md says that is one of 402 trees and that a global quartet conclusion still needs the other balls, atlas coverage, and the Fourier and Tao cases. cover_tree.rs accepts StrictSeedNegativeR on a nonempty ResidualBound summary and does not recompute a 4D enclosure or a boundary-cap handoff. DESIGN.md §1 leaves full-domain exclusions open and lists the 4D strict-seed cover as proposed Slice 3. MUBN6Full.md leaves that cover as future work; its checked objects are Fourier–Diţă slices. No opened file in those paths states a 6-edge quartet-routed cover, a +240 ε* tube, or Q(ε*)=∅ on all of U(6)^4. No fractions-module identit
[truncated]

Refutation: Closing this obstruction would require a zero-float enclosure, with centers, radii, and boundary-cap handoffs, or an explicit 6-edge quartet-routed cover, showing Q(ε*) empty on the whole +240 ε* almost-unitarity tube in U(6)^4. A cover of a proper subset is not that claim. The opened records stop at an ID/digest index and one 16-leaf ball. CLOSED flags, a nonempty ResidualBound string, a Fourier–Diţă collar, a two-matrix corner count, and a hexadecimal floating radius are not a rational certificate that the tube is empty. The 117,391 caps are an external count, not stored handoffs. The transcribed Cárdenes Wuttig–Tindall no-four argument and a corollary η=2^(-2^700) were not used as a derivation: the local DAG marks the quartet routes external and unreplayed, and the design text leaves the 4D strict-seed cover open. No positive gap was accepted.

## Complement

The three obstruction regions cover every 4-tuple only if the complement skeptic accepted a partition it inspected.

covers_all: false

Partition: Not a partition of ordered orthonormal 4-tuples in U(6)^4. Fourier is only quartets with a monomial transition or a transition entrywise within ±1/1000 of some F^T(a,b); that text says the region is not all of U(6)^4. Tao is a Krawczyk almost-Hadamard ball around Tao S6 plus perturbations of seeds 1912, 1923, 2206, 2312, and 2343, not the complement of Fourier. Cover is the non-Tao non-Fourier 2775-center seed geometry plus boundary caps, or a coarser 6-edge quartet-routed cover, inside a +240 ε* almost-unitarity tube; its text says a cover of a proper subset is not a claim on all of U(6)^4. DESIGN.md §1 lists these as proposed Spine B slices whose full-domain exclusions remain open. No opened file proves the union equals every ordered 4-tuple.

Gap: Uncovered set: ordered 4-tuples (B1,B2,B3,B4) of orthonormal bases of C^6 such that no pairwise transition is a monomial unitary and none is entrywise within ±1/1000 of any Fourier–Diţă matrix F^T(a,b); the tuple lies outside the Tao S6 almost-Hadamard ball and outside perturbations of seeds 1912, 1923, 2206, 2312, and 2343; and the tuple is not shown to lie in the 2775 centers, their boundary caps, or a 6-edge quartet-routed cover of the whole +240 ε* tube. DESIGN.md keeps full-domain exclusions open and limits Slice 3 to {R(θ)>0}⊂[0,1]^4. MUBN6Full.md leaves Tao isolation and the 4D strict-seed cover as future work. A Fourier tile, a seed ball, or three existing mutually unbiased bases does not remove this complement.

Evidence: Opened code/rust/math/mub_n6_cover/DESIGN.md lines 19–33 and 90–99: Spine B’s three slices are proposed targets; the file states that the full-domain exclusions remain open. Slice 1 is the Fourier–Diţă 2-torus plus collar, Slice 2 is an F6 ball and Tao T6 isolation, and Slice 3 is a 4D strict-seed cover of {R(θ)>0}⊂[0,1]^4. balls.tsv is an ID index with no centers, ellipsoid matrices, radii, or enclosures. Opened fm/lean/MUB/MUBN6Full.md lines 46–50: kernel-checked objects are Attainable 3 and local Fourier slices; it states that global N(6)=3 stays open and that Slices 2–3 remain future work. Opened cover_tree.rs lines 391–398: PartitionAndSuppliedWitnessData partitions a supplied domain, and ray-cover completeness needs a separate replay. No opened file proves every ordered orthonormal 4-tuple falls in one of the three regions.

## Ledger

Accepted ids: 
- triple

Rejected ids: 
- fourier
- tao
- cover
- complement

global_closed is true only when the spec read succeeded, the triple skeptic accepted an inspected construction, each obstruction skeptic accepted an explicit positive eta on that slice's whole region without using the external no-four theorem as the proof, and the complement skeptic accepted an inspected partition of all 4-tuples.
