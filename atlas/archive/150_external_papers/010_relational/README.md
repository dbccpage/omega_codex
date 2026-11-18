# Relational physics paper library

Reference copies for research, not part of the Omega build and not an endorsement of their claims. This repository is private; the PDFs are the authors' arXiv versions and remain under their original arXiv licences, so do not make this folder public without checking each licence.

Fetched 2026-11-10 from export.arxiv.org (latest arXiv version at that date). The Rovelli list comes from the INSPIRE-HEP author record `Carlo.Rovelli.1`. SHA-256 hashes of every PDF are in `SHA256SUMS.txt`.

| Folder | Contents |
|---|---|
| `barbour_mit_qm/` | Barbour–Smolin 1992, Lohmiller–Slotine (journal version, Proc. R. Soc. A 482:20250413, CC-BY, supplied by Jeremy; and arXiv 2405.06328), Vattay's two comments, the authors' reply and their nonlinear-potential follow-up (7 PDFs) |
| `rovelli/` | All 244 Carlo Rovelli papers that have an arXiv copy, out of 318 on INSPIRE. `rovelli/INDEX.md` lists every paper, plus links for the 74 that are not on arXiv |
| `landmarks/` | 23 landmark relational-physics papers, ranked below |

## Could not fetch (download in your own browser)

| Paper | Why | Link |
|---|---|---|
| Page & Wootters, *Evolution without evolution*, Phys. Rev. D 27, 2885 (1983) | Not on arXiv (APS paywall) | https://doi.org/10.1103/PhysRevD.27.2885 |
| Barbour & Bertotti, *Mach's principle and the structure of dynamical theories*, Proc. R. Soc. A 382, 295 (1982) | Not on arXiv; Royal Society blocks automation | https://doi.org/10.1098/rspa.1982.0102 |
| Rovelli, *Quantum reference systems*, Class. Quantum Grav. 8, 317 (1991) | Not on arXiv | https://doi.org/10.1088/0264-9381/8/2/012 |
| Rovelli, *What is observable in classical and quantum gravity?*, CQG 8, 297 (1991) | Not on arXiv | https://doi.org/10.1088/0264-9381/8/2/011 |
| Rovelli, *Quantum mechanics without time: a model*, PRD 42, 2638 (1990) | Not on arXiv | https://doi.org/10.1103/PhysRevD.42.2638 |
| The other 68 non-arXiv Rovelli items | Mostly 1980s journal papers, proceedings, chapters | `rovelli/INDEX.md`, second table |

## Landmarks, ranked for omega_codex

Ranking criterion: how directly the paper bears on omega_codex's questions (observer projections, what survives a quotient, witnessing, finite relational structure).

1. **Rovelli, Relational quantum mechanics (quant-ph/9609002)** — in `rovelli/`. The base text: states are relative to an observer, which is the same move as Omega Codex's observer projections.
2. **Giacomini, Castro-Ruiz & Brukner, QM and covariance in quantum reference frames (1712.07207)**. Makes "change of observer" an explicit unitary map between frames, a concrete target for a projection/commuting-diagram statement.
3. **Höhn, Smith & Lock, Trinity of relational quantum dynamics (1912.00033)**. Proves Page–Wootters, Dirac-quantised relational observables and the reduced picture equivalent under stated conditions. That is exactly the kind of "when is a correspondence an equivalence" theorem the three-witness thread is after.
4. **Giovannetti, Lloyd & Maccone, Quantum time (1504.04215)**. A modern, finite-dimensional-friendly version of Page–Wootters (original 1983 paper is link-only above).
5. **Attard, François, Lazzarini & Masson, Dressing field method (1702.02753)**. Gauge reduction by building invariant (010_relational) variables instead of fixing a gauge. The closest continuum analogue of quotienting by `d_0` in the cochain calculus.
6. **Dittrich, Partial and complete observables (gr-qc/0411013)** with Rovelli's *Partial observables* (gr-qc/0110035, in `rovelli/`). The standard construction of gauge-invariant relational observables. It underlies items 3 and 5.
7. **Bartlett, Rudolph & Spekkens, Reference frames, superselection rules and quantum information (quant-ph/0610030)**. Shows what information is lost when you lack a shared reference frame, so it is a direct precedent for the non-identification lemma.
8. **Smolin, QM and the principle of maximal variety (1506.02938)**. Smolin's later development of Barbour–Smolin variety into a proposed derivation of QM. Needed to judge whether "variety" claims in the three-witness thread are Smolin's or ours.
9. **Barbour, Shape dynamics: an introduction (1105.0183)**, **Gomes, Gryb & Koslowski (1010.2481)**, **Barbour, Koslowski & Mercati, gravitational arrow of time (1409.0917)**, **Barbour, Definition of Mach's principle (1007.3368)**. Best-matching as a quotient by similarity transformations, the relational-configuration-space side of Barbour.
10. **Donnelly & Giddings, Diffeomorphism-invariant observables (1507.07921)**. Gravitational dressing; the non-local algebra is the price of relationality, which is a useful no-go-style comparison.
11. **Smolin, The case for background independence (hep-th/0507235)**, **Precedence and freedom (1205.3707)**, **Cortês & Smolin, Universe as a process of unique events (1307.6167)**, **Temporal naturalism (1310.8539)**. Smolin's relational/causal-set programme; the energetic causal set papers are finite and combinatorial.
12. **Isham, Problem of time (gr-qc/9210011)**, **Anderson, Problem of time (1009.2157)**. Reference reviews for when "time" is an imported structure in the assumptions ledger.
13. **Hardy, Five reasonable axioms (quant-ph/0101012)**, **Chiribella, D'Ariano & Perinotti, Informational derivation (1011.6451)**, **Höhn, Toolbox for reconstructing QT (1412.8323)**, **Spekkens, Toy theory (quant-ph/0401052)**, **Mermin, Ithaca interpretation (quant-ph/9801057)**. Reconstruction-of-QM papers. They show what finite operational axioms do and do not buy, which is relevant for not over-claiming a physical action.

Not fetched but worth adding later: Connes–Rovelli thermal time (gr-qc/9406019, already in `rovelli/`), Kuchař 1992 *Time and interpretations of quantum gravity* (not on arXiv), and François & Ravera's recent papers on the dressing field method and relationality.
