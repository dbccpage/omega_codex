# December 2026 MUB literature and release check

**AuthorityEffect** `None`

Search window 1 October through 3 December 2026 (America/New_York). Records retrieved 4 December at 04:53–05:00 UTC. The baseline is the [M5 program DAG](../paper/dag/derivations_dag.md). The comparisons below use publication records, source files and release metadata. They record no local execution of a foreign proof.

| Work and edition | What the checked source adds | Program consequence |
| --- | --- | --- |
| Mateo Cárdenes Wuttig and Joseph Tindall, *Using topology to reveal all mutually unbiased bases in dimension six*, [arXiv:2611.06917v1](https://arxiv.org/abs/2611.06917v1), CC BY 4.0 | The submission history still lists only 4 November v1. The earlier *A Complete Classification of Complex Hadamard Matrices of Order Six* still lists [28 August v2](https://arxiv.org/abs/2608.18053v2). | The scoped certificate inputs for NEXT-CT-1 and NEXT-CT-2 still apply. |
| Jinze Yang, *MUB triples in ℂ⁶*, [v0.2.0](https://doi.org/10.5281/zenodo.24026452), [source at 829bd858](https://github.com/OIerYangJZ/mub6-triples-lean/tree/829bd858785d2d36bb0b9033aa3e76ee8e8ed212) | The declaration takes `C : TripleCertificate piece ordering`. It proves classification given coverage, scoped per-piece results and the Tao case. Quartet exclusion also needs Fourier-pair nonextension. The author offered the library upstream in [issue 26](https://github.com/JoeyT1994/NoFourMUBS/issues/26). Its [license file](https://github.com/OIerYangJZ/mub6-triples-lean/blob/829bd858785d2d36bb0b9033aa3e76ee8e8ed212/LICENSE) contains third-party notices. | Compare NEXT-CT-3 terms against this interface. Populating the certificate still requires the analytic coverage and finite replays. |
| Manvir Jaswal, *Triplets of mutually unbiased bases in dimension six*, [paper v1](https://zenodo.org/records/23991331) and [data v1](https://zenodo.org/records/23991125), CC BY 4.0 | Both Zenodo latest-version endpoints returned the same record IDs. The [author’s edition](https://manvirjaswal.github.io/papers/mub-triplets/) retains the Appendix A computational terms. | OPT-J-1 remains a backup. |
| Noah Erlwein, *One equator, three axes*, [v1.5.1](https://zenodo.org/records/24805044), 3 December | The latest record for the [v1.4 manuscript](https://zenodo.org/records/24640236) now includes a self-contained reader ZIP with the v1.3 material for all ten offline checks. The record still leaves an unrestricted quaternionic orthogonal triple open. The deposit declares CC BY 4.0. Consult each bundled software notice for code reuse. | Preserve the pinned local edition for byte reconstruction. The newer kit supplies an independent packaging comparison. |
| OpenAI, *The maximum number of mutually unbiased bases in dimension six*, [Lean scope, commit adc7f124](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/266.md) | The linked family-size theorem gives at most five. | NEXT-W-1 still requires the global reduction and reflected cover. |
| Jinze Yang, Yile Liu, Yangyang Li and Xiu-Hao Deng, [arXiv:2611.19809v1](https://arxiv.org/abs/2611.19809v1) and [arXiv:2611.21188v2](https://arxiv.org/abs/2611.21188v2) | The first paper excludes a complete dimension-six family without Fourier vanishing. The second excludes dimension-ten quartets containing the Fourier pair or three product bases. | Neither supplies a general dimension-six quartet replay. The dimension-ten result applies to those specified inputs. |

## Upstream files and redistribution

The latest release was `tc-verification-2026-11-04`. Its MIT license and the license at the 3 November certificate tag and default-branch HEAD have identical Git blob `a984332e7ffa4561f1fbc2a143abcb1532f91aae`. The earlier tag contains the seed table and summary. The November 4 tag adds the Fourier replay. All three data blobs agree between the latter tag and HEAD. Carry the notice with copies. These checks confirm Section 5 of the attribution register. [License at the verification tag](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/LICENSE) · [Results at HEAD checked](https://github.com/JoeyT1994/NoFourMUBS/tree/827b48379bf52fc0272654afe54f682f7eb77036/TripleClassification/results) · [Releases](https://github.com/JoeyT1994/NoFourMUBS/releases)

| MIT-covered input at ab10f340 | Git blob at both revisions | Local SHA-256 |
| --- | --- | --- |
| balls.tsv | e0f6effa0afecfeb381ce03bf51f7548b6fd5ac4 | 280e0beb1ae927215bb58887992de416a165d97be242d4b0e7940a63801d0757 |
| summary.json | 98d21027768686fa10053bcb7415504789bf15a8 | d0b1e054a6290babe0e212c4b37ffa5bb548fe049f8be1b699a0a5b9465b543e |
| fourier_shell_replay_20261104.json | 4168a118221fde0f78481a77bdc0a24685adb869 | 1becc6559bdfd5c13e7c863e7679af49b95a2721add7402f882d51f741b9b93e |

## Retrieval log

Web queries, verbatim:

```text
"2611.06917" revision erratum dimension six Cárdenes Wuttig Tindall
"Triplets of mutually unbiased bases" Jaswal Zenodo arXiv
"One equator, three axes" Erlwein Zenodo
"mutually unbiased bases" "dimension six" Lean Coq Isabelle Aristotle quartet after:2026-10-01
"Hadamard" "order six" classification erratum after:2026-10-01
quaternionic mutually unbiased bases dimension six dimension ten after:2026-10-01
"mutually unbiased bases" dimension six site:mathoverflow.net OR site:scirate.com OR site:leanprover-community.github.io after:2026-10-01
"mutually unbiased bases" "dimension ten" after:2026-10-01
"No complete set of mutually unbiased bases in C" "without Fourier vanishing" arxiv
Noah Erlwein One equator three axes verification DOI quaternionic Invariant Systems Zenodo December 2026
quaternionic quartet fifth unbiased basis H6 dimension six quaternionic circle December 2026
```

Checked the arXiv submission histories, the Zenodo `/api/records/{id}/versions/latest` responses for 23991331, 23991125 and 24640236, the DataCite DOI metadata, and the GitHub commit, release, license, results-directory and issue endpoints. The search surfaced no published correction to the two classifications or independent unconditional Lean quartet exclusion. This conclusion is bounded by the records and date above.
