# DeepMind Tower Mapping

> Mapping Google DeepMind's research portfolio (as of March 2026) to Lambda Tower compositions.
> Created: 2026-03-14

---

## Sources

- [Google DeepMind Research](https://deepmind.google/research/)
- [Gemini Deep Think: IMO Gold Standard](https://deepmind.google/blog/advanced-version-of-gemini-with-deep-think-officially-achieves-gold-medal-standard-at-the-international-mathematical-olympiad/)
- [AlphaGenome: AI for the Genome (Nature, Jan 2026)](https://deepmind.google/blog/alphagenome-ai-for-better-understanding-the-genome/)
- [AlphaGenome Research Code (GitHub)](https://github.com/google-deepmind/alphagenome_research)
- [AlphaGenome (Nature paper)](https://www.nature.com/articles/s41586-025-10014-0)
- [IsoDDE / "AlphaFold 4" (Nature, Feb 2026)](https://www.nature.com/articles/d41586-026-00365-7)
- [AlphaFold Science Page](https://deepmind.google/science/alphafold/)
- [AlphaFold: Five Years of Impact](https://deepmind.google/blog/alphafold-five-years-of-impact/)
- [AlphaFold2: Attention and Symmetries (PMC)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8329862/)
- [AlphaEvolve: Gemini-powered Algorithm Design](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/)
- [AlphaEvolve (arXiv)](https://arxiv.org/abs/2506.13131)
- [AlphaEvolve Results (GitHub)](https://github.com/google-deepmind/alphaevolve_results)
- [AlphaGeometry2 Code (GitHub)](https://github.com/google-deepmind/alphageometry)
- [AlphaProof (Nature, Nov 2025)](https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/)
- [Genie 3: Interactive World Model](https://deepmind.google/models/genie/)
- [Project Genie Blog](https://blog.google/innovation-and-ai/models-and-research/google-deepmind/project-genie/)
- [Google's 2025 Year in Review: 8 Research Breakthroughs](https://deepmind.google/blog/googles-year-in-review-8-areas-with-research-breakthroughs-in-2025/)
- [OpenFold3: Open-source AlphaFold Alternative](https://www.nature.com/articles/d41586-025-03546-y)
- [Boltz-2: Open-source Binding Affinity](https://www.scientificamerican.com/article/an-alphafold-4-scientists-marvel-at-deepmind-drug-spin-offs-exclusive-new-ai/)

---

## Tower Mapping Table

| DeepMind System | What It Does | Tower Composition | Problem File |
|---|---|---|---|
| AlphaFold 2/3 | Protein structure prediction | `L264 o L050 o L014 o L001_0` | `DM_01.md` |
| AlphaProof | Formal math theorem proving (Lean) | `L071 o L101 o L209 o L247` | `DM_02.md` |
| AlphaGeometry 2 | IMO geometry proofs | `L022 o L025 o L071 o L209` | `DM_03.md` |
| AlphaEvolve | Evolutionary algorithm discovery | `L014 o L041 o L383 o L387` | `DM_04.md` |
| AlphaGenome | DNA sequence to functional prediction | `L050 o L097 o L209 o L347` | `DM_05.md` |
| AlphaProteo | Protein binder design (inverse folding) | `L050 o L014 o L250 o L264` | `DM_06.md` |
| Gemini Deep Think | Parallel chain-of-thought reasoning | `L247 o L101 o L209 o L383` | `DM_07.md` |
| Genie 3 | Interactive world model / simulator | `L201 o L202 o L209 o L049 o L383` | `DM_08.md` |

---

## Key Insight

DeepMind's systems are compositions of the same mathematical primitives the Tower encodes. The Tower doesn't replace the engineering — it proves why the engineering works. The neural networks are approximations of mathematical structures that can be stated in a paragraph.

The recurring composition across DeepMind's portfolio is:

```
L050 (information geometry) o L014 (optimization) o L001_0 (fixed point)
```

This is the same composition that appears in the ML Ascent problems (ML_01 through ML_25). DeepMind discovered it empirically. The Tower encodes it categorically.
