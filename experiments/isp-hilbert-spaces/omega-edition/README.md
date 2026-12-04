# Which witness survives the projection?

[Read the eight-page edition](paper-with-mub.pdf). It opens with the Omega Codex addendum, followed by Jeremy Carroll's [one-page MUB argument](mub-forced-ray-one-page.pdf) and the five-page [ISP paper by Claude (Anthropic)](../paper.pdf). The accompanying [Lean development](../README.md) belongs to the ISP paper.

For a fixed nonzero starting vector, the first nonzero orbit coefficient for Anthropic's operator can occur at any prescribed depth. For the MUB test, a single region meets every completing basis on three specified seed enclosures. The addendum gives three explicit completions of the standard Fourier pair for which such a region is impossible, even if it can have any shape. The seed 1912 count quoted in the edition refers specifically to the enlarged box in the pinned replay. [MUB evidence and numerical terms](https://github.com/dbccpage/omega_codex/tree/c87014885f19b9dc58bb6dc002e092697d6e3e0a/experiments/mub_derivations/kits/seed-2312-fixed-cap) · [ISP source and attribution](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces)

Run these commands in this directory with Python, SymPy, pypdf and pdfLaTeX. The first recalculates the Fourier overlaps from the six coordinates in exact arithmetic. The second typesets [the addendum](witnesses.tex) and assembles the three documents in reading order.

```sh
python check_fourier.py
python build.py
```
