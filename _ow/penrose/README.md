# Sir Roger Penrose — Conformal Cyclic Cosmology (CCC) Corpus & Provenance Ledger

**AuthorityEffect:** None.

This directory holds reference papers and interview captures concerning Sir Roger Penrose’s Conformal Cyclic Cosmology (CCC) and mathematical analyses of the crossover equations.

> **Epistemic & Claim Boundary:** These external physics papers and interviews motivate precise mathematical questions (such as which relational observables descend through a scale quotient); they **do not** supply an automatic or proved bridge between continuum conformal geometry and the finite Genesis constructions in `omega_codex`. Any formal claim in `omega_codex` stands solely on its declared Lean terms (`holds_on`) and verified DAG records.

---

## 1. Primary CCC Papers & Reproducible Reading Derivatives

Deterministic Markdown reading copies are generated from the preserved `.tex` sources by [`build_clean_reading_copies.py`](build_clean_reading_copies.py) (`python _ow/penrose/build_clean_reading_copies.py`), preserving abstracts, figure diagrams/captions, numbered equations with `#lbl-...` anchors, inline citation markers `[[1]](#ref-1)`, and complete bibliographies.

| Work & Exact Version | Primary Preserved Source(s) | Clean Reading Derivative | Provenance Notes |
|---|---|---|---|
| **Krzysztof A. Meissner & Roger Penrose (2025)** — *"The Physics of Conformal Cyclic Cosmology"*, `arXiv:2503.24263v1 [gr-qc]` (LaTeX header date `17.03.2025`) | [PDF](meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.pdf) · [LaTeX](meissner_penrose_2025_physics_of_ccc_arxiv_2503.24263.tex) | [meissner_penrose_2025_physics_of_ccc.md](meissner_penrose_2025_physics_of_ccc.md) | All 27 `\bibitem` references, abstract, and all 112 numbered equations (`(1)`–`(112)`, plus 3 `\nonumber` display blocks, matching the arXiv PDF) preserved. |
| **Oliver Markwell & Chris Stevens (2023)** — *"Toward fixing a framework for conformal cyclic cosmology"*, *Gen. Relativ. Gravit.* **55**:93 (`DOI: 10.1007/s10714-023-03142-3`, Open Access `CC BY 4.0`; preprint `arXiv:2212.06914`) | [Springer PDF](markwell_stevens_2023_toward_fixing_framework_ccc.pdf) · [arXiv LaTeX](markwell_stevens_2023_toward_fixing_framework_ccc_arxiv_2212.06914.tex) | [markwell_stevens_2023_toward_fixing_framework_ccc.md](markwell_stevens_2023_toward_fixing_framework_ccc.md) | Abstract, Figure 1 crossover diagram, numbered equation/section anchors (`(1)`–`(56d)` in `.tex`; Springer PDF promotes inline $g_{ab}=-\hat{a}\check{a}\tilde{g}_{ab}$ on p. 7 to `(21)`, shifting `(21)`–`(56d)` to `(22)`–`(57d)`), and all 13 published Springer bibliography items preserved. |
| **Daniel An, Krzysztof A. Meissner, Paweł Nurowski & Roger Penrose (2020)** — *"Apparent evidence for Hawking points in the CMB Sky"*, *MNRAS* **495**(3):3403 (`arXiv:1808.01740`) | [PDF](an_meissner_nurowski_penrose_2020_hawking_points_arxiv_1808.01740.pdf) | *(Use PDF)* | Primary PDF retained. |
| **Paul Tod (2015)** — *"The equations of conformal cyclic cosmology"*, *Gen. Relativ. Gravit.* **47**(3):17 (`arXiv:1309.7248`) | [PDF](tod_2015_equations_of_ccc_arxiv_1309.7248.pdf) | *(Use PDF)* | Primary PDF retained. |
| **V. G. Gurzadyan & Roger Penrose (2013)** — *"On CCC-predicted concentric low-variance circles in the CMB sky"*, *Eur. Phys. J. Plus* **128**:22 (`arXiv:1302.5162`) | [PDF](gurzadyan_penrose_2013_concentric_circles_cmb_arxiv_1302.5162.pdf) | *(Use PDF)* | Primary PDF retained. |

---

## 2. Interview Captures, Companion Notes & Verification Status

| Item | File(s) | Provenance Status | Verification & Usage Notes |
|---|---|---|---|
| **Curt Jaimungal (*Theories of Everything*, Nov 2025) — YouTube Caption Track** | [penrose_curt_jaimungal_toe_transcript.md](penrose_curt_jaimungal_toe_transcript.md) | `RAW_CAPTION_CAPTURE` | YouTube English caption track (`00:00`–`01:55:27`), without speaker labels; audio verification is not recorded here. |
| **Curt Jaimungal (*Theories of Everything*, Nov 2025) — Speaker-Labeled Copy** | [penrose_curt_jaimungal_toe_diarized_transcript.md](penrose_curt_jaimungal_toe_diarized_transcript.md) | `UNVERIFIED_SPEAKER_LABELED_TRANSCRIPT` | Unverified speaker-labeled transcript associated with the linked Metacast episode; acquisition and transcription/diarization method is not recorded here, and audio verification is not recorded here. Timestamps and wording differ from the YouTube caption copy (cause not established), with suspected speaker-boundary errors (`[07:11]`, `[43:24]`, `[47:00]`, `[48:37]`–`[49:12]`), a wording/negation difference (`[47:35]` `"she had the foggiest idea"` vs. YouTube `[50:06]` `"she hadn't"`), and suspected spelling variants (`"Dirichet"`). Do not quote unverified turns as verbatim text. |
| **Curt Jaimungal — Substack Companion Post** | Extracted body: [penrose_curt_jaimungal_substack_companion.md](penrose_curt_jaimungal_substack_companion.md)<br>Raw scrape: [raw/penrose_curt_jaimungal_substack_companion_raw_capture.md](raw/penrose_curt_jaimungal_substack_companion_raw_capture.md) | `EXTRACTED_HOST_POST` + `RAW_HTML_CAPTURE` | Mechanically extracted from `<div class="body markup" dir="auto">` in the preserved raw capture (removing Share-button/SVG-anchor widgets, video-player chrome, discussion widgets, and unrelated episode cards, with zero added commentary); reflects the host's announcement and link list, not Penrose's words. |
| **Robyn Williams (ABC Radio National, *The Science Show*, 2016)** | Formatted: [penrose_robyn_williams_abc_science_show_transcript.md](penrose_robyn_williams_abc_science_show_transcript.md)<br>Raw: [penrose_au_radio_interview.md](penrose_au_radio_interview.md) | `FORMATTED_DERIVATIVE` + `RAW_SOURCE_COPY` | Raw copy retained alongside formatted reading copy. |

### Cross-Checked Interview Interval Used for Lesson Context

The only interview passage referenced as conceptual context in `education/4_genesis_primitives/omega_codex_eschaton/` is Penrose's introductory explanation of why conformal geometry (light cones / angles without overall metric scale) enters CCC (`[02:07]`–`[09:00]` in the YouTube caption track; `[02:21]`–`[09:00]` in the Metacast capture). Across both captures, the shared content is:
1. Combining $E = m c^2$ and $E = h \nu$ links rest mass with clock frequency, and hence metric scale.
2. In CCC, rest mass is argued to become irrelevant in two asymptotic regimes (high kinetic energy near the Big Bang; asymptotic behaviour of massless photons and massive particles in the remote future).
3. Dropping the tenth (scale) component of the 4-metric leaves the 9-component null-cone conformal structure across the crossover 3-surface.

Our educational lesson poses its scale-quotient question as **our own mathematical question** inspired by this setup, without attributing unverified wording or claiming a proved physical reduction.
