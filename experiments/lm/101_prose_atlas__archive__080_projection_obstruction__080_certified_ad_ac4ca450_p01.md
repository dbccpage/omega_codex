# prose bundle for atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics

Part 1. Unique sources: 21.

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/.zenodo.json`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/.zenodo.json`
- sha256: `18173e910e14ca7e84998e953d482e4a6d3ed4f20eefbf3e6b0788657ebecc0d`
- words: 186

```json
{
  "title": "Certified Adaptive Quantum Dynamics from Projection Residuals",
  "upload_type": "publication",
  "publication_type": "preprint",
  "description": "<p>Reviewed research preprint with a classical conditional actual-defect observable bound, a domain-corrected product retraction differential, and a finite cluster-product numerical prototype. Initial mismatch and the premises for an edge decomposition are explicit. The Python solver samples ideal tangent residuals but does not certify numerical integration, quadrature, or requested tolerance; its status is HEURISTIC_UNCERTIFIED. Six reproducible TFIM/XXZ reference comparisons are provided. Lean sources establish conditional abstract Nat/Int finite-sum inequalities with supplied Holder, contractivity, and residual-domination hypotheses, not continuous-time density-matrix analysis. The stored axiom report is historical; a fresh pinned Lean 4.34.0 build and all 11 selected audit declarations passed on 2026-10-11, retaining that conditional scope. Sampled-bound utilities refuse nonfinite derived estimates; this adds no numerical-certification claim. Text and figures are CC-BY-4.0 (LICENSE); code, notebooks, tooling, and Lean sources are Apache-2.0 (LICENSE-CODE).</p>",
  "creators": [
    {
      "name": "Carroll, Jeremy H.",
      "affiliation": "Independent Researcher"
    },
    {
      "name": "CODA Research Consortium",
      "affiliation": "CODA Project"
    }
  ],
  "access_right": "open",
  "license": "cc-by-4.0",
  "keywords": [
    "quantum-simulation",
    "product-mean-field",
    "projection-obstruction",
    "conditional-error-bounds",
    "cluster-dynamics",
    "lean4",
    "spin-chains"
  ],
  "publication_date": "2026-10-11",
  "version": "1.0.1",
  "language": "eng"
}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/033_certified_adaptive_quantum_dynamics_change_log.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/033_certified_adaptive_quantum_dynamics_change_log.md`
- sha256: `97e3ac273f853bd5b75cf2a213e834c35a05c0e90263822e7cd24d13eae66cd9`
- words: 393

```markdown
# Change log: PO-033

## 2026-10-11: numerical-range review, version 1.0.1

- Prevented intermediate overflow in finite trapezoidal means; unrepresentable
  aggregates, areas and observable estimates raise `NumericalRefusalError`.
- Kept streaming state unchanged on refusal and exposed positive-error/zero-estimate
  violations as infinite ratios. Added nine focused regression cases.
- Replayed the pinned Lean 4.34.0 build and all 11 abstract audit declarations;
  retained their conditional scope and the historical report.
- Clarified the PO-000/PO-034 relationship. No Lyapunov feedback theorem,
  numerical trajectory certificate or operational authorization was added.
- Rebuilt derived paper and release artifacts; the earlier review and numerical
  observations retain their dated scope. No external deposit.

## 2026-10-02: in-place review repair, existing version 1.0.0

- Replaced contradictory certification claims with a conditional actual-defect
  theorem, initial mismatch term, explicit cluster-product decomposition, and
  clear numerical integration/quadrature limits.
- Corrected the retraction derivative's domain and ambient normalization;
  separated polar norm witnesses from best tangent approximation.
- Registered PO033-C6 with an explicit exact-edge lower-bound premise. Removed
  the unsupported global remainder constant and bond-dimension implication.
- Repaired residual timing, full correlated-cluster sensing, merge interval
  accounting, all-edge recomputation, feasible merge selection, synchronous
  cluster updates, periodic two-site counting, time origins, and input checks.
- Replaced the unreproducible benchmark table and broad Pareto/24-fold claims
  with six recorded, parameterized numerical reference comparisons.
- Cleared and repaired the reviewer notebook; added headless code-cell replay.
- Preserved the Lean proof sources, toolchain pin, lockfile, and stored axiom
  report; documented the abstract finite-sum scope and lack of a fresh audit.
- Aligned metadata authors, dates, code license, and package version. Corrected
  primary literature titles/journal coordinates.
- Hardened checksum and ZIP verification against missing payloads, wrong hashes,
  ambiguous paths, duplicates, and stale bytes. Regenerated TeX, PDF, manifests,
  and the existing dated archive. Fresh results are in `review_report.md`.

## 2026-10-01: original package snapshot

The original package supplied the manuscript, Python engine and 41 tests,
notebook, conditional discrete Lean project, build tools, two-tier manifests,
and dated ZIP. The pinned Lean toolchain is v4.34.0.

The 2026-10-02 review reproduced 41 passing tests and 98.17% statement coverage
before repair, but found stale archive/PDF content and correctness gaps outside
those tests. Earlier descriptions of a certified solver, adaptive
acceptance/rejection protocol, full continuous-time mechanization, and verified
Pareto superiority were not established by the supplied artifacts. They are
superseded by the scoped current manuscript and claim ledger. This history does
not assert that a Zenodo publication occurred.


```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/033_certified_adaptive_quantum_dynamics_claim_ledger.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/033_certified_adaptive_quantum_dynamics_claim_ledger.md`
- sha256: `ae52b390c10c568601c96945e09bb0674ae61d488c09d7a93178e63bce2f310a`
- words: 484

```markdown
# Claim ledger: PO-033

Updated 2026-10-11 (1.0.1). IDs PO033-C1 through PO033-C5 are retained; PO033-C6 registers the conditional correlation implication that previously appeared without a ledger entry. The YAML is the machine-readable companion. Test mappings identify regressions and numerical observations, not proofs.

| ID | Defensible statement | Evidence and limits |
|:--|:--|:--|
| PO033-C1 | Actual-defect observable bound under finite CPTP dynamics, with an initial mismatch term | Classical proof in §3.1. The edge version needs the ideal cluster-product decomposition in §3.2. Lean establishes a conditional abstract finite-sum analogue. Sampled quadrature is uncertified. |
| PO033-C2 | Normalized ambient differential is idempotent and marginal preserving | §2.1 establishes the algebraic identities. The normalized tangent image is restricted to trace-zero Hermitian inputs; full rank is needed for a smooth density-manifold interpretation. Ambient scaling is included. |
| PO033-C3 | Thin-SVD polar witness certifies a matrix trace norm | §2.3 and rectangular numerical regressions. Tangent-space annihilation is an additional optimality condition. A concrete regression disproves general best-approximation status for the marginal projector. |
| PO033-C4 | Residual-driven cluster merging is an executable research heuristic with causal cone filtering | Full-factor boundary sensing, time alignment, preserved interval estimates, synchronous cluster updates, and feasible merge selection have regressions. Causal envelope extension (`PO033-C4-LR`) incorporates Lieb–Robinson velocity filtering to prevent acausal cluster fusion and spacelike defect leakage (`test_causal_adaptive_dynamics.py`), consistent with formal no-signalling (`LT-NS` / `NoSignalling.lean`), `LT-U1`, and `LT-A`. The status is `HEURISTIC_UNCERTIFIED`. Neither the code nor conditional Lean tolerance implication ensures the target. |
| PO033-C5 | Continuous rates give the integral's leading coefficient | §3.3 is a classical argument; Lipschitz regularity is needed for an $O(t^2)$ remainder. Lean establishes only Nat one-step identities. Every observable need not attain the coefficient. |
| PO033-C6 | Assumed edge lower bounds imply an extensive total-correlation bound | §3.4 states the common edge bound, matching, and Pinsker premises. No global remainder constant, numerical bond-dimension lower bound, code test, or Lean proof is claimed. |

## Reproduction and provenance

The paths and function names in `claim_ledger.yaml` are checked against the actual source and test definitions by `verify_deposit.py`. Those checks establish association and inventory, not semantic entailment.

`review_observations.json` records six explicitly parameterized TFIM/XXZ reference comparisons and two review counterexamples. `scripts/reproduce_review.py --check` replays them at rtol $10^{-10}$ and atol $10^{-12}$. None is an interval-certified computation or a general performance comparison.

The Lean proof sources, pinned toolchain, lockfile, and stored axiom report were preserved. The stored report remains historical. A fresh pinned Lean 4.34.0 build and all 11 selected axiom reports passed on 2026-10-11, with only propext/Quot.sound or no axioms. Standard logical axioms do not list theorem parameters such as assumed Hölder inequalities and contractivity. See `lean4/README.md`.

## Outstanding work

A certified numerical trajectory needs validated integration, actual-defect control, conservative quadrature, and floating-point enclosures. A general tangent best-approximation method needs an annihilating norm witness. Transfer to arbitrary MPS, CPS, NQS, dissipative solvers, or thermodynamic limits is open.


```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.log`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.log`
- sha256: `83fb40125bedf9441e4e61ae5db3e47c45a71d1a2db6c1b832b3cf5f146e1fb9`
- words: 7295

```text
This is XeTeX, Version 3.141592653-2.6-0.999997 (MiKTeX 25.12) (preloaded format=xelatex 2026.6.9)  11 OCT 2026 00:00
entering extended mode
 restricted \write18 enabled.
 file:line:error style messages enabled.
 %&-line parsing enabled.
**./certified_adaptive_quantum_dynamics.tex
(certified_adaptive_quantum_dynamics.tex
LaTeX2e <2025-11-01>
L3 programming layer <2025-12-24>
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\article.cls
Document Class: article 2025/01/22 v1.4n Standard LaTeX document class
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\size10.clo
File: size10.clo 2025/01/22 v1.4n Standard LaTeX file (size option)
)
\c@part=\count271
\c@section=\count272
\c@subsection=\count273
\c@subsubsection=\count274
\c@paragraph=\count275
\c@subparagraph=\count276
\c@figure=\count277
\c@table=\count278
\abovecaptionskip=\skip49
\belowcaptionskip=\skip50
\bibindent=\dimen148
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/xcolor\xcolor.sty
Package: xcolor 2024/09/29 v3.02 LaTeX color extensions (UK)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/graphics-cfg\color.cfg
File: color.cfg 2016/01/02 v1.6 sample color configuration
)
Package xcolor Info: Driver file: xetex.def on input line 274.
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/graphics-def\xetex.def
File: xetex.def 2025/11/01 v5.0p Graphics/color driver for xetex
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/graphics\mathcolor.lt
x)
Package xcolor Info: Model `cmy' substituted by `cmy0' on input line 1349.
Package xcolor Info: Model `RGB' extended on input line 1365.
Package xcolor Info: Model `HTML' substituted by `rgb' on input line 1367.
Package xcolor Info: Model `Hsb' substituted by `hsb' on input line 1368.
Package xcolor Info: Model `tHsb' substituted by `hsb' on input line 1369.
Package xcolor Info: Model `HSB' substituted by `hsb' on input line 1370.
Package xcolor Info: Model `Gray' substituted by `gray' on input line 1371.
Package xcolor Info: Model `wave' substituted by `hsb' on input line 1372.
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/graphics\dvipsnam.def
File: dvipsnam.def 2016/06/17 v3.0m Driver-dependent file (DPC,SPQR)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/xcolor\svgnam.def
File: svgnam.def 2024/09/29 v3.02 Predefined colors according to SVG 1.1 (UK)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/xcolor\x11nam.def
File: x11nam.def 2024/09/29 v3.02 Predefined colors according to Unix/X11 (UK)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/geometry\geometry.sty
Package: geometry 2026/03/07 v6.0 Page Geometry

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/graphics\keyval.sty
Package: keyval 2022/05/29 v1.15 key=value parser (DPC)
\KV@toks@=\toks17
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/iftex\ifvtex.sty
Package: ifvtex 2019/10/25 v1.7 ifvtex legacy package. Use iftex instead.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/iftex\iftex.sty
Package: iftex 2024/12/12 v1.0g TeX engine tests
))
\Gm@cnth=\count279
\Gm@cntv=\count280
\c@Gm@tempcnt=\count281
\Gm@bindingoffset=\dimen149
\Gm@wd@mp=\dimen150
\Gm@odd@mp=\dimen151
\Gm@even@mp=\dimen152
\Gm@layoutwidth=\dimen153
\Gm@layoutheight=\dimen154
\Gm@layouthoffset=\dimen155
\Gm@layoutvoffset=\dimen156
\Gm@dimlist=\toks18

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/geometry\geometry.cfg))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsmath\amsmath.sty
Package: amsmath 2025/07/09 v2.17z AMS math features
\@mathmargin=\skip51

For additional information on amsmath, use the `?' option.
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsmath\amstext.sty
Package: amstext 2024/11/17 v2.01 AMS text

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsmath\amsgen.sty
File: amsgen.sty 1999/11/30 v2.0 generic functions
\@emptytoks=\toks19
\ex@=\dimen157
))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsmath\amsbsy.sty
Package: amsbsy 1999/11/29 v1.2d Bold Symbols
\pmbraise@=\dimen158
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsmath\amsopn.sty
Package: amsopn 2022/04/08 v2.04 operator names
)
\inf@bad=\count282
LaTeX Info: Redefining \frac on input line 233.
\uproot@=\count283
\leftroot@=\count284
LaTeX Info: Redefining \overline on input line 398.
LaTeX Info: Redefining \colon on input line 409.
\classnum@=\count285
\DOTSCASE@=\count286
LaTeX Info: Redefining \ldots on input line 495.
LaTeX Info: Redefining \dots on input line 498.
LaTeX Info: Redefining \cdots on input line 619.
\Mathstrutbox@=\box53
\strutbox@=\box54
LaTeX Info: Redefining \big on input line 721.
LaTeX Info: Redefining \Big on input line 722.
LaTeX Info: Redefining \bigg on input line 723.
LaTeX Info: Redefining \Bigg on input line 724.
\big@size=\dimen159
LaTeX Font Info:    Redeclaring font encoding OML on input line 742.
LaTeX Font Info:    Redeclaring font encoding OMS on input line 743.
\macc@depth=\count287
LaTeX Info: Redefining \bmod on input line 904.
LaTeX Info: Redefining \pmod on input line 909.
LaTeX Info: Redefining \smash on input line 939.
LaTeX Info: Redefining \relbar on input line 969.
LaTeX Info: Redefining \Relbar on input line 970.
\c@MaxMatrixCols=\count288
\dotsspace@=\muskip17
\c@parentequation=\count289
\dspbrk@lvl=\count290
\tag@help=\toks20
\row@=\count291
\column@=\count292
\maxfields@=\count293
\andhelp@=\toks21
\eqnshift@=\dimen160
\alignsep@=\dimen161
\tagshift@=\dimen162
\tagwidth@=\dimen163
\totwidth@=\dimen164
\lineht@=\dimen165
\@envbody=\toks22
\multlinegap=\skip52
\multlinetaggap=\skip53
\mathdisplay@stack=\toks23
LaTeX Info: Redefining \[ on input line 2950.
LaTeX Info: Redefining \] on input line 2951.
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsfonts\amssymb.sty
Package: amssymb 2013/01/14 v3.01 AMS font symbols

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsfonts\amsfonts.sty
Package: amsfonts 2013/01/14 v3.01 Basic AMSFonts support
\symAMSa=\mathgroup4
\symAMSb=\mathgroup5
LaTeX Font Info:    Redeclaring math symbol \hbar on input line 98.
LaTeX Font Info:    Overwriting math alphabet `\mathfrak' in version `bold'
(Font)                  U/euf/m/n --> U/euf/b/n on input line 106.
))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/unicode-math\unicode-ma
th.sty
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/l3kernel\expl3.sty
Package: expl3 2025-12-24 L3 programming layer (loader) 

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/l3backend\l3backend-xet
ex.def
File: l3backend-xetex.def 2025-10-09 L3 backend support: XeTeX
\g__graphics_track_int=\count294
\g__pdfannot_backend_int=\count295
\g__pdfannot_backend_link_int=\count296
))
Package: unicode-math 2023/08/13 v0.8r Unicode maths in XeLaTeX and LuaLaTeX

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/unicode-math\unicode-ma
th-xetex.sty
Package: unicode-math-xetex 2023/08/13 v0.8r Unicode maths in XeLaTeX and LuaLa
TeX

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/l3packages/xparse\xpars
e.sty
Package: xparse 2025-10-09 L3 Experimental document command parser
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/l3packages/l3keys2e\l3k
eys2e.sty
Package: l3keys2e 2025-10-09 LaTeX2e option processing using LaTeX3 keys
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/fontspec\fontspec.sty
Package: fontspec 2025/09/29 v2.9g Font selection for XeLaTeX and LuaLaTeX

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/fontspec\fontspec-xetex
.sty
Package: fontspec-xetex 2025/09/29 v2.9g Font selection for XeLaTeX and LuaLaTe
X
\l__fontspec_script_int=\count297
\l__fontspec_language_int=\count298
\l__fontspec_strnum_int=\count299
\l__fontspec_tmp_int=\count300
\l__fontspec_tmpa_int=\count301
\l__fontspec_tmpb_int=\count302
\l__fontspec_tmpc_int=\count303
\l__fontspec_em_int=\count304
\l__fontspec_emdef_int=\count305
\l__fontspec_strong_int=\count306
\l__fontspec_strongdef_int=\count307
\l__fontspec_tmpa_dim=\dimen166
\l__fontspec_tmpb_dim=\dimen167
\l__fontspec_tmpc_dim=\dimen168
 (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\fontenc.sty
Package: fontenc 2025/07/18 v2.1d Standard LaTeX package
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/fontspec\fontspec.cfg))
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\fix-cm.sty
Package: fix-cm 2020/11/24 v1.1t fixes to LaTeX

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\ts1enc.def
File: ts1enc.def 2001/06/05 v3.0e (jk/car/fm) Standard LaTeX file
LaTeX Font Info:    Redeclaring font encoding TS1 on input line 47.
LaTeX Encoding Info:    Redeclaring text command \capitalcedilla (encoding TS1)
 on input line 49.
LaTeX Encoding Info:    Redeclaring text command \capitalogonek (encoding TS1) 
on input line 52.
LaTeX Encoding Info:    Redeclaring text command \capitalgrave (encoding TS1) o
n input line 55.
LaTeX Encoding Info:    Redeclaring text command \capitalacute (encoding TS1) o
n input line 56.
LaTeX Encoding Info:    Redeclaring text command \capitalcircumflex (encoding T
S1) on input line 57.
LaTeX Encoding Info:    Redeclaring text command \capitaltilde (encoding TS1) o
n input line 58.
LaTeX Encoding Info:    Redeclaring text command \capitaldieresis (encoding TS1
) on input line 59.
LaTeX Encoding Info:    Redeclaring text command \capitalhungarumlaut (encoding
 TS1) on input line 60.
LaTeX Encoding Info:    Redeclaring text command \capitalring (encoding TS1) on
 input line 61.
LaTeX Encoding Info:    Redeclaring text command \capitalcaron (encoding TS1) o
n input line 62.
LaTeX Encoding Info:    Redeclaring text command \capitalbreve (encoding TS1) o
n input line 63.
LaTeX Encoding Info:    Redeclaring text command \capitalmacron (encoding TS1) 
on input line 64.
LaTeX Encoding Info:    Redeclaring text command \capitaldotaccent (encoding TS
1) on input line 65.
LaTeX Encoding Info:    Redeclaring text command \t (encoding TS1) on input lin
e 66.
LaTeX Encoding Info:    Redeclaring text command \capitaltie (encoding TS1) on 
input line 67.
LaTeX Encoding Info:    Redeclaring text command \newtie (encoding TS1) on inpu
t line 68.
LaTeX Encoding Info:    Redeclaring text command \capitalnewtie (encoding TS1) 
on input line 69.
LaTeX Encoding Info:    Redeclaring text symbol \textcapitalcompwordmark (encod
ing TS1) on input line 70.
LaTeX Encoding Info:    Redeclaring text symbol \textascendercompwordmark (enco
ding TS1) on input line 71.
LaTeX Encoding Info:    Redeclaring text symbol \textquotestraightbase (encodin
g TS1) on input line 72.
LaTeX Encoding Info:    Redeclaring text symbol \textquotestraightdblbase (enco
ding TS1) on input line 73.
LaTeX Encoding Info:    Redeclaring text symbol \texttwelveudash (encoding TS1)
 on input line 74.
LaTeX Encoding Info:    Redeclaring text symbol \textthreequartersemdash (encod
ing TS1) on input line 75.
LaTeX Encoding Info:    Redeclaring text symbol \textleftarrow (encoding TS1) o
n input line 76.
LaTeX Encoding Info:    Redeclaring text symbol \textrightarrow (encoding TS1) 
on input line 77.
LaTeX Encoding Info:    Redeclaring text symbol \textblank (encoding TS1) on in
put line 78.
LaTeX Encoding Info:    Redeclaring text symbol \textdollar (encoding TS1) on i
nput line 79.
LaTeX Encoding Info:    Redeclaring text symbol \textquotesingle (encoding TS1)
 on input line 80.
LaTeX Encoding Info:    Redeclaring text command \textasteriskcentered (encodin
g TS1) on input line 81.
LaTeX Encoding Info:    Redeclaring text symbol \textdblhyphen (encoding TS1) o
n input line 92.
LaTeX Encoding Info:    Redeclaring text symbol \textfractionsolidus (encoding 
TS1) on input line 93.
LaTeX Encoding Info:    Redeclaring text symbol \textzerooldstyle (encoding TS1
) on input line 94.
LaTeX Encoding Info:    Redeclaring text symbol \textoneoldstyle (encoding TS1)
 on input line 95.
LaTeX Encoding Info:    Redeclaring text symbol \texttwooldstyle (encoding TS1)
 on input line 96.
LaTeX Encoding Info:    Redeclaring text symbol \textthreeoldstyle (encoding TS
1) on input line 97.
LaTeX Encoding Info:    Redeclaring text symbol \textfouroldstyle (encoding TS1
) on input line 98.
LaTeX Encoding Info:    Redeclaring text symbol \textfiveoldstyle (encoding TS1
) on input line 99.
LaTeX Encoding Info:    Redeclaring text symbol \textsixoldstyle (encoding TS1)
 on input line 100.
LaTeX Encoding Info:    Redeclaring text symbol \textsevenoldstyle (encoding TS
1) on input line 101.
LaTeX Encoding Info:    Redeclaring text symbol \texteightoldstyle (encoding TS
1) on input line 102.
LaTeX Encoding Info:    Redeclaring text symbol \textnineoldstyle (encoding TS1
) on input line 103.
LaTeX Encoding Info:    Redeclaring text symbol \textlangle (encoding TS1) on i
nput line 104.
LaTeX Encoding Info:    Redeclaring text symbol \textminus (encoding TS1) on in
put line 105.
LaTeX Encoding Info:    Redeclaring text symbol \textrangle (encoding TS1) on i
nput line 106.
LaTeX Encoding Info:    Redeclaring text symbol \textmho (encoding TS1) on inpu
t line 107.
LaTeX Encoding Info:    Redeclaring text symbol \textbigcircle (encoding TS1) o
n input line 108.
LaTeX Encoding Info:    Redeclaring text command \textcircled (encoding TS1) on
 input line 109.
LaTeX Encoding Info:    Redeclaring text symbol \textohm (encoding TS1) on inpu
t line 115.
LaTeX Encoding Info:    Redeclaring text symbol \textlbrackdbl (encoding TS1) o
n input line 116.
LaTeX Encoding Info:    Redeclaring text symbol \textrbrackdbl (encoding TS1) o
n input line 117.
LaTeX Encoding Info:    Redeclaring text symbol \textuparrow (encoding TS1) on 
input line 118.
LaTeX Encoding Info:    Redeclaring text symbol \textdownarrow (encoding TS1) o
n input line 119.
LaTeX Encoding Info:    Redeclaring text symbol \textasciigrave (encoding TS1) 
on input line 120.
LaTeX Encoding Info:    Redeclaring text symbol \textborn (encoding TS1) on inp
ut line 121.
LaTeX Encoding Info:    Redeclaring text symbol \textdivorced (encoding TS1) on
 input line 122.
LaTeX Encoding Info:    Redeclaring text symbol \textdied (encoding TS1) on inp
ut line 123.
LaTeX Encoding Info:    Redeclaring text symbol \textleaf (encoding TS1) on inp
ut line 124.
LaTeX Encoding Info:    Redeclaring text symbol \textmarried (encoding TS1) on 
input line 125.
LaTeX Encoding Info:    Redeclaring text symbol \textmusicalnote (encoding TS1)
 on input line 126.
LaTeX Encoding Info:    Redeclaring text symbol \texttildelow (encoding TS1) on
 input line 127.
LaTeX Encoding Info:    Redeclaring text symbol \textdblhyphenchar (encoding TS
1) on input line 128.
LaTeX Encoding Info:    Redeclaring text symbol \textasciibreve (encoding TS1) 
on input line 129.
LaTeX Encoding Info:    Redeclaring text symbol \textasciicaron (encoding TS1) 
on input line 130.
LaTeX Encoding Info:    Redeclaring text symbol \textacutedbl (encoding TS1) on
 input line 131.
LaTeX Encoding Info:    Redeclaring text symbol \textgravedbl (encoding TS1) on
 input line 132.
LaTeX Encoding Info:    Redeclaring text symbol \textdagger (encoding TS1) on i
nput line 133.
LaTeX Encoding Info:    Redeclaring text symbol \textdaggerdbl (encoding TS1) o
n input line 134.
LaTeX Encoding Info:    Redeclaring text symbol \textbardbl (encoding TS1) on i
nput line 135.
LaTeX Encoding Info:    Redeclaring text symbol \textperthousand (encoding TS1)
 on input line 136.
LaTeX Encoding Info:    Redeclaring text symbol \textbullet (encoding TS1) on i
nput line 137.
LaTeX Encoding Info:    Redeclaring text symbol \textcelsius (encoding TS1) on 
input line 138.
LaTeX Encoding Info:    Redeclaring text symbol \textdollaroldstyle (encoding T
S1) on input line 139.
LaTeX Encoding Info:    Redeclaring text symbol \textcentoldstyle (encoding TS1
) on input line 140.
LaTeX Encoding Info:    Redeclaring text symbol \textflorin (encoding TS1) on i
nput line 141.
LaTeX Encoding Info:    Redeclaring text symbol \textcolonmonetary (encoding TS
1) on input line 142.
LaTeX Encoding Info:    Redeclaring text symbol \textwon (encoding TS1) on inpu
t line 143.
LaTeX Encoding Info:    Redeclaring text symbol \textnaira (encoding TS1) on in
put line 144.
LaTeX Encoding Info:    Redeclaring text symbol \textguarani (encoding TS1) on 
input line 145.
LaTeX Encoding Info:    Redeclaring text symbol \textpeso (encoding TS1) on inp
ut line 146.
LaTeX Encoding Info:    Redeclaring text symbol \textlira (encoding TS1) on inp
ut line 147.
LaTeX Encoding Info:    Redeclaring text symbol \textrecipe (encoding TS1) on i
nput line 148.
LaTeX Encoding Info:    Redeclaring text symbol \textinterrobang (encoding TS1)
 on input line 149.
LaTeX Encoding Info:    Redeclaring text symbol \textinterrobangdown (encoding 
TS1) on input line 150.
LaTeX Encoding Info:    Redeclaring text symbol \textdong (encoding TS1) on inp
ut line 151.
LaTeX Encoding Info:    Redeclaring text symbol \texttrademark (encoding TS1) o
n input line 152.
LaTeX Encoding Info:    Redeclaring text symbol \textpertenthousand (encoding T
S1) on input line 153.
LaTeX Encoding Info:    Redeclaring text symbol \textpilcrow (encoding TS1) on 
input line 154.
LaTeX Encoding Info:    Redeclaring text symbol \textbaht (encoding TS1) on inp
ut line 155.
LaTeX Encoding Info:    Redeclaring text symbol \textnumero (encoding TS1) on i
nput line 156.
LaTeX Encoding Info:    Redeclaring text symbol \textdiscount (encoding TS1) on
 input line 157.
LaTeX Encoding Info:    Redeclaring text symbol \textestimated (encoding TS1) o
n input line 158.
LaTeX Encoding Info:    Redeclaring text symbol \textopenbullet (encoding TS1) 
on input line 159.
LaTeX Encoding Info:    Redeclaring text symbol \textservicemark (encoding TS1)
 on input line 160.
LaTeX Encoding Info:    Redeclaring text symbol \textlquill (encoding TS1) on i
nput line 161.
LaTeX Encoding Info:    Redeclaring text symbol \textrquill (encoding TS1) on i
nput line 162.
LaTeX Encoding Info:    Redeclaring text symbol \textcent (encoding TS1) on inp
ut line 163.
LaTeX Encoding Info:    Redeclaring text symbol \textsterling (encoding TS1) on
 input line 164.
LaTeX Encoding Info:    Redeclaring text symbol \textcurrency (encoding TS1) on
 input line 165.
LaTeX Encoding Info:    Redeclaring text symbol \textyen (encoding TS1) on inpu
t line 166.
LaTeX Encoding Info:    Redeclaring text symbol \textbrokenbar (encoding TS1) o
n input line 167.
LaTeX Encoding Info:    Redeclaring text symbol \textsection (encoding TS1) on 
input line 168.
LaTeX Encoding Info:    Redeclaring text symbol \textasciidieresis (encoding TS
1) on input line 169.
LaTeX Encoding Info:    Redeclaring text symbol \textcopyright (encoding TS1) o
n input line 170.
LaTeX Encoding Info:    Redeclaring text symbol \textordfeminine (encoding TS1)
 on input line 171.
LaTeX Encoding Info:    Redeclaring text symbol \textcopyleft (encoding TS1) on
 input line 172.
LaTeX Encoding Info:    Redeclaring text symbol \textlnot (encoding TS1) on inp
ut line 173.
LaTeX Encoding Info:    Redeclaring text symbol \textcircledP (encoding TS1) on
 input line 174.
LaTeX Encoding Info:    Redeclaring text symbol \textregistered (encoding TS1) 
on input line 175.
LaTeX Encoding Info:    Redeclaring text symbol \textasciimacron (encoding TS1)
 on input line 176.
LaTeX Encoding Info:    Redeclaring text symbol \textdegree (encoding TS1) on i
nput line 177.
LaTeX Encoding Info:    Redeclaring text symbol \textpm (encoding TS1) on input
 line 178.
LaTeX Encoding Info:    Redeclaring text symbol \texttwosuperior (encoding TS1)
 on input line 179.
LaTeX Encoding Info:    Redeclaring text symbol \textthreesuperior (encoding TS
1) on input line 180.
LaTeX Encoding Info:    Redeclaring text symbol \textasciiacute (encoding TS1) 
on input line 181.
LaTeX Encoding Info:    Redeclaring text symbol \textmu (encoding TS1) on input
 line 182.
LaTeX Encoding Info:    Redeclaring text symbol \textparagraph (encoding TS1) o
n input line 183.
LaTeX Encoding Info:    Redeclaring text symbol \textperiodcentered (encoding T
S1) on input line 184.
LaTeX Encoding Info:    Redeclaring text symbol \textreferencemark (encoding TS
1) on input line 185.
LaTeX Encoding Info:    Redeclaring text symbol \textonesuperior (encoding TS1)
 on input line 186.
LaTeX Encoding Info:    Redeclaring text symbol \textordmasculine (encoding TS1
) on input line 187.
LaTeX Encoding Info:    Redeclaring text symbol \textsurd (encoding TS1) on inp
ut line 188.
LaTeX Encoding Info:    Redeclaring text symbol \textonequarter (encoding TS1) 
on input line 189.
LaTeX Encoding Info:    Redeclaring text symbol \textonehalf (encoding TS1) on 
input line 190.
LaTeX Encoding Info:    Redeclaring text symbol \textthreequarters (encoding TS
1) on input line 191.
LaTeX Encoding Info:    Redeclaring text symbol \texteuro (encoding TS1) on inp
ut line 192.
LaTeX Encoding Info:    Redeclaring text symbol \texttimes (encoding TS1) on in
put line 193.
LaTeX Encoding Info:    Redeclaring text symbol \textdiv (encoding TS1) on inpu
t line 194.
))
\g__um_fam_int=\count308
\g__um_fonts_used_int=\count309
\l__um_primecount_int=\count310
\g__um_primekern_muskip=\muskip18

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/unicode-math\unicode-ma
th-table.tex)))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/lm\lmodern.sty
Package: lmodern 2015/05/01 v1.6.1 Latin Modern Fonts
LaTeX Font Info:    Overwriting symbol font `operators' in version `normal'
(Font)                  OT1/cmr/m/n --> OT1/lmr/m/n on input line 22.
LaTeX Font Info:    Overwriting symbol font `letters' in version `normal'
(Font)                  OML/cmm/m/it --> OML/lmm/m/it on input line 23.
LaTeX Font Info:    Overwriting symbol font `symbols' in version `normal'
(Font)                  OMS/cmsy/m/n --> OMS/lmsy/m/n on input line 24.
LaTeX Font Info:    Overwriting symbol font `largesymbols' in version `normal'
(Font)                  OMX/cmex/m/n --> OMX/lmex/m/n on input line 25.
LaTeX Font Info:    Overwriting symbol font `operators' in version `bold'
(Font)                  OT1/cmr/bx/n --> OT1/lmr/bx/n on input line 26.
LaTeX Font Info:    Overwriting symbol font `letters' in version `bold'
(Font)                  OML/cmm/b/it --> OML/lmm/b/it on input line 27.
LaTeX Font Info:    Overwriting symbol font `symbols' in version `bold'
(Font)                  OMS/cmsy/b/n --> OMS/lmsy/b/n on input line 28.
LaTeX Font Info:    Overwriting symbol font `largesymbols' in version `bold'
(Font)                  OMX/cmex/m/n --> OMX/lmex/m/n on input line 29.
LaTeX Font Info:    Overwriting math alphabet `\mathbf' in version `normal'
(Font)                  OT1/cmr/bx/n --> OT1/lmr/bx/n on input line 31.
LaTeX Font Info:    Overwriting math alphabet `\mathsf' in version `normal'
(Font)                  OT1/cmss/m/n --> OT1/lmss/m/n on input line 32.
LaTeX Font Info:    Overwriting math alphabet `\mathit' in version `normal'
(Font)                  OT1/cmr/m/it --> OT1/lmr/m/it on input line 33.
LaTeX Font Info:    Overwriting math alphabet `\mathtt' in version `normal'
(Font)                  OT1/cmtt/m/n --> OT1/lmtt/m/n on input line 34.
LaTeX Font Info:    Overwriting math alphabet `\mathbf' in version `bold'
(Font)                  OT1/cmr/bx/n --> OT1/lmr/bx/n on input line 35.
LaTeX Font Info:    Overwriting math alphabet `\mathsf' in version `bold'
(Font)                  OT1/cmss/bx/n --> OT1/lmss/bx/n on input line 36.
LaTeX Font Info:    Overwriting math alphabet `\mathit' in version `bold'
(Font)                  OT1/cmr/bx/it --> OT1/lmr/bx/it on input line 37.
LaTeX Font Info:    Overwriting math alphabet `\mathtt' in version `bold'
(Font)                  OT1/cmtt/m/n --> OT1/lmtt/m/n on input line 38.
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/upquote\upquote.sty
Package: upquote 2012/04/19 v1.3 upright-quote and grave-accent glyphs in verba
tim

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/base\textcomp.sty
Package: textcomp 2024/04/24 v2.1b Standard LaTeX package
))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\microtype.sty
Package: microtype 2026/03/01 v3.2d Micro-typographical refinements (RS)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/etoolbox\etoolbox.sty
Package: etoolbox 2025/10/02 v2.5m e-TeX tools for LaTeX (JAW)
\etb@tempcnta=\count311
)
\MT@toks=\toks24
\MT@tempbox=\box55
\MT@count=\count312
LaTeX Info: Redefining \noprotrusionifhmode on input line 1084.
LaTeX Info: Redefining \leftprotrusion on input line 1085.
\MT@prot@toks=\toks25
LaTeX Info: Redefining \rightprotrusion on input line 1104.
LaTeX Info: Redefining \textls on input line 1449.
\MT@outer@kern=\dimen169
LaTeX Info: Redefining \microtypecontext on input line 2053.
LaTeX Info: Redefining \textmicrotypecontext on input line 2070.
\MT@listname@count=\count313

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\microtype-xet
ex.def
File: microtype-xetex.def 2026/03/01 v3.2d Definitions specific to xetex (RS)
LaTeX Info: Redefining \lsstyle on input line 443.
LaTeX Info: Redefining \lslig on input line 451.
\MT@outer@space=\skip54
)
Package microtype Info: Loading configuration file microtype.cfg.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\microtype.cfg
File: microtype.cfg 2026/03/01 v3.2d microtype main configuration file (RS)
)
LaTeX Info: Redefining \microtypesetup on input line 3065.
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/parskip\parskip.sty
Package: parskip 2021-03-14 v2.0h non-zero parskip adjustments

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/kvoptions\kvoptions.sty
Package: kvoptions 2022-06-15 v3.15 Key value format for package options (HO)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/ltxcmds\ltxcmds.sty
Package: ltxcmds 2023-12-04 v1.26 LaTeX kernel commands for general use (HO)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/kvsetkeys\kvsetkeys.sty
Package: kvsetkeys 2022-10-05 v1.19 Key value parser (HO)
))) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/tools\longtable.sty
Package: longtable 2025-10-13 v4.24 Multi-page Table package (DPC)
\LTleft=\skip55
\LTright=\skip56
\LTpre=\skip57
\LTpost=\skip58
\LTchunksize=\count314
\LTcapwidth=\dimen170
\LT@head=\box56
\LT@firsthead=\box57
\LT@foot=\box58
\LT@lastfoot=\box59
\LT@gbox=\box60
\LT@cols=\count315
\LT@rows=\count316
\c@LT@tables=\count317
\c@LT@chunks=\count318
\LT@p@ftn=\toks26
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/booktabs\booktabs.sty
Package: booktabs 2020/01/12 v1.61803398 Publication quality tables
\heavyrulewidth=\dimen171
\lightrulewidth=\dimen172
\cmidrulewidth=\dimen173
\belowrulesep=\dimen174
\belowbottomsep=\dimen175
\aboverulesep=\dimen176
\abovetopsep=\dimen177
\cmidrulesep=\dimen178
\cmidrulekern=\dimen179
\defaultaddspace=\dimen180
\@cmidla=\count319
\@cmidlb=\count320
\@aboverulesep=\dimen181
\@belowrulesep=\dimen182
\@thisruleclass=\count321
\@lastruleclass=\count322
\@thisrulewidth=\dimen183
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/tools\array.sty
Package: array 2025/09/25 v2.6n Tabular extension package (FMi)
\col@sep=\dimen184
\ar@mcellbox=\box61
\extrarowheight=\dimen185
\NC@list=\toks27
\extratabsurround=\skip59
\backup@length=\skip60
\ar@cellbox=\box62
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/tools\calc.sty
Package: calc 2025/03/01 v4.3b Infix arithmetic (KKT,FJ)
\calc@Acount=\count323
\calc@Bcount=\count324
\calc@Adimen=\dimen186
\calc@Bdimen=\dimen187
\calc@Askip=\skip61
\calc@Bskip=\skip62
LaTeX Info: Redefining \setlength on input line 86.
LaTeX Info: Redefining \addtolength on input line 87.
\calc@Ccount=\count325
\calc@Cskip=\skip63
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/footnotehyper\footnoteh
yper.sty
Package: footnotehyper 2025/11/15 v1.1f hyperref aware footnote.sty (JFB)
\FNH@notes=\box63
\FNH@width=\dimen188
\FNH@toks=\toks28
)

Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 1.


Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 1.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/B scale = 0.9707163010643308.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/B scale = 1.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/I scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/I scale = 1.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/BI scale = 0.9707163010643308.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/BI scale = 1.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernRoman(0)' created for font
(fontspec)             'Latin Modern Roman' with options
(fontspec)             [Scale=MatchLowercase,Ligatures=TeX,Scale=1].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.: <->s*[1]"Latin Modern
(fontspec)             Roman/OT:script=latn;language=dflt;mapping=tex-text;"
(fontspec)             - 'bold' (b/n) with NFSS spec.: <->s*[1]"Latin Modern
(fontspec)             Roman/B/OT:script=latn;language=dflt;mapping=tex-text;"
(fontspec)             - 'italic' (m/it) with NFSS spec.: <->s*[1]"Latin
(fontspec)             Modern
(fontspec)             Roman/I/OT:script=latn;language=dflt;mapping=tex-text;"
(fontspec)             - 'bold italic' (b/it) with NFSS spec.: <->s*[1]"Latin
(fontspec)             Modern
(fontspec)             Roman/BI/OT:script=latn;language=dflt;mapping=tex-text;"


LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 10.0pt on input line 66.

Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/B scale = 0.9707163010643308.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/I scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Roman/BI scale = 0.9707163010643308.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernRoman(1)' created for font
(fontspec)             'Latin Modern Roman' with options
(fontspec)             [Scale=MatchLowercase].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.:
(fontspec)             <->s*[0.9999964596882403]"Latin Modern
(fontspec)             Roman/OT:script=latn;language=dflt;"
(fontspec)             - 'bold' (b/n) with NFSS spec.:
(fontspec)             <->s*[0.9707163010643308]"Latin Modern
(fontspec)             Roman/B/OT:script=latn;language=dflt;"
(fontspec)             - 'italic' (m/it) with NFSS spec.:
(fontspec)             <->s*[0.9999964596882403]"Latin Modern
(fontspec)             Roman/I/OT:script=latn;language=dflt;"
(fontspec)             - 'bold italic' (b/it) with NFSS spec.:
(fontspec)             <->s*[0.9707163010643308]"Latin Modern
(fontspec)             Roman/BI/OT:script=latn;language=dflt;"

LaTeX Font Info:    Overwriting math alphabet `\mathrm' in version `normal'
(Font)                  OT1/lmr/m/n --> TU/LatinModernRoman(1)/m/n on input lin
e 66.
LaTeX Font Info:    Overwriting math alphabet `\mathit' in version `normal'
(Font)                  OT1/lmr/m/it --> TU/LatinModernRoman(1)/m/it on input l
ine 66.
LaTeX Font Info:    Overwriting math alphabet `\mathbf' in version `normal'
(Font)                  OT1/lmr/bx/n --> TU/LatinModernRoman(1)/b/n on input li
ne 66.

Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.85.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Mono/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.85.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/I scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/I scale = 0.85.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/BI scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/BI scale = 0.85.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMono(0)' created for font
(fontspec)             'Latin Modern Mono' with options
(fontspec)             [Scale=MatchLowercase,WordSpace={1,0,0},HyphenChar=None,
PunctuationSpace=WordSpace,Scale=0.85].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.: <->s*[0.85]"Latin
(fontspec)             Modern Mono/OT:script=latn;language=dflt;"
(fontspec)             - 'italic' (m/it) with NFSS spec.: <->s*[0.85]"Latin
(fontspec)             Modern Mono/I/OT:script=latn;language=dflt;"
(fontspec)             - 'bold italic' (b/it) with NFSS spec.:
(fontspec)             <->s*[0.85]"Latin Modern
(fontspec)             Mono/BI/OT:script=latn;language=dflt;"


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.85.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Mono/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono scale = 0.85.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/I scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/I scale = 0.85.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/BI scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Mono/BI scale = 0.85.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMono(1)' created for font
(fontspec)             'Latin Modern Mono' with options
(fontspec)             [Scale=MatchLowercase,Scale=0.85].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.: <->s*[0.85]"Latin
(fontspec)             Modern Mono/OT:script=latn;language=dflt;"
(fontspec)             - 'italic' (m/it) with NFSS spec.: <->s*[0.85]"Latin
(fontspec)             Modern Mono/I/OT:script=latn;language=dflt;"
(fontspec)             - 'bold italic' (b/it) with NFSS spec.:
(fontspec)             <->s*[0.85]"Latin Modern
(fontspec)             Mono/BI/OT:script=latn;language=dflt;"

LaTeX Font Info:    Overwriting math alphabet `\mathtt' in version `normal'
(Font)                  OT1/lmtt/m/n --> TU/LatinModernMono(1)/m/n on input lin
e 66.
LaTeX Font Info:    Overwriting math alphabet `\mathtt' in version `bold'
(Font)                  OT1/lmtt/m/n --> TU/LatinModernMono(1)/b/n on input lin
e 66.

Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Math/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMath(0)' created for font
(fontspec)             'Latin Modern Math' with options
(fontspec)             [Scale=MatchLowercase,BoldItalicFont={},ItalicFont={},Sm
allCapsFont={},Script=Math].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.:
(fontspec)             <->s*[0.9999964596882403]"Latin Modern
(fontspec)             Math/OT:script=math;language=dflt;"

LaTeX Font Info:    Font shape `TU/LatinModernMath(0)/m/n' will be
(Font)              scaled to size 10.0pt on input line 68.

Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Math/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMath(1)' created for font
(fontspec)             'Latin Modern Math' with options
(fontspec)             [Scale=MatchLowercase,BoldItalicFont={},ItalicFont={},Sm
allCapsFont={},Script=Math,SizeFeatures={{Size=8.5-},{Size=6-8.5,Font=Latin
(fontspec)             Modern Math,Style=MathScript},{Size=-6,Font=Latin
(fontspec)             Modern Math,Style=MathScriptScript}}].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.:
(fontspec)             <8.5->s*[0.9999964596882403]"Latin Modern
(fontspec)             Math/OT:script=math;language=dflt;"<6-8.5>s*[0.999996459
6882403]"Latin
(fontspec)             Modern
(fontspec)             Math/OT:script=math;language=dflt;+ssty=0;"<-6>s*[0.9999
964596882403]"Latin
(fontspec)             Modern Math/OT:script=math;language=dflt;+ssty=1;"

LaTeX Font Info:    Font shape `TU/LatinModernMath(1)/m/n' will be
(Font)              scaled to size 10.0pt on input line 68.
LaTeX Font Info:    Encoding `OT1' has changed to `TU' for symbol font
(Font)              `operators' in the math version `normal' on input line 68.
LaTeX Font Info:    Overwriting symbol font `operators' in version `normal'
(Font)                  OT1/lmr/m/n --> TU/LatinModernMath(1)/m/n on input line
 68.
LaTeX Font Info:    Encoding `OT1' has changed to `TU' for symbol font
(Font)              `operators' in the math version `bold' on input line 68.
LaTeX Font Info:    Overwriting symbol font `operators' in version `bold'
(Font)                  OT1/lmr/bx/n --> TU/LatinModernMath(1)/b/n on input lin
e 68.

Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 1.000096459334209.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Math/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 1.000096459334209.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 1.000096459334209.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 1.000096459334209.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMath(2)' created for font
(fontspec)             'Latin Modern Math' with options
(fontspec)             [Scale=MatchLowercase,BoldItalicFont={},ItalicFont={},Sm
allCapsFont={},Script=Math,SizeFeatures={{Size=8.5-},{Size=6-8.5,Font=Latin
(fontspec)             Modern Math,Style=MathScript},{Size=-6,Font=Latin
(fontspec)             Modern
(fontspec)             Math,Style=MathScriptScript}},ScaleAgain=1.0001,FontAdju
stment={\fontdimen
(fontspec)             8\font =6.77pt\relax \fontdimen 9\font =3.94pt\relax
(fontspec)             \fontdimen 10\font =4.44pt\relax \fontdimen 11\font
(fontspec)             =6.86pt\relax \fontdimen 12\font =3.45pt\relax
(fontspec)             \fontdimen 13\font =3.63pt\relax \fontdimen 14\font
(fontspec)             =3.63pt\relax \fontdimen 15\font =2.89pt\relax
(fontspec)             \fontdimen 16\font =2.47pt\relax \fontdimen 17\font
(fontspec)             =2.47pt\relax \fontdimen 18\font =2.5pt\relax
(fontspec)             \fontdimen 19\font =2.0pt\relax \fontdimen 22\font
(fontspec)             =2.5pt\relax \fontdimen 20\font =0pt\relax \fontdimen
(fontspec)             21\font =0pt\relax }].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.:
(fontspec)             <8.5->s*[1.000096459334209]"Latin Modern
(fontspec)             Math/OT:script=math;language=dflt;"<6-8.5>s*[1.000096459
334209]"Latin
(fontspec)             Modern
(fontspec)             Math/OT:script=math;language=dflt;+ssty=0;"<-6>s*[1.0000
96459334209]"Latin
(fontspec)             Modern Math/OT:script=math;language=dflt;+ssty=1;"

LaTeX Font Info:    Encoding `OMS' has changed to `TU' for symbol font
(Font)              `symbols' in the math version `normal' on input line 68.
LaTeX Font Info:    Overwriting symbol font `symbols' in version `normal'
(Font)                  OMS/lmsy/m/n --> TU/LatinModernMath(2)/m/n on input lin
e 68.
LaTeX Font Info:    Encoding `OMS' has changed to `TU' for symbol font
(Font)              `symbols' in the math version `bold' on input line 68.
LaTeX Font Info:    Overwriting symbol font `symbols' in version `bold'
(Font)                  OMS/lmsy/b/n --> TU/LatinModernMath(2)/b/n on input lin
e 68.

Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9998964600422715.


Package fontspec Info: 
(fontspec)             Could not resolve font "Latin Modern Math/B" (it
(fontspec)             probably doesn't exist).


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9998964600422715.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9998964600422715.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9999964596882403.


Package fontspec Info: 
(fontspec)             Latin Modern Math scale = 0.9998964600422715.


Package fontspec Info: 
(fontspec)             Font family 'LatinModernMath(3)' created for font
(fontspec)             'Latin Modern Math' with options
(fontspec)             [Scale=MatchLowercase,BoldItalicFont={},ItalicFont={},Sm
allCapsFont={},Script=Math,SizeFeatures={{Size=8.5-},{Size=6-8.5,Font=Latin
(fontspec)             Modern Math,Style=MathScript},{Size=-6,Font=Latin
(fontspec)             Modern
(fontspec)             Math,Style=MathScriptScript}},ScaleAgain=0.9999,FontAdju
stment={\fontdimen
(fontspec)             8\font =0.4pt\relax \fontdimen 9\font =2.0pt\relax
(fontspec)             \fontdimen 10\font =1.67pt\relax \fontdimen 11\font
(fontspec)             =1.11pt\relax \fontdimen 12\font =6.0pt\relax
(fontspec)             \fontdimen 13\font =0pt\relax }].
(fontspec)              
(fontspec)              This font family consists of the following NFSS
(fontspec)             series/shapes:
(fontspec)              
(fontspec)             - 'normal' (m/n) with NFSS spec.:
(fontspec)             <8.5->s*[0.9998964600422715]"Latin Modern
(fontspec)             Math/OT:script=math;language=dflt;"<6-8.5>s*[0.999896460
0422715]"Latin
(fontspec)             Modern
(fontspec)             Math/OT:script=math;language=dflt;+ssty=0;"<-6>s*[0.9998
964600422715]"Latin
(fontspec)             Modern Math/OT:script=math;language=dflt;+ssty=1;"

LaTeX Font Info:    Encoding `OMX' has changed to `TU' for symbol font
(Font)              `largesymbols' in the math version `normal' on input line 6
8.
LaTeX Font Info:    Overwriting symbol font `largesymbols' in version `normal'
(Font)                  OMX/lmex/m/n --> TU/LatinModernMath(3)/m/n on input lin
e 68.
LaTeX Font Info:    Encoding `OMX' has changed to `TU' for symbol font
(Font)              `largesymbols' in the math version `bold' on input line 68.

LaTeX Font Info:    Overwriting symbol font `largesymbols' in version `bold'
(Font)                  OMX/lmex/m/n --> TU/LatinModernMath(3)/b/n on input lin
e 68.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amscls\amsthm.sty
Package: amsthm 2020/05/29 v2.20.6
\thm@style=\toks29
\thm@bodyfont=\toks30
\thm@headfont=\toks31
\thm@notefont=\toks32
\thm@headpunct=\toks33
\thm@preskip=\skip64
\thm@postskip=\skip65
\thm@headsep=\skip66
\dth@everypar=\toks34
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/enumitem\enumitem.sty
Package: enumitem 2025/02/06 v3.11 Customized lists
\labelindent=\skip67
\enit@outerparindent=\dimen189
\enit@toks=\toks35
\enit@inbox=\box64
\enit@count@id=\count326
\enitdp@description=\count327
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyperref\hyperref.sty
Package: hyperref 2025-07-12 v7.01o Hypertext links for LaTeX

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/kvdefinekeys\kvdefine
keys.sty
Package: kvdefinekeys 2019-12-19 v1.6 Define keys (HO)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/pdfescape\pdfescape.s
ty
Package: pdfescape 2019/12/09 v1.15 Implements pdfTeX's escape features (HO)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/pdftexcmds\pdftexcmds
.sty
Package: pdftexcmds 2020-06-27 v0.33 Utility functions of pdfTeX for LuaTeX (HO
)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/infwarerr\infwarerr.s
ty
Package: infwarerr 2019/12/03 v1.5 Providing info/warning/error messages (HO)
)
Package pdftexcmds Info: \pdf@primitive is available.
Package pdftexcmds Info: \pdf@ifprimitive is available.
Package pdftexcmds Info: \pdfdraftmode not found.
))
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hycolor\hycolor.sty
Package: hycolor 2020-01-27 v1.10 Color options for hyperref/bookmark (HO)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyperref\nameref.sty
Package: nameref 2025-06-21 v2.57 Cross-referencing by name of section

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/refcount\refcount.sty
Package: refcount 2019/12/15 v3.6 Data extraction from label references (HO)
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/gettitlestring\gettit
lestring.sty
Package: gettitlestring 2019/12/15 v1.6 Cleanup title references (HO)
)
\c@section@level=\count328
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/stringenc\stringenc.s
ty
Package: stringenc 2019/11/29 v1.12 Convert strings between diff. encodings (HO
)
)
\@linkdim=\dimen190
\Hy@linkcounter=\count329
\Hy@pagecounter=\count330
 (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyperref\pd1enc.def
File: pd1enc.def 2025-07-12 v7.01o Hyperref: PDFDocEncoding definition (HO)
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/intcalc\intcalc.sty
Package: intcalc 2019/12/15 v1.3 Expandable calculations with integers (HO)
)
\Hy@SavedSpaceFactor=\count331
 (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyperref\puenc.def
File: puenc.def 2025-07-12 v7.01o Hyperref: PDF Unicode definition (HO)
)
Package hyperref Info: Option `unicode' set `true' on input line 4066.
Package hyperref Info: Option `colorlinks' set `true' on input line 4066.
Package hyperref Info: Option `breaklinks' set `true' on input line 4066.
Package hyperref Info: Hyper figures OFF on input line 4195.
Package hyperref Info: Link nesting OFF on input line 4200.
Package hyperref Info: Hyper index ON on input line 4203.
Package hyperref Info: Plain pages OFF on input line 4210.
Package hyperref Info: Backreferencing OFF on input line 4215.
Package hyperref Info: Implicit mode ON; LaTeX internals redefined.
Package hyperref Info: Bookmarks ON on input line 4462.
\c@Hy@tempcnt=\count332

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/url\url.sty
\Urlmuskip=\muskip19
Package: url 2013/09/16  ver 3.4  Verb mode for urls, etc.
)
LaTeX Info: Redefining \url on input line 4801.
\XeTeXLinkMargin=\dimen191

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/bitset\bitset.sty
Package: bitset 2019/12/09 v1.3 Handle bit-vector datatype (HO)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/bigintcalc\bigintcalc
.sty
Package: bigintcalc 2019/12/15 v1.5 Expandable calculations on big integers (HO
)
))
\Fld@menulength=\count333
\Field@Width=\dimen192
\Fld@charsize=\dimen193
Package hyperref Info: Hyper figures OFF on input line 6078.
Package hyperref Info: Link nesting OFF on input line 6083.
Package hyperref Info: Hyper index ON on input line 6086.
Package hyperref Info: backreferencing OFF on input line 6093.
Package hyperref Info: Link coloring ON on input line 6096.
Package hyperref Info: Link coloring with OCG OFF on input line 6103.
Package hyperref Info: PDF/A mode OFF on input line 6108.
\Hy@abspage=\count334
\c@Item=\count335
\c@Hfootnote=\count336
)
Package hyperref Info: Driver (autodetected): hxetex.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyperref\hxetex.def
File: hxetex.def 2025-07-12 v7.01o Hyperref driver for XeTeX
\pdfm@box=\box65
\c@Hy@AnnotLevel=\count337
\HyField@AnnotCount=\count338
\Fld@listcount=\count339
\c@bookmark@seq@number=\count340

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/rerunfilecheck\rerunfil
echeck.sty
Package: rerunfilecheck 2025-06-21 v1.11 Rerun checks for auxiliary files (HO)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/generic/uniquecounter\uniquec
ounter.sty
Package: uniquecounter 2019/12/15 v1.4 Provide unlimited unique counter (HO)
)
Package uniquecounter Info: New unique counter `rerunfilecheck' on input line 2
84.
)
\Hy@SectionHShift=\skip68
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/fvextra\fvextra.sty
Package: fvextra 2026/02/25 v1.14.0 fvextra - extensions and patches for fancyv
rb

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/fancyvrb\fancyvrb.sty
Package: fancyvrb 2026/04/16 4.6a verbatim text (tvz,hv)
\FV@CodeLineNo=\count341
\FV@InFile=\read2
\FV@TabBox=\box66
\c@FancyVerbLine=\count342
\FV@StepNumber=\count343
\FV@OutFile=\write3
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/lineno\lineno.sty
Package: lineno 2026/03/08 line numbers on paragraphs v5.9
\linenopenalty=\count344
\output=\toks36
\linenoprevgraf=\count345
\linenumbersep=\dimen194
\linenumberwidth=\dimen195
\c@linenumber=\count346
\c@pagewiselinenumber=\count347
\c@LN@truepage=\count348
\c@internallinenumber=\count349
\c@internallinenumbers=\count350
\quotelinenumbersep=\dimen196
\bframerule=\dimen197
\bframesep=\dimen198
\bframebox=\box67
\@LN@amsmath@ams@eqpen=\count351
)
\c@FancyVerbWriteLine=\count352
\c@FancyVerbBufferLine=\count353
\c@FV@TrueTabGroupLevel=\count354
\c@FV@TrueTabCounter=\count355
\FV@TabBox@Group=\box68
\FV@bgcolorstructbox=\box69
\FV@TmpLength=\skip69
\c@FV@HighlightLinesStart=\count356
\c@FV@HighlightLinesStop=\count357
\FV@LoopCount=\count358
\FV@NCharsBox=\box70
\FV@BreakIndent=\dimen199
\FV@BreakIndentNChars=\count359
\FV@BreakSymbolSepLeft=\dimen256
\FV@BreakSymbolSepLeftNChars=\count360
\FV@BreakSymbolSepRight=\dimen257
\FV@BreakSymbolSepRightNChars=\count361
\FV@BreakSymbolIndentLeft=\dimen258
\FV@BreakSymbolIndentLeftNChars=\count362
\FV@BreakSymbolIndentRight=\dimen259
\FV@BreakSymbolIndentRightNChars=\count363
\c@FancyVerbLineBreakLast=\count364
\FV@LineBox=\box71
\FV@LineIndentBox=\box72
\c@FV@BreakBufferDepth=\count365
\FV@LineWidth=\dimen260
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/framed\framed.sty
Package: framed 2011/10/22 v 0.96: framed or shaded text with page breaks
\OuterFrameSep=\skip70
\fb@frw=\dimen261
\fb@frh=\dimen262
\FrameRule=\dimen263
\FrameSep=\dimen264
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/hyphenat\hyphenat.sty
Package: hyphenat 2009/09/02 v2.3c hyphenation utilities


Package hyphenat Warning: *******************************
(hyphenat)                * You have used the htt option.
(hyphenat)                * You are likely to get many Font Warning messages.
(hyphenat)                * These can usually be ignored.
(hyphenat)                *******************************.

\langwohyphens=\language79
LaTeX Info: Redefining \_ on input line 43.
) (C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/xurl\xurl.sty
Package: xurl 2022/01/09 v 0.10 modify URL breaks
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/bookmark\bookmark.sty
Package: bookmark 2026-05-21 v1.32 PDF bookmarks (HO)

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/bookmark\bkm-xetex.def
File: bkm-xetex.def 2026-05-21 v1.32 bookmark driver for xetex (HO)
\BKM@id=\count366
))
Package hyperref Info: Option `colorlinks' set `true' on input line 108.
 (certified_adaptive_quantum_dynamics.aux)
\openout1 = `certified_adaptive_quantum_dynamics.aux'.

LaTeX Font Info:    Checking defaults for OML/cmm/m/it on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for OMS/cmsy/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for OT1/cmr/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for T1/cmr/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for TS1/cmr/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for TU/lmr/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for OMX/cmex/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for U/cmr/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for PD1/pdf/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.
LaTeX Font Info:    Checking defaults for PU/pdf/m/n on input line 115.
LaTeX Font Info:    ... okay on input line 115.

*geometry* driver: auto-detecting
*geometry* detected driver: xetex
*geometry* verbose mode - [ preamble ] result:
* driver: xetex
* paper: <default>
* layout: <same size as paper>
* layoutoffset:(h,v)=(0.0pt,0.0pt)
* modes: 
* h-part:(L,W,R)=(72.26999pt, 469.75502pt, 72.26999pt)
* v-part:(T,H,B)=(72.26999pt, 650.43001pt, 72.26999pt)
* \paperwidth=614.295pt
* \paperheight=794.96999pt
* \textwidth=469.75502pt
* \textheight=650.43001pt
* \oddsidemargin=0.0pt
* \evensidemargin=0.0pt
* \topmargin=-37.0pt
* \headheight=12.0pt
* \headsep=25.0pt
* \topskip=10.0pt
* \footskip=30.0pt
* \marginparwidth=65.0pt
* \marginparsep=11.0pt
* \columnsep=10.0pt
* \skip\footins=9.0pt plus 4.0pt minus 2.0pt
* \hoffset=0.0pt
* \voffset=0.0pt
* \mag=1000
* \@twocolumnfalse
* \@twosidefalse
* \@mparswitchfalse
* \@reversemarginfalse
* (1in=72.27pt=25.4mm, 1cm=28.453pt)

LaTeX Font Info:    Overwriting math alphabet `\mathsf' in version `normal'
(Font)                  OT1/lmss/m/n --> TU/lmss/m/n on input line 115.
LaTeX Font Info:    Overwriting math alphabet `\mathsf' in version `bold'
(Font)                  OT1/lmss/bx/n --> TU/lmss/b/n on input line 115.
LaTeX Info: Redefining \microtypecontext on input line 115.
Package microtype Info: Applying patch `item' on input line 115.
Package microtype Info: Applying patch `toc' on input line 115.
Package microtype Info: Applying patch `eqnum' on input line 115.
Package microtype Info: Applying patch `footnote' on input line 115.
Package microtype Info: Applying patch `verbatim' on input line 115.
LaTeX Info: Redefining \microtypesetup on input line 115.
Package microtype Info: Character protrusion enabled (level 2).
Package microtype Info: Using protrusion set `basicmath'.
Package microtype Info: No adjustment of tracking.
Package microtype Info: No adjustment of spacing.
Package microtype Info: No adjustment of kerning.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\mt-LatinModer
nRoman.cfg
File: mt-LatinModernRoman.cfg 2026/02/26 v1.2 microtype config. file: Latin Mod
ern Roman (RS)
)
Package hyperref Info: Link coloring ON on input line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/m/n' will be
(Font)              scaled to size 8.50006pt on input line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/m/it' will be
(Font)              scaled to size 8.50006pt on input line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/m/sl' in size <10> not av
ailable
(Font)              Font shape `TU/LatinModernMono(0)/m/it' tried instead on in
put line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/m/it' will be
(Font)              scaled to size 8.50006pt on input line 115.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/m/scsl' undefined
(Font)              using `TU/LatinModernMono(0)/m/sc' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/m/sc' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/b/n' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/it' will be
(Font)              scaled to size 8.50006pt on input line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/sl' in size <10> not av
ailable
(Font)              Font shape `TU/LatinModernMono(0)/b/it' tried instead on in
put line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/it' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/b/scsl' undefined
(Font)              using `TU/LatinModernMono(0)/b/sc' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/b/sc' undefined
(Font)              using `TU/LatinModernMono(0)/b/n' instead on input line 115
.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/n' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/sc' undefined
(Font)              using `TU/LatinModernMono(0)/b/sc' instead on input line 11
5.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/bx/it' in size <10> not a
vailable
(Font)              Font shape `TU/LatinModernMono(0)/b/it' tried instead on in
put line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/it' will be
(Font)              scaled to size 8.50006pt on input line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/bx/sl' in size <10> not a
vailable
(Font)              Font shape `TU/LatinModernMono(0)/bx/it' tried instead on i
nput line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/bx/it' in size <10> not a
vailable
(Font)              Font shape `TU/LatinModernMono(0)/b/it' tried instead on in
put line 115.
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/b/it' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/scsl' undefined
(Font)              using `TU/LatinModernMono(0)/bx/sc' instead on input line 1
15.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/sc' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/sbx/sc' undefined
(Font)              using `TU/LatinModernMono(0)/bx/sc' instead on input line 1
15.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/n' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/sbx/n' undefined
(Font)              using `TU/LatinModernMono(0)/bx/n' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/sbx/it' undefined
(Font)              using `TU/LatinModernMono(0)/bx/it' instead on input line 1
15.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/sbx/sl' undefined
(Font)              using `TU/LatinModernMono(0)/bx/sl' instead on input line 1
15.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/scsl' undefined
(Font)              using `TU/LatinModernMono(0)/bx/sc' instead on input line 1
15.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/bx/sc' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bc/sc' undefined
(Font)              using `TU/LatinModernMono(0)/c/sc' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/n' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/it' undefined
(Font)              using `TU/LatinModernMono(0)/c/n' instead on input line 115
.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/c/n' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/sl' undefined
(Font)              using `TU/LatinModernMono(0)/c/it' instead on input line 11
5.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/c/it' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/scit' undefined
(Font)              using `TU/LatinModernMono(0)/c/sc' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/sc' undefined
(Font)              using `TU/LatinModernMono(0)/c/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/lc/sc' undefined
(Font)              using `TU/LatinModernMono(0)/c/sc' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/lc/n' undefined
(Font)              using `TU/LatinModernMono(0)/c/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/lc/it' undefined
(Font)              using `TU/LatinModernMono(0)/c/it' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/sl' undefined
(Font)              using `TU/LatinModernMono(0)/c/it' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/lc/it' undefined
(Font)              using `TU/LatinModernMono(0)/c/it' instead on input line 11
5.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/c/scit' undefined
(Font)              using `TU/LatinModernMono(0)/c/sc' instead on input line 11
5.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/c/sc' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/m/ui' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.


LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/bx/ui' undefined
(Font)              using `TU/LatinModernMono(0)/bx/n' instead on input line 11
5.

LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/bx/n' will be
(Font)              scaled to size 8.50006pt on input line 115.

LaTeX Font Warning: Font shape `TU/LatinModernMono(0)/m/In' undefined
(Font)              using `TU/LatinModernMono(0)/m/n' instead on input line 115
.

LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 17.28pt on input line 118.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/b/n' will be
(Font)              scaled to size 17.28pt on input line 118.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/b/n' will be
(Font)              scaled to size 10.0pt on input line 121.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 12.0pt on input line 127.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/b/n' will be
(Font)              scaled to size 12.0pt on input line 127.
LaTeX Font Info:    Font shape `TU/LatinModernMath(1)/m/n' will be
(Font)              scaled to size 7.0pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(1)/m/n' will be
(Font)              scaled to size 5.0pt on input line 139.
LaTeX Font Info:    Trying to load font information for OML+lmm on input line 1
39.
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/lm\omllmm.fd
File: omllmm.fd 2015/05/01 v1.6.1 Font defs for Latin Modern
)
LaTeX Font Info:    Font shape `TU/LatinModernMath(2)/m/n' will be
(Font)              scaled to size 10.00092pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(2)/m/n' will be
(Font)              scaled to size 7.00064pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(2)/m/n' will be
(Font)              scaled to size 5.00046pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(3)/m/n' will be
(Font)              scaled to size 9.99893pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(3)/m/n' will be
(Font)              scaled to size 6.99925pt on input line 139.
LaTeX Font Info:    Font shape `TU/LatinModernMath(3)/m/n' will be
(Font)              scaled to size 4.99947pt on input line 139.
LaTeX Font Info:    Trying to load font information for U+msa on input line 139
.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsfonts\umsa.fd
File: umsa.fd 2013/01/14 v3.01 AMS symbols A
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\mt-msa.cfg
File: mt-msa.cfg 2006/02/04 v1.1 microtype config. file: AMS symbols (a) (RS)
)
LaTeX Font Info:    Trying to load font information for U+msb on input line 139
.

(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/amsfonts\umsb.fd
File: umsb.fd 2013/01/14 v3.01 AMS symbols B
)
(C:\Users\a343o\AppData\Local\Programs\MiKTeX\tex/latex/microtype\mt-msb.cfg
File: mt-msb.cfg 2005/06/01 v1.0 microtype config. file: AMS symbols (b) (RS)
)
LaTeX Font Info:    Font shape `TU/LatinModernRoman(1)/m/n' will be
(Font)              scaled to size 10.0pt on input line 147.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(1)/m/n' will be
(Font)              scaled to size 7.0pt on input line 147.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(1)/m/n' will be
(Font)              scaled to size 5.0pt on input line 147.

[1

]
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/it' will be
(Font)              scaled to size 10.0pt on input line 175.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 7.0pt on input line 206.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 5.0pt on input line 206.
 [2] [3] [4]
LaTeX Font Info:    Font shape `TU/LatinModernRoman(0)/m/n' will be
(Font)              scaled to size 9.0pt on input line 358.
LaTeX Font Info:    Font shape `TU/LatinModernMath(1)/m/n' will be
(Font)              scaled to size 9.0pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernMath(1)/m/n' will be
(Font)              scaled to size 6.0pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(1)/m/n' will be
(Font)              scaled to size 9.0pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernRoman(1)/m/n' will be
(Font)              scaled to size 6.0pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernMath(2)/m/n' will be
(Font)              scaled to size 9.00082pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernMath(2)/m/n' will be
(Font)              scaled to size 6.00055pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernMath(3)/m/n' will be
(Font)              scaled to size 8.99904pt on input line 380.
LaTeX Font Info:    Font shape `TU/LatinModernMath(3)/m/n' will be
(Font)              scaled to size 5.99936pt on input line 380.
 [5]
LaTeX Font Info:    Font shape `TU/LatinModernMono(0)/m/n' will be
(Font)              scaled to size 7.65005pt on input line 420.
 [6] [7] (certified_adaptive_quantum_dynamics.aux)
 ***********
LaTeX2e <2025-11-01>
L3 programming layer <2025-12-24>
 ***********


LaTeX Font Warning: Some font shapes were not available, defaults substituted.

 ) 
Here is how much of TeX's memory you used:
 21298 strings out of 402987
 389831 string characters out of 5448525
 1016692 words of memory out of 5000000
 49735 multiletter control sequences out of 15000+600000
 633461 words of font info for 111 fonts, out of 8000000 for 9000
 1348 hyphenation exceptions out of 8191
 90i,8n,117p,1038b,506s stack positions out of 10000i,1000n,20000p,200000b,200000s

Output written on certified_adaptive_quantum_dynamics.pdf (7 pages).

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.md`
- sha256: `af1db0e57d7cc48e3887ecafec6137c2203474c61f0cff89f893f373a504caa9`
- words: 2916
- also_byte_identical:
  - `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification/docs/source_inputs/correction_review/projection/033_certified_adaptive_quantum_dynamics.md`

```markdown
# Certified Adaptive Quantum Dynamics from Projection Residuals

**Subtitle:** Conditional analytic bounds and a cluster-product numerical prototype  
**Authors:** Jeremy H. Carroll & CODA Research Consortium  
**Date:** 2026-10-11  
**Version:** 1.0.1 (reviewed research preprint)  
**License:** CC-BY-4.0 (text and figures) / Apache-2.0 (code and Lean sources)

## Abstract

For a finite-dimensional quantum system with a completely positive, trace-preserving (CPTP) propagator, the error of a differentiable approximate density trajectory is bounded by the time integral of its actual dynamical defect, multiplied by the observable operator norm. We give a classical derivation including the initial-state mismatch term. For ideal product or cluster-product mean-field dynamics under a two-local Hamiltonian, that defect decomposes into boundary residuals computed on the full cluster factors. The product-marginal map has an idempotent differential on the trace-one slice; its normalized ambient extension preserves both partial traces. A polar witness certifies the trace norm of a residual, but does not in general certify a best tangent approximation.

The accompanying Python implementation samples these ideal tangent residuals while integrating approximate cluster dynamics and using a heuristic merge policy. It does not bound numerical integration or quadrature error, and it does not certify the requested tolerance. Reproduced comparisons cover open TFIM and XXZ chains with four or six qubits. The Lean sources establish conditional finite-sum inequalities over an abstract carrier with natural-number norm fields and integer pairings. They do not mechanize density matrices, continuous-time Duhamel analysis, or the numerical solver. The historical title is retained; the software status is `HEURISTIC_UNCERTIFIED`.

## 1. Introduction and relation to prior work

Variational dynamics replaces a large dynamical state space with a tractable family of approximate states. Product mean field, tensor networks, and parameterized circuits use different state families and tangent constructions. Their accuracy depends on how much of the exact generator lies outside the chosen tangent space, and on how accurately the projected equations are integrated.

A posteriori error analysis for variational quantum dynamics already exists. Martinazzo and Burghardt [1] study the local-in-time variational error and adaptive manifold enlargement; Zoufal, Sutter, and Woerner [2] derive error bounds for variational quantum time evolution. This work does not claim to introduce residual-based error control in general. Its contribution is a finite product/cluster-product formulation, an explicit distinction between marginal preservation and trace-norm optimality, and a small executable research package.

We use units with $\hbar=1$. Every Hilbert space is finite dimensional. $\|X\|_1$ denotes the Schatten trace norm and $\|O\|_\infty$ the operator norm. An analytic bound, a sampled numerical estimate, and a numerical reference comparison have different evidential roles throughout.

## 2. Product retractions and their differential

### 2.1 Domain and normalized ambient extension (PO033-C2)

For unit-trace density matrices on $A\otimes B$, define
$$
\Pi(\sigma)=\operatorname{Tr}_B(\sigma)\otimes\operatorname{Tr}_A(\sigma).
$$
On the trace-one affine slice, admissible first variations $Z$ are traceless. To discuss arbitrary ambient variations, use the extension
$$
\widehat\Pi(\sigma)=
\frac{\operatorname{Tr}_B(\sigma)\otimes\operatorname{Tr}_A(\sigma)}
{\operatorname{Tr}(\sigma)},\qquad \operatorname{Tr}(\sigma)\ne0.
$$
At $\rho=\rho_A\otimes\rho_B$, with both factors of unit trace, its differential is
$$
P_\rho Z=(\operatorname{Tr}_B Z)\otimes\rho_B
+\rho_A\otimes(\operatorname{Tr}_A Z)
-\operatorname{Tr}(Z)\rho.
$$
The unnormalized ambient map has a two-term differential instead. The three-term formula above agrees with that differential only on trace-zero inputs.

**Proposition 2.1.** $P_\rho$ preserves both partial traces, is idempotent, and has kernel
$$
\ker P_\rho=\{Z:\operatorname{Tr}_A Z=0,\ \operatorname{Tr}_B Z=0\}.
$$
Its image on traceless Hermitian inputs is the algebraic product tangent space
$$
\{X_A\otimes\rho_B+\rho_A\otimes X_B:
 X_A=X_A^\dagger,\ X_B=X_B^\dagger,\
 \operatorname{Tr}X_A=\operatorname{Tr}X_B=0\}.
$$
At full-rank factors this is the tangent space of the smooth normalized product-density manifold. At rank-deficient factors positivity imposes boundary constraints, so this algebraic space is not asserted to be the two-sided tangent space of all physical density curves.

*Proof.* Taking $\operatorname{Tr}_B$ of the three-term formula gives
$\operatorname{Tr}_B Z+\rho_A\operatorname{Tr}Z-\rho_A\operatorname{Tr}Z
=\operatorname{Tr}_B Z$; the other marginal is identical. These identities also preserve total trace. Applying the formula again therefore returns the same expression, proving idempotence. If $P_\rho Z=0$, marginal preservation forces both partial traces to vanish; the converse follows by substitution. On the traceless Hermitian slice the displayed formula has exactly the stated tangent form, and it fixes every vector of that form. $\square$

On the full ambient space $P_\rho\rho=\rho$. This trace-one scaling direction is not a normalized density tangent. Confusing these domains gives an incorrect image claim.

### 2.2 Marginal preservation and one-local isolation

A Hilbert--Schmidt orthogonal projection onto a product tangent space need not preserve reduced marginal derivatives. The retraction differential does preserve them. Particular states or directions can make the two projections coincide; no unqualified “unless maximally mixed” exclusion is used.

Let $Q_\rho=I-P_\rho$. For a one-local Hermitian term $h_A$,
$$
-i[h_A\otimes I,\rho_A\otimes\rho_B]
=(-i[h_A,\rho_A])\otimes\rho_B.
$$
The first factor is traceless, so Proposition 2.1 gives
$$
Q_\rho(-i[h_A\otimes I,\rho])=0.
$$
The same argument applies to $B$. A nonzero normal residual measures first-order departure from the product tangent description. It is not an if-and-only-if test for future correlations, and does not distinguish classical correlation from entanglement. A vanishing first derivative can coexist with higher-order departure.

### 2.3 Norm witnesses and the separate optimality condition (PO033-C3)

If $R=U\Sigma V^\dagger$ is a thin singular-value decomposition, $W=UV^\dagger$ satisfies
$$
\|W\|_\infty\le1,\qquad
\operatorname{Re}\operatorname{Tr}(W^\dagger R)=\|R\|_1.
$$
This gives a norm-duality witness, including for rectangular matrices. For a *best approximation* of $L$ in a real linear tangent space $\mathcal T$, a supporting witness must additionally annihilate that space:
$$
\operatorname{Re}\operatorname{Tr}(W^\dagger X)=0
\quad\text{for every }X\in\mathcal T.
$$
The polar witness returned by the package is not checked for this additional condition.

For example, take $\rho_A=\operatorname{diag}(0.8,0.2)$,
$\rho_B=\operatorname{diag}(0.7,0.3)$, and
$Z=\operatorname{diag}(1,0,0,-1)$. Then
$$
R=Z-P_\rho Z=\operatorname{diag}(-0.5,0.5,0.5,-0.5).
$$
For the tangent $X=\operatorname{diag}(1,-1)\otimes\rho_B$,
the polar witness has pairing $-0.8$ with $X$, and
$\|Z-(P_\rho Z-0.1X)\|_1=1.92<2=\|R\|_1$.
Thus this marginal-preserving projector is not generally a trace-norm best tangent approximation. The example is an executable regression.

### 2.4 Tensor-network scope

Pure product vectors are the bond-dimension-one corner of MPS. Mixed product density matrices and cluster-product density dynamics do not by themselves implement general MPS TDVP. Here `max_bond` is a ceiling on cluster size in **qubits**, not an MPS bond dimension. Extensions to other tensor-network, correlator-product, or neural-state tangent spaces require their own residual decomposition and integration analysis.

## 3. Conditional analytic observable bound

### 3.1 Duhamel estimate, including initial mismatch (PO033-C1)

Let $\dot\rho=\mathcal L\rho$ with a linear finite-dimensional generator whose forward propagator $\mathcal T_t$ is CPTP. Let $\widetilde\rho$ be a continuously differentiable density trajectory on $[0,T]$, and define its *actual* defect
$$
\mathcal R(t)=\mathcal L\widetilde\rho(t)-\dot{\widetilde\rho}(t),
\qquad \Delta(t)=\rho(t)-\widetilde\rho(t).
$$
Then $\dot\Delta=\mathcal L\Delta+\mathcal R$ and
$$
\Delta(t)=\mathcal T_t\Delta(0)+
\int_0^t\mathcal T_{t-s}\mathcal R(s)\,ds.
$$
For a Hermitian observable $O$, CPTP trace-norm contractivity on Hermitian inputs and Schatten duality imply
$$
\boxed{
|\operatorname{Tr}(O\Delta(t))|
\le \|O\|_\infty
\left(\|\Delta(0)\|_1+
\int_0^t\|\mathcal R(s)\|_1\,ds\right).
}
$$
Indeed, apply the triangle inequality to the Duhamel expression, contractivity to its Hermitian terms, and
$|\operatorname{Tr}(OX)|\le\|O\|_\infty\|X\|_1$.
This proof also applies to an absolutely continuous piecewise differentiable trajectory using its almost-everywhere actual defect.

For matching initial states the first term vanishes. Unitary propagators generated by $-i[H,\cdot]$ satisfy the assumptions. Finite-dimensional Lindblad propagators satisfy them too, but no Lindblad solver or dissipative local decomposition is implemented here. Time-dependent generators require the corresponding two-time propagator argument.

### 3.2 Product and cluster-product decomposition

For a two-local Hamiltonian and an ideal trajectory
$\widetilde\rho=\bigotimes_C\rho_C$ solving the self-consistent projected cluster equations, internal cluster terms are represented without a variational projection residual. On a boundary edge $e$ between clusters $A$ and $B$, embed its interaction as $h_e^{AB}$ on the **full** factors and set
$$
n_e=(I-P_{\rho_A\otimes\rho_B})
\bigl(-i[h_e^{AB},\rho_A\otimes\rho_B]\bigr),
\qquad \nu_e=\|n_e\|_1.
$$
The global embedded residual is $n_e\otimes\bigotimes_{C\ne A,B}\rho_C$,
with tensor factors permuted into site order. Summing these terms subtracts exactly the projected mean-field velocity from the full commutator. Because the remaining density factors have trace norm one,
$$
\|\mathcal R(s)\|_1\le\sum_{e\text{ boundary}}\nu_e(s).
$$
With matching initial states this yields the conditional analytic expression
$$
B_O(t)=\|O\|_\infty\int_0^t\sum_e\nu_e(s)\,ds.
$$
This spatial formula does not follow for an arbitrary correlated trajectory from products of its single-site marginals.

A concrete boundary example is a Bell state in cluster $\{0,1\}$, a maximally mixed qubit in cluster $\{2\}$, and interaction $Z_1Z_2$. Its single-site-marginal residual is zero, while its full cluster-factor residual has trace norm two. The repaired solver uses the latter construction after merging.

### 3.3 Short-time coefficient and observable cancellation (PO033-C5)

Write $r(t)=\sum_e\nu_e(t)$. If $r$ is continuous at zero, then
$$
\lim_{t\downarrow0}\frac{B_O(t)}{t}
=\|O\|_\infty r(0).
$$
Local Lipschitz regularity strengthens this to
$B_O(t)=\|O\|_\infty r(0)t+O(t^2)$.
These are classical integral statements. They do not imply that every observable error has this leading coefficient: for matching initial states, $O=I$ has identically zero error. Spatial cancellation and observable-specific cancellation can make the bound loose. The Lean `single_step_rate` theorem is a natural-number one-step identity, not this continuous limit.

### 3.4 Conditional total-correlation implication (PO033-C6)

This subsection retains the earlier correlation discussion with its missing premise made explicit. Let a finite simple interaction graph have maximum degree $\Delta\ge1$ and at least $aN$ edges. Suppose a fraction $\eta$ of its edges satisfies the independently established *exact evolved marginal* bound
$$
D_e(t):=\|\rho_e(t)-\rho_a(t)\otimes\rho_b(t)\|_1
\ge\nu t-Kt^2
$$
on a common interval, with $\nu>0$ and $K>0$. For base $b>1$ and
$0\le t\le\nu/(2K)$ within that interval,
$$
\frac{\operatorname{TC}_b(\rho(t))}{N}
\ge \frac{a\eta\nu^2}{8(2\Delta-1)\ln b}\,t^2.
$$

*Proof.* Greedily color the active-edge graph with at most $2\Delta-1$ colors: an edge meets at most $2\Delta-2$ previously colored edges. A largest color class is a matching of size at least $a\eta N/(2\Delta-1)$. Entropy subadditivity across that matching and the unused single sites gives
$\operatorname{TC}_b(\rho)\ge\sum_{e\text{ in matching}}I_b(a:b)$.
Quantum Pinsker gives $I_b(a:b)\ge D_e(t)^2/(2\ln b)$.
The assumed edge estimate yields $D_e(t)\ge\nu t/2$ on the stated interval. Substitute and sum. $\square$

No global $K=24g^2$ is derived here from a bound on one edge Hamiltonian: neighborhood terms and the actual remainder analysis must be accounted for. The edge estimate is a hypothesis, not a consequence of the code or Lean files. This implication bounds total correlation; it does not establish a bond-dimension lower bound or a numerical truncation rate.

## 4. Adaptive numerical prototype (PO033-C4)

### 4.1 Implemented event order

The state starts as a product of validated single-site density matrices. A full correlated initial density is rejected rather than silently replaced by its marginals, which would introduce an unaccounted initial error. Every solver interprets the initial state at the first sampling time, including translated grids.

At each requested time $t_k$ the adaptive implementation:

1. Advances the current partition to $t_k$ by frozen effective-Hamiltonian unitary substeps. All cluster Hamiltonians in a substep use the same incoming states.
2. Samples full cluster-factor boundary rates before refinement, denoted $r_k^-$.
3. Accumulates an interval estimate
   $\widehat I_k=\widehat I_{k-1}+\tfrac12(r_{k-1}^++r_k^-)(t_k-t_{k-1})$.
4. Uses $\|O\|_\infty[\widehat I_k+r_k^-(T-t_k)]$ and a local rate threshold to trigger at most one merge. Among positive-rate edges, it selects the largest feasible merge under the qubit ceiling.
5. Merges by a tensor product and site permutation, preserving the current global state. It recomputes all rates for the new partition, producing $r_k^+$, and records the state, rates, observables, and partition at the same time.

`cumulative_residual_estimates` stores $\widehat I_k$ and
`compute_cumulative_bounds` uses it. Reintegrating only post-merge rates can discard part of the preceding interval and is therefore inappropriate. A blocked strongest edge no longer prevents a weaker feasible merge. Periodic two-site models retain their two explicitly declared ordered bonds; each is counted once.

### 4.2 Certification boundary

The sampled $n_e$ measures the ideal self-consistent tangent field at the recorded state. The actual interpolated numerical velocity differs from that field during frozen substeps. The software does not bound this integration defect, quadrature error between output samples, floating-point error, or an initial mismatch accepted within input tolerance. Mean field uses RK4 with Hermiticity and trace corrections, not a positivity-preserving certified integrator. Numerical physicality must be checked for any selected run.

The sampled-bound utilities use an overflow-safe trapezoidal mean and raise
`NumericalRefusalError` when aggregation, integration or observable scaling
produces a nonfinite estimate. A refused streaming update preserves the last
accepted state. This is a numerical range check, not interval certification.
A positive reference error with a zero estimate is displayed as an infinite
error-to-estimate ratio, rather than a misleading zero ratio.

Thus $\widehat B_O=\|O\|_\infty\widehat I$ is a sampled estimate of the analytic expression, not a validated upper bound for the implemented trajectory. `estimated_target_met` reports only whether this estimate meets `tol`. The result status remains `HEURISTIC_UNCERTIFIED` whether that flag is true or false. A cluster ceiling, one merge per output sample, and a horizon extrapolation cannot enforce a requested tolerance.

Legacy names `CertificateTracker`, `certified_bounds`, and
`verify_bound_honesty` are retained for compatibility. The latter compares matching time grids against a dense floating-point reference; a nonnegative sampled margin is an observation, not a proof.

## 5. Reproduced numerical observations

The committed `review_observations.json` is generated by
`scripts/reproduce_review.py`. Reproduction uses open chains, output times
`np.linspace(0, 0.4, 9)`, and adaptive parameters
`tol=0.1, max_bond=4, refine_threshold=0.03`. TFIM has $J=h=1$ and polarized $+X$ initial state. XXZ has $J=\Delta=1$, $h=0.2$, and Néel initial state. The center $ZZ$ observable and normalized staggered magnetization both have norm one.

| Model | Observable | Method | Max reference error | Final sampled estimate |
|:--|:--|:--|--:|--:|
| TFIM, $N=4$ | Center $ZZ$ | Mean field | 0.418559 | 2.400000 |
| TFIM, $N=4$ | Center $ZZ$ | Adaptive | 0.072469 | 0.300000 |
| XXZ, $N=4$ | Staggered $Z$ | Mean field | 1.044816 | 4.800000 |
| XXZ, $N=4$ | Staggered $Z$ | Adaptive | 0.155356 | 0.596622 |
| TFIM, $N=6$ | Center $ZZ$ | Mean field | 0.418330 | 4.000000 |
| TFIM, $N=6$ | Center $ZZ$ | Adaptive | 0.139181 | 1.400000 |

All sampled margins in these six runs are nonnegative to $10^{-12}$; tiny negative initial values arise from reference roundoff. Every adaptive final estimate exceeds the requested 0.1 target. The observed improvements are fixture-specific and compare different parameter budgets. No Pareto-optimality, uniform improvement, $N=8$ benchmark, or formal certitude is asserted. The earlier unreproducible table and 24-fold reduction claim are replaced by these explicit observations.

The review also exercises the two-qubit all-$Z$-up TFIM on $[0,0.2]$ with a one-qubit ceiling. The repaired final sampled rate is approximately $0.299596$, its two-point integral estimate is $0.029960$, and the final reference $ZZ$ error is $0.00018447$. The previous implementation attached the initial zero rate to the final state and returned a zero estimate.

From the package root, with `code[dev,notebooks]` installed:

~~~bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/reproduce_review.py --check
python scripts/replay_notebook.py
python scripts/replay_notebook.py --from-notebook-dir
python verify_deposit.py --skip-lean
~~~

The explicit `--skip-lean` option reports a scoped check with Lean skipped. It is not a full formal verification result. The review environment and fresh test count are recorded in the review report and README.

## 6. Lean proof scope and audit provenance

The preserved Lean project contains an abstract `OperatorSpace` whose carrier is unspecified. Its norm fields return `Nat` and its pairing returns `Int`. Hölder and propagator contractivity are hypotheses supplied to `DiscreteTrajectory`; local residual domination is also assumed. Those properties are not proved for concrete quantum matrices.

| Module | Established statement in its declared model |
|:--|:--|
| `Core` | Definitions of an abstract carrier and hypothesis predicates |
| `Duhamel` | Finite pairing-sum bound under supplied Hölder and contractivity |
| `LocalDecomposition` | Finite local-rate bound under supplied residual domination |
| `ErrorBound` | Conditional tolerance implication and monotonicity under pointwise smaller rates |
| `ShortTimeRate` | One-step identities for sums of natural-number rates |
| `AxiomAudit` | Commands that print logical axiom dependencies |

There is no formal density-matrix model, continuous derivative or integral, proof that edge rates dominate the solver defect, or theorem that merging produces pointwise smaller future rates. Standard logical axiom dependencies do not enumerate mathematical hypotheses passed as parameters.

`lean4/axiom_report.txt` is retained as a historical report. The 2026-10-02
repair did not rerun Lean. On 2026-10-11, a fresh build with the pinned Lean
4.34.0 toolchain and all 11 audit declarations passed: nine use only
`propext` and `Quot.sound`, and two use no axioms. This checks the abstract
conditional statements above; it does not supply their physical hypotheses.
The reproduction commands are:

~~~bash
cd lean4
lake build
lake env lean CAQD/AxiomAudit.lean
~~~

The verifier performs both commands when Lean is not explicitly skipped, and rejects failed builds or `sorryAx`. See `lean4/README.md` for the precise scope and provenance.

## 7. Limits and next validation steps

The classical actual-defect bound is sound under its stated assumptions. It can be loose because it sums norms before integrating. For density trajectories it may be capped by the trivial observable bound $2\|O\|_\infty$. A residual integral need not grow linearly forever; its behavior depends on the rates. The finite dense reconstruction used here has exponential memory cost even if cluster propagation is smaller.

A numerically certified implementation would need a validated continuous trajectory or enclosure, rigorous control of its actual integration defect, conservative residual quadrature, and floating-point enclosures. It would also need to account for accepted initial mismatch. A refined scheduler could retry failed targets or report resource exhaustion, but scheduling alone would not supply these missing bounds.

The stable claim ledger separates the classical propositions, numerical observations, conditional discrete Lean statements, and open implementation work. Packaging checks establish byte integrity and reproducibility scope; they do not approve publication or mathematical correctness.

## References

1. R. Martinazzo and I. Burghardt, *Local-in-Time Error in Variational Quantum Dynamics*, Physical Review Letters **124**, 150601 (2020). [doi:10.1103/PhysRevLett.124.150601](https://doi.org/10.1103/PhysRevLett.124.150601); [arXiv:1907.00841](https://arxiv.org/abs/1907.00841).
2. C. Zoufal, D. Sutter, and S. Woerner, *Error Bounds for Variational Quantum Time Evolution*, Physical Review Applied **20**, 044059 (2023). [doi:10.1103/PhysRevApplied.20.044059](https://doi.org/10.1103/PhysRevApplied.20.044059); [arXiv:2108.00022](https://arxiv.org/abs/2108.00022).
3. J. Haegeman et al., *Time-Dependent Variational Principle for Matrix Product States*, Physical Review Letters **107**, 070601 (2011). [doi:10.1103/PhysRevLett.107.070601](https://doi.org/10.1103/PhysRevLett.107.070601).
4. CODA Research Consortium, *Finite Projection Obstruction and Retraction Calculus (PO-000)*, Research Atlas (2026). Mathematical background for the retraction and residual formulation. PO-033 applies the actual-defect estimate to ideal cluster-product trajectories; its sampled adaptive solver remains uncertified. The higher-product and scalar-cochain extension is PO-034, *Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics*. These relationships do not establish a quantum-to-cochain dynamics map.

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.tex`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/certified_adaptive_quantum_dynamics.tex`
- sha256: `86853d72238613af5377d2e84eaa6604ccb36c8c099c1ccad790e6814034d4f5`
- words: 3187

```tex
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% House preamble for certified_adaptive_quantum_dynamics
%
% Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02.
%
% xelatex, not pdflatex: the manuscript uses unicode characters that pdflatex
% cannot set without per-character declarations.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Latin Modern Roman}
\setmonofont{Latin Modern Mono}[Scale=0.85]
\setmathfont{Latin Modern Math}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  colorlinks=true,
  linkcolor={RoyalBlue},
  filecolor={Maroon},
  citecolor={Blue},
  urlcolor={Blue},
  pdfcreator={LaTeX via pandoc}}

\author{}
\date{}

% manuscript-sha256:af1db0e57d7cc48e3887ecafec6137c2203474c61f0cff89f893f373a504caa9
\hypersetup{pdfkeywords={manuscript-sha256:af1db0e57d7cc48e3887ecafec6137c2203474c61f0cff89f893f373a504caa9}}
\begin{document}

\begin{center}
{\LARGE\bfseries Certified Adaptive Quantum Dynamics from Projection Residuals \par}
\end{center}

\textbf{Subtitle:} Conditional analytic bounds and a cluster-product numerical prototype\\
\textbf{Authors:} Jeremy H. Carroll \& CODA Research Consortium\\
\textbf{Date:} 2026-10-11\\
\textbf{Version:} 1.0.1 (reviewed research preprint)\\
\textbf{License:} CC-BY-4.0 (text and figures) / Apache-2.0 (code and Lean sources)

\subsection{Abstract}\label{abstract}

For a finite-dimensional quantum system with a completely positive, trace-preserving (CPTP) propagator, the error of a differentiable approximate density trajectory is bounded by the time integral of its actual dynamical defect, multiplied by the observable operator norm. We give a classical derivation including the initial-state mismatch term. For ideal product or cluster-product mean-field dynamics under a two-local Hamiltonian, that defect decomposes into boundary residuals computed on the full cluster factors. The product-marginal map has an idempotent differential on the trace-one slice; its normalized ambient extension preserves both partial traces. A polar witness certifies the trace norm of a residual, but does not in general certify a best tangent approximation.

The accompanying Python implementation samples these ideal tangent residuals while integrating approximate cluster dynamics and using a heuristic merge policy. It does not bound numerical integration or quadrature error, and it does not certify the requested tolerance. Reproduced comparisons cover open TFIM and XXZ chains with four or six qubits. The Lean sources establish conditional finite-sum inequalities over an abstract carrier with natural-number norm fields and integer pairings. They do not mechanize density matrices, continuous-time Duhamel analysis, or the numerical solver. The historical title is retained; the software status is \texttt{HEURISTIC\_UNCERTIFIED}.

\subsection{1. Introduction and relation to prior work}\label{introduction-and-relation-to-prior-work}

Variational dynamics replaces a large dynamical state space with a tractable family of approximate states. Product mean field, tensor networks, and parameterized circuits use different state families and tangent constructions. Their accuracy depends on how much of the exact generator lies outside the chosen tangent space, and on how accurately the projected equations are integrated.

A posteriori error analysis for variational quantum dynamics already exists. Martinazzo and Burghardt {[}1{]} study the local-in-time variational error and adaptive manifold enlargement; Zoufal, Sutter, and Woerner {[}2{]} derive error bounds for variational quantum time evolution. This work does not claim to introduce residual-based error control in general. Its contribution is a finite product/cluster-product formulation, an explicit distinction between marginal preservation and trace-norm optimality, and a small executable research package.

We use units with \(\hbar=1\). Every Hilbert space is finite dimensional. \(\|X\|_1\) denotes the Schatten trace norm and \(\|O\|_\infty\) the operator norm. An analytic bound, a sampled numerical estimate, and a numerical reference comparison have different evidential roles throughout.

\subsection{2. Product retractions and their differential}\label{product-retractions-and-their-differential}

\subsubsection{2.1 Domain and normalized ambient extension (PO033-C2)}\label{domain-and-normalized-ambient-extension-po033-c2}

For unit-trace density matrices on \(A\otimes B\), define
\[
\Pi(\sigma)=\operatorname{Tr}_B(\sigma)\otimes\operatorname{Tr}_A(\sigma).
\]
On the trace-one affine slice, admissible first variations \(Z\) are traceless. To discuss arbitrary ambient variations, use the extension
\[
\widehat\Pi(\sigma)=
\frac{\operatorname{Tr}_B(\sigma)\otimes\operatorname{Tr}_A(\sigma)}
{\operatorname{Tr}(\sigma)},\qquad \operatorname{Tr}(\sigma)\ne0.
\]
At \(\rho=\rho_A\otimes\rho_B\), with both factors of unit trace, its differential is
\[
P_\rho Z=(\operatorname{Tr}_B Z)\otimes\rho_B
+\rho_A\otimes(\operatorname{Tr}_A Z)
-\operatorname{Tr}(Z)\rho.
\]
The unnormalized ambient map has a two-term differential instead. The three-term formula above agrees with that differential only on trace-zero inputs.

\textbf{Proposition 2.1.} \(P_\rho\) preserves both partial traces, is idempotent, and has kernel
\[
\ker P_\rho=\{Z:\operatorname{Tr}_A Z=0,\ \operatorname{Tr}_B Z=0\}.
\]
Its image on traceless Hermitian inputs is the algebraic product tangent space
\[
\{X_A\otimes\rho_B+\rho_A\otimes X_B:
 X_A=X_A^\dagger,\ X_B=X_B^\dagger,\
 \operatorname{Tr}X_A=\operatorname{Tr}X_B=0\}.
\]
At full-rank factors this is the tangent space of the smooth normalized product-density manifold. At rank-deficient factors positivity imposes boundary constraints, so this algebraic space is not asserted to be the two-sided tangent space of all physical density curves.

\emph{Proof.} Taking \(\operatorname{Tr}_B\) of the three-term formula gives
\(\operatorname{Tr}_B Z+\rho_A\operatorname{Tr}Z-\rho_A\operatorname{Tr}Z
=\operatorname{Tr}_B Z\); the other marginal is identical. These identities also preserve total trace. Applying the formula again therefore returns the same expression, proving idempotence. If \(P_\rho Z=0\), marginal preservation forces both partial traces to vanish; the converse follows by substitution. On the traceless Hermitian slice the displayed formula has exactly the stated tangent form, and it fixes every vector of that form. \(\square\)

On the full ambient space \(P_\rho\rho=\rho\). This trace-one scaling direction is not a normalized density tangent. Confusing these domains gives an incorrect image claim.

\subsubsection{2.2 Marginal preservation and one-local isolation}\label{marginal-preservation-and-one-local-isolation}

A Hilbert--Schmidt orthogonal projection onto a product tangent space need not preserve reduced marginal derivatives. The retraction differential does preserve them. Particular states or directions can make the two projections coincide; no unqualified ``unless maximally mixed'' exclusion is used.

Let \(Q_\rho=I-P_\rho\). For a one-local Hermitian term \(h_A\),
\[
-i[h_A\otimes I,\rho_A\otimes\rho_B]
=(-i[h_A,\rho_A])\otimes\rho_B.
\]
The first factor is traceless, so Proposition 2.1 gives
\[
Q_\rho(-i[h_A\otimes I,\rho])=0.
\]
The same argument applies to \(B\). A nonzero normal residual measures first-order departure from the product tangent description. It is not an if-and-only-if test for future correlations, and does not distinguish classical correlation from entanglement. A vanishing first derivative can coexist with higher-order departure.

\subsubsection{2.3 Norm witnesses and the separate optimality condition (PO033-C3)}\label{norm-witnesses-and-the-separate-optimality-condition-po033-c3}

If \(R=U\Sigma V^\dagger\) is a thin singular-value decomposition, \(W=UV^\dagger\) satisfies
\[
\|W\|_\infty\le1,\qquad
\operatorname{Re}\operatorname{Tr}(W^\dagger R)=\|R\|_1.
\]
This gives a norm-duality witness, including for rectangular matrices. For a \emph{best approximation} of \(L\) in a real linear tangent space \(\mathcal T\), a supporting witness must additionally annihilate that space:
\[
\operatorname{Re}\operatorname{Tr}(W^\dagger X)=0
\quad\text{for every }X\in\mathcal T.
\]
The polar witness returned by the package is not checked for this additional condition.

For example, take \(\rho_A=\operatorname{diag}(0.8,0.2)\),
\(\rho_B=\operatorname{diag}(0.7,0.3)\), and
\(Z=\operatorname{diag}(1,0,0,-1)\). Then
\[
R=Z-P_\rho Z=\operatorname{diag}(-0.5,0.5,0.5,-0.5).
\]
For the tangent \(X=\operatorname{diag}(1,-1)\otimes\rho_B\),
the polar witness has pairing \(-0.8\) with \(X\), and
\(\|Z-(P_\rho Z-0.1X)\|_1=1.92<2=\|R\|_1\).
Thus this marginal-preserving projector is not generally a trace-norm best tangent approximation. The example is an executable regression.

\subsubsection{2.4 Tensor-network scope}\label{tensor-network-scope}

Pure product vectors are the bond-dimension-one corner of MPS. Mixed product density matrices and cluster-product density dynamics do not by themselves implement general MPS TDVP. Here \texttt{max\_bond} is a ceiling on cluster size in \textbf{qubits}, not an MPS bond dimension. Extensions to other tensor-network, correlator-product, or neural-state tangent spaces require their own residual decomposition and integration analysis.

\subsection{3. Conditional analytic observable bound}\label{conditional-analytic-observable-bound}

\subsubsection{3.1 Duhamel estimate, including initial mismatch (PO033-C1)}\label{duhamel-estimate-including-initial-mismatch-po033-c1}

Let \(\dot\rho=\mathcal L\rho\) with a linear finite-dimensional generator whose forward propagator \(\mathcal T_t\) is CPTP. Let \(\widetilde\rho\) be a continuously differentiable density trajectory on \([0,T]\), and define its \emph{actual} defect
\[
\mathcal R(t)=\mathcal L\widetilde\rho(t)-\dot{\widetilde\rho}(t),
\qquad \Delta(t)=\rho(t)-\widetilde\rho(t).
\]
Then \(\dot\Delta=\mathcal L\Delta+\mathcal R\) and
\[
\Delta(t)=\mathcal T_t\Delta(0)+
\int_0^t\mathcal T_{t-s}\mathcal R(s)\,ds.
\]
For a Hermitian observable \(O\), CPTP trace-norm contractivity on Hermitian inputs and Schatten duality imply
\[
\boxed{
|\operatorname{Tr}(O\Delta(t))|
\le \|O\|_\infty
\left(\|\Delta(0)\|_1+
\int_0^t\|\mathcal R(s)\|_1\,ds\right).
}
\]
Indeed, apply the triangle inequality to the Duhamel expression, contractivity to its Hermitian terms, and
\(|\operatorname{Tr}(OX)|\le\|O\|_\infty\|X\|_1\).
This proof also applies to an absolutely continuous piecewise differentiable trajectory using its almost-everywhere actual defect.

For matching initial states the first term vanishes. Unitary propagators generated by \(-i[H,\cdot]\) satisfy the assumptions. Finite-dimensional Lindblad propagators satisfy them too, but no Lindblad solver or dissipative local decomposition is implemented here. Time-dependent generators require the corresponding two-time propagator argument.

\subsubsection{3.2 Product and cluster-product decomposition}\label{product-and-cluster-product-decomposition}

For a two-local Hamiltonian and an ideal trajectory
\(\widetilde\rho=\bigotimes_C\rho_C\) solving the self-consistent projected cluster equations, internal cluster terms are represented without a variational projection residual. On a boundary edge \(e\) between clusters \(A\) and \(B\), embed its interaction as \(h_e^{AB}\) on the \textbf{full} factors and set
\[
n_e=(I-P_{\rho_A\otimes\rho_B})
\bigl(-i[h_e^{AB},\rho_A\otimes\rho_B]\bigr),
\qquad \nu_e=\|n_e\|_1.
\]
The global embedded residual is \(n_e\otimes\bigotimes_{C\ne A,B}\rho_C\),
with tensor factors permuted into site order. Summing these terms subtracts exactly the projected mean-field velocity from the full commutator. Because the remaining density factors have trace norm one,
\[
\|\mathcal R(s)\|_1\le\sum_{e\text{ boundary}}\nu_e(s).
\]
With matching initial states this yields the conditional analytic expression
\[
B_O(t)=\|O\|_\infty\int_0^t\sum_e\nu_e(s)\,ds.
\]
This spatial formula does not follow for an arbitrary correlated trajectory from products of its single-site marginals.

A concrete boundary example is a Bell state in cluster \(\{0,1\}\), a maximally mixed qubit in cluster \(\{2\}\), and interaction \(Z_1Z_2\). Its single-site-marginal residual is zero, while its full cluster-factor residual has trace norm two. The repaired solver uses the latter construction after merging.

\subsubsection{3.3 Short-time coefficient and observable cancellation (PO033-C5)}\label{short-time-coefficient-and-observable-cancellation-po033-c5}

Write \(r(t)=\sum_e\nu_e(t)\). If \(r\) is continuous at zero, then
\[
\lim_{t\downarrow0}\frac{B_O(t)}{t}
=\|O\|_\infty r(0).
\]
Local Lipschitz regularity strengthens this to
\(B_O(t)=\|O\|_\infty r(0)t+O(t^2)\).
These are classical integral statements. They do not imply that every observable error has this leading coefficient: for matching initial states, \(O=I\) has identically zero error. Spatial cancellation and observable-specific cancellation can make the bound loose. The Lean \texttt{single\_step\_rate} theorem is a natural-number one-step identity, not this continuous limit.

\subsubsection{3.4 Conditional total-correlation implication (PO033-C6)}\label{conditional-total-correlation-implication-po033-c6}

This subsection retains the earlier correlation discussion with its missing premise made explicit. Let a finite simple interaction graph have maximum degree \(\Delta\ge1\) and at least \(aN\) edges. Suppose a fraction \(\eta\) of its edges satisfies the independently established \emph{exact evolved marginal} bound
\[
D_e(t):=\|\rho_e(t)-\rho_a(t)\otimes\rho_b(t)\|_1
\ge\nu t-Kt^2
\]
on a common interval, with \(\nu>0\) and \(K>0\). For base \(b>1\) and
\(0\le t\le\nu/(2K)\) within that interval,
\[
\frac{\operatorname{TC}_b(\rho(t))}{N}
\ge \frac{a\eta\nu^2}{8(2\Delta-1)\ln b}\,t^2.
\]

\emph{Proof.} Greedily color the active-edge graph with at most \(2\Delta-1\) colors: an edge meets at most \(2\Delta-2\) previously colored edges. A largest color class is a matching of size at least \(a\eta N/(2\Delta-1)\). Entropy subadditivity across that matching and the unused single sites gives
\(\operatorname{TC}_b(\rho)\ge\sum_{e\text{ in matching}}I_b(a:b)\).
Quantum Pinsker gives \(I_b(a:b)\ge D_e(t)^2/(2\ln b)\).
The assumed edge estimate yields \(D_e(t)\ge\nu t/2\) on the stated interval. Substitute and sum. \(\square\)

No global \(K=24g^2\) is derived here from a bound on one edge Hamiltonian: neighborhood terms and the actual remainder analysis must be accounted for. The edge estimate is a hypothesis, not a consequence of the code or Lean files. This implication bounds total correlation; it does not establish a bond-dimension lower bound or a numerical truncation rate.

\subsection{4. Adaptive numerical prototype (PO033-C4)}\label{adaptive-numerical-prototype-po033-c4}

\subsubsection{4.1 Implemented event order}\label{implemented-event-order}

The state starts as a product of validated single-site density matrices. A full correlated initial density is rejected rather than silently replaced by its marginals, which would introduce an unaccounted initial error. Every solver interprets the initial state at the first sampling time, including translated grids.

At each requested time \(t_k\) the adaptive implementation:

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Advances the current partition to \(t_k\) by frozen effective-Hamiltonian unitary substeps. All cluster Hamiltonians in a substep use the same incoming states.
\item
  Samples full cluster-factor boundary rates before refinement, denoted \(r_k^-\).
\item
  Accumulates an interval estimate
  \(\widehat I_k=\widehat I_{k-1}+\tfrac12(r_{k-1}^++r_k^-)(t_k-t_{k-1})\).
\item
  Uses \(\|O\|_\infty[\widehat I_k+r_k^-(T-t_k)]\) and a local rate threshold to trigger at most one merge. Among positive-rate edges, it selects the largest feasible merge under the qubit ceiling.
\item
  Merges by a tensor product and site permutation, preserving the current global state. It recomputes all rates for the new partition, producing \(r_k^+\), and records the state, rates, observables, and partition at the same time.
\end{enumerate}

\texttt{cumulative\_residual\_estimates} stores \(\widehat I_k\) and
\texttt{compute\_cumulative\_bounds} uses it. Reintegrating only post-merge rates can discard part of the preceding interval and is therefore inappropriate. A blocked strongest edge no longer prevents a weaker feasible merge. Periodic two-site models retain their two explicitly declared ordered bonds; each is counted once.

\subsubsection{4.2 Certification boundary}\label{certification-boundary}

The sampled \(n_e\) measures the ideal self-consistent tangent field at the recorded state. The actual interpolated numerical velocity differs from that field during frozen substeps. The software does not bound this integration defect, quadrature error between output samples, floating-point error, or an initial mismatch accepted within input tolerance. Mean field uses RK4 with Hermiticity and trace corrections, not a positivity-preserving certified integrator. Numerical physicality must be checked for any selected run.

The sampled-bound utilities use an overflow-safe trapezoidal mean and raise
\texttt{NumericalRefusalError} when aggregation, integration or observable scaling
produces a nonfinite estimate. A refused streaming update preserves the last
accepted state. This is a numerical range check, not interval certification.
A positive reference error with a zero estimate is displayed as an infinite
error-to-estimate ratio, rather than a misleading zero ratio.

Thus \(\widehat B_O=\|O\|_\infty\widehat I\) is a sampled estimate of the analytic expression, not a validated upper bound for the implemented trajectory. \texttt{estimated\_target\_met} reports only whether this estimate meets \texttt{tol}. The result status remains \texttt{HEURISTIC\_UNCERTIFIED} whether that flag is true or false. A cluster ceiling, one merge per output sample, and a horizon extrapolation cannot enforce a requested tolerance.

Legacy names \texttt{CertificateTracker}, \texttt{certified\_bounds}, and
\texttt{verify\_bound\_honesty} are retained for compatibility. The latter compares matching time grids against a dense floating-point reference; a nonnegative sampled margin is an observation, not a proof.

\subsection{5. Reproduced numerical observations}\label{reproduced-numerical-observations}

The committed \texttt{review\_observations.json} is generated by
\texttt{scripts/reproduce\_review.py}. Reproduction uses open chains, output times
\texttt{np.linspace(0,\ 0.4,\ 9)}, and adaptive parameters
\texttt{tol=0.1,\ max\_bond=4,\ refine\_threshold=0.03}. TFIM has \(J=h=1\) and polarized \(+X\) initial state. XXZ has \(J=\Delta=1\), \(h=0.2\), and Néel initial state. The center \(ZZ\) observable and normalized staggered magnetization both have norm one.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}
  >{\raggedleft\arraybackslash}p{(\linewidth - 8\tabcolsep) * \real{0.2000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Model
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Observable
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Method
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
Max reference error
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedleft
Final sampled estimate
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
TFIM, \(N=4\) & Center \(ZZ\) & Mean field & 0.418559 & 2.400000 \\
TFIM, \(N=4\) & Center \(ZZ\) & Adaptive & 0.072469 & 0.300000 \\
XXZ, \(N=4\) & Staggered \(Z\) & Mean field & 1.044816 & 4.800000 \\
XXZ, \(N=4\) & Staggered \(Z\) & Adaptive & 0.155356 & 0.596622 \\
TFIM, \(N=6\) & Center \(ZZ\) & Mean field & 0.418330 & 4.000000 \\
TFIM, \(N=6\) & Center \(ZZ\) & Adaptive & 0.139181 & 1.400000 \\
\end{longtable}

All sampled margins in these six runs are nonnegative to \(10^{-12}\); tiny negative initial values arise from reference roundoff. Every adaptive final estimate exceeds the requested 0.1 target. The observed improvements are fixture-specific and compare different parameter budgets. No Pareto-optimality, uniform improvement, \(N=8\) benchmark, or formal certitude is asserted. The earlier unreproducible table and 24-fold reduction claim are replaced by these explicit observations.

The review also exercises the two-qubit all-\(Z\)-up TFIM on \([0,0.2]\) with a one-qubit ceiling. The repaired final sampled rate is approximately \(0.299596\), its two-point integral estimate is \(0.029960\), and the final reference \(ZZ\) error is \(0.00018447\). The previous implementation attached the initial zero rate to the final state and returned a zero estimate.

From the package root, with \texttt{code{[}dev,notebooks{]}} installed:

\begin{verbatim}
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/reproduce_review.py --check
python scripts/replay_notebook.py
python scripts/replay_notebook.py --from-notebook-dir
python verify_deposit.py --skip-lean
\end{verbatim}

The explicit \texttt{-\/-skip-lean} option reports a scoped check with Lean skipped. It is not a full formal verification result. The review environment and fresh test count are recorded in the review report and README.

\subsection{6. Lean proof scope and audit provenance}\label{lean-proof-scope-and-audit-provenance}

The preserved Lean project contains an abstract \texttt{OperatorSpace} whose carrier is unspecified. Its norm fields return \texttt{Nat} and its pairing returns \texttt{Int}. Hölder and propagator contractivity are hypotheses supplied to \texttt{DiscreteTrajectory}; local residual domination is also assumed. Those properties are not proved for concrete quantum matrices.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}
  >{\raggedright\arraybackslash}p{(\linewidth - 2\tabcolsep) * \real{0.5000}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Module
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Established statement in its declared model
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\texttt{Core} & Definitions of an abstract carrier and hypothesis predicates \\
\texttt{Duhamel} & Finite pairing-sum bound under supplied Hölder and contractivity \\
\texttt{LocalDecomposition} & Finite local-rate bound under supplied residual domination \\
\texttt{ErrorBound} & Conditional tolerance implication and monotonicity under pointwise smaller rates \\
\texttt{ShortTimeRate} & One-step identities for sums of natural-number rates \\
\texttt{AxiomAudit} & Commands that print logical axiom dependencies \\
\end{longtable}

There is no formal density-matrix model, continuous derivative or integral, proof that edge rates dominate the solver defect, or theorem that merging produces pointwise smaller future rates. Standard logical axiom dependencies do not enumerate mathematical hypotheses passed as parameters.

\texttt{lean4/axiom\_report.txt} is retained as a historical report. The 2026-10-02
repair did not rerun Lean. On 2026-10-11, a fresh build with the pinned Lean
4.34.0 toolchain and all 11 audit declarations passed: nine use only
\texttt{propext} and \texttt{Quot.sound}, and two use no axioms. This checks the abstract
conditional statements above; it does not supply their physical hypotheses.
The reproduction commands are:

\begin{verbatim}
cd lean4
lake build
lake env lean CAQD/AxiomAudit.lean
\end{verbatim}

The verifier performs both commands when Lean is not explicitly skipped, and rejects failed builds or \texttt{sorryAx}. See \texttt{lean4/README.md} for the precise scope and provenance.

\subsection{7. Limits and next validation steps}\label{limits-and-next-validation-steps}

The classical actual-defect bound is sound under its stated assumptions. It can be loose because it sums norms before integrating. For density trajectories it may be capped by the trivial observable bound \(2\|O\|_\infty\). A residual integral need not grow linearly forever; its behavior depends on the rates. The finite dense reconstruction used here has exponential memory cost even if cluster propagation is smaller.

A numerically certified implementation would need a validated continuous trajectory or enclosure, rigorous control of its actual integration defect, conservative residual quadrature, and floating-point enclosures. It would also need to account for accepted initial mismatch. A refined scheduler could retry failed targets or report resource exhaustion, but scheduling alone would not supply these missing bounds.

The stable claim ledger separates the classical propositions, numerical observations, conditional discrete Lean statements, and open implementation work. Packaging checks establish byte integrity and reproducibility scope; they do not approve publication or mathematical correctness.

\subsection{References}\label{references}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  R. Martinazzo and I. Burghardt, \emph{Local-in-Time Error in Variational Quantum Dynamics}, Physical Review Letters \textbf{124}, 150601 (2020). \href{https://doi.org/10.1103/PhysRevLett.124.150601}{doi:10.1103/PhysRevLett.124.150601}; \href{https://arxiv.org/abs/1907.00841}{arXiv:1907.00841}.
\item
  C. Zoufal, D. Sutter, and S. Woerner, \emph{Error Bounds for Variational Quantum Time Evolution}, Physical Review Applied \textbf{20}, 044059 (2023). \href{https://doi.org/10.1103/PhysRevApplied.20.044059}{doi:10.1103/PhysRevApplied.20.044059}; \href{https://arxiv.org/abs/2108.00022}{arXiv:2108.00022}.
\item
  J. Haegeman et al., \emph{Time-Dependent Variational Principle for Matrix Product States}, Physical Review Letters \textbf{107}, 070601 (2011). \href{https://doi.org/10.1103/PhysRevLett.107.070601}{doi:10.1103/PhysRevLett.107.070601}.
\item
  CODA Research Consortium, \emph{Finite Projection Obstruction and Retraction Calculus (PO-000)}, Research Atlas (2026). Mathematical background for the retraction and residual formulation. PO-033 applies the actual-defect estimate to ideal cluster-product trajectories; its sampled adaptive solver remains uncertified. The higher-product and scalar-cochain extension is PO-034, \emph{Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics}. These relationships do not establish a quantum-to-cochain dynamics map.
\end{enumerate}

\end{document}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/claim_ledger.yaml`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/claim_ledger.yaml`
- sha256: `f34658c457b0fbfc207cd4d6150e1b53483cf7081738008cc48e230b9daf1347`
- words: 814

```yaml
paper_id: certified_adaptive_quantum_dynamics
title: Certified Adaptive Quantum Dynamics from Projection Residuals
authority_effect: None
date: '2026-10-11'
version: 1.0.1
review_scope: Conditional classical bounds; sampled numerical estimates; abstract discrete Lean statements.
  Fresh pinned Lean 4.34.0 build and 11 selected axiom reports; no numerical certificate.
claims:
- id: PO033-C1
  name: Conditional actual-defect observable bound
  claim_type: Classical theorem
  status: Classical derivation; numerical implementation uncertified
  statement: For finite-dimensional CPTP propagation and an absolutely continuous Hermitian density trajectory,
    observable error is at most ||O||_inf times initial trace-norm mismatch plus the integral of the actual
    dynamical defect. Edge rates substitute only when their embedded sum dominates that defect.
  manuscript_section: 3.1-3.2
  assumptions:
  - CPTP propagator; actual derivative defect
  - Matching initial states to omit the mismatch term
  - Ideal cluster-product projected equations for the local decomposition
  lean4_formalization:
    module: CAQD.LocalDecomposition
    theorems:
    - certificate_honesty
    - margin_nonnegative
    scope: Conditional abstract Nat/Int finite-sum bound with Holder, contractivity, and residual domination
      supplied as hypotheses; no density-matrix or continuous-time mechanization.
    audit_status: Historical report preserved; fresh Lean 4.34.0 build and 11 audit declarations passed 2026-10-11
  code_evidence:
    module: caqd.bounds
    functions:
    - compute_cumulative_bounds
    - verify_bound_honesty
    tests:
    - tests/test_review_regressions.py::test_merge_preserves_past_interval_estimate
    - tests/test_bounds.py::test_bound_honesty_kill_test_tfim
- id: PO033-C2
  name: Normalized retraction differential and algebraic product tangent
  claim_type: Classical proposition
  status: Domain-corrected derivation; finite numerical regressions
  statement: The differential of the normalized ambient extension preserves partial traces and is idempotent.
    Its restriction to traceless Hermitian inputs has the algebraic product tangent image. Geometric manifold
    identification requires full-rank density factors; the full ambient range also contains scaling.
  manuscript_section: 2.1-2.2
  assumptions:
  - Unit-trace factors
  - Trace-zero Hermitian variations for normalized tangent image
  - Full rank for the smooth density-manifold identification
  code_evidence:
    module: caqd.residuals
    functions:
    - retraction_tangent_projector
    - normal_projector
    - verify_lemma_5_3_tangent_isolation
    tests:
    - tests/test_residuals.py::test_tangent_projector_idempotence
    - tests/test_residuals.py::test_marginal_preservation
    - tests/test_review_regressions.py::test_rectangular_norm_witness_and_traceful_scaling_direction
- id: PO033-C3
  name: Schatten norm dual witness; separate tangent optimality
  claim_type: Classical proposition
  status: Norm witness only; best-projection claim withdrawn
  statement: A thin SVD gives a polar witness of the trace norm. Trace-norm best tangent approximation
    additionally requires real pairing annihilation of the tangent space; the marginal projector does
    not generally satisfy this requirement.
  manuscript_section: '2.3'
  assumptions:
  - Finite matrix; real trace pairing for a real tangent space
  code_evidence:
    module: caqd.residuals
    functions:
    - dual_witness_schatten1
    tests:
    - tests/test_residuals.py::test_schatten1_dual_witness_certification
    - tests/test_review_regressions.py::test_marginal_projector_is_not_a_trace_norm_best_approximation
    - tests/test_review_regressions.py::test_rectangular_norm_witness_and_traceful_scaling_direction
- id: PO033-C4
  name: Adaptive cluster-product numerical prototype
  claim_type: Algorithm and numerical observations
  status: HEURISTIC_UNCERTIFIED; requested tolerance not certified
  statement: The prototype samples full cluster-factor normal residuals at recorded times, integrates
    one-sided event rates, and selects a feasible positive-rate merge. In the causal envelope regime,
    cluster updates are filtered by the Lieb–Robinson causal cone velocity v_LR and graph distance to
    excitation sources (r <= v_LR * t + r_margin), preventing acausal cluster fusion and spacelike defect
    leakage while ensuring compatibility with formal no-signalling (LT-NS / NoSignalling.lean). It does
    not bound integration or quadrature error or enforce the requested tolerance.
  manuscript_section: 4-5
  assumptions:
  - Product initial state
  - Finite nondecreasing time grid
  - max_bond is a positive integer ceiling on cluster qubits
  - Causal envelope parameters (v_lr, source_sites, causal_margin) when causal filtering is active
  causal_envelope_extension:
    id: PO033-C4-LR
    name: Lieb-Robinson causal velocity filtering and acausal merge prevention
    statement: Filtering cluster candidate merges by Lieb-Robinson light cone bounds prevents acausal cluster fusion, linking adaptive dynamics to Cycle 007 formal no-signalling (LT-NS), discrete rotation generators (LT-A), and continuous U(1) transport (LT-U1).
    lean4_reference: lean4/quantum_mechanics/NoSignalling.lean
  lean4_formalization:
    module: CAQD.ErrorBound
    theorems:
    - certified_tolerance_satisfaction
    - refinement_monotonicity
    scope: Tolerance implication assumes the bound meets the target; monotonicity assumes pointwise smaller
      rates. Neither shows that the solver achieves those premises. Formal completions for LT-A, LT-U1, and LT-NS reside in lean4/quantum_mechanics (RotationGroups.lean, H011Circle.lean, NoSignalling.lean).
    audit_status: Historical report preserved; fresh Lean 4.34.0 build and 11 audit declarations passed 2026-10-11
  code_evidence:
    module: caqd.adaptive
    functions:
    - evolve_adaptive
    - _cluster_residual_rates
    - compute_edge_hop_distance
    - is_edge_in_causal_cone
    - evaluate_causal_envelope_metrics
    tests:
    - tests/test_review_regressions.py::test_residual_is_sampled_at_recorded_time
    - tests/test_review_regressions.py::test_full_cluster_residual_detects_hidden_boundary_correlation
    - tests/test_review_regressions.py::test_blocked_edge_does_not_prevent_other_merge
    - tests/test_review_regressions.py::test_cluster_updates_preserve_reflection_symmetry
    - tests/test_causal_adaptive_dynamics.py::test_causal_adaptive_simulation_prevents_acausal_merging
    - tests/test_causal_adaptive_dynamics.py::test_unmerged_clusters_outside_causal_cone_retain_marginal_invariance
  reproduction: scripts/reproduce_review.py --check
- id: PO033-C5
  name: Conditional short-time coefficient
  claim_type: Classical integral proposition
  status: Conditional continuity argument; no global observable tightness
  statement: For a continuous total residual rate r at zero, B_O(t)/t tends to ||O||_inf r(0). An O(t^2)
    remainder needs local Lipschitz regularity. Observable errors need not share the coefficient.
  manuscript_section: '3.3'
  assumptions:
  - Continuity for the limit
  - Local Lipschitz rate for the quadratic remainder
  lean4_formalization:
    module: CAQD.ShortTimeRate
    theorems:
    - single_step_rate
    - leading_linear_rate_matches_defect_sum
    scope: Nat one-step sum identities, not a real-time asymptotic limit.
    audit_status: Historical report preserved; fresh Lean 4.34.0 build and 11 audit declarations passed 2026-10-11
- id: PO033-C6
  name: Conditional matching/Pinsker total-correlation implication
  claim_type: Classical conditional proposition
  status: Explicit edge lower-bound premise; no solver or Lean evidence
  statement: If active exact evolved edge marginals independently satisfy D_e(t)>=nu*t-K*t^2, a matching
    and quantum Pinsker imply the stated extensive total-correlation lower bound for t<=nu/(2K). No global
    K=24*g^2 or bond-dimension lower bound is derived.
  manuscript_section: '3.4'
  assumptions:
  - Finite simple graph of maximum degree Delta>=1 with at least a*N edges
  - Fraction eta of edges with a common proven edge defect lower bound
  - nu>0, K>0, log base b>1

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/LICENSE`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/LICENSE`
- sha256: `41f97c383bec6cfbe9e0141029fc2b0153a9ffb600368dacf479c3315f7ff448`
- words: 172

```text
PO-033 — Certified Adaptive Quantum Dynamics from Projection Residuals
Dual license. Copyright (c) 2026 Jeremy H. Carroll & CODA Research Consortium.

Text and figures: Creative Commons Attribution 4.0 International (CC-BY-4.0).

  Covers certified_adaptive_quantum_dynamics.md
  and its rendered .tex and .pdf, the claim ledger and change log, and the prose in README.md.
  You may share and adapt for any purpose provided appropriate credit is given,
  a link to the license is supplied, and changes are indicated. No additional restrictions
  may be applied.

  Summary:    https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode

Code and notebooks: Apache License 2.0.

  Covers code/, jupyter_notebooks/ and lean4/.
  Licensed under the Apache License, Version 2.0. You may not use these files except in compliance
  with the License. Unless required by applicable law or agreed to in writing, software distributed
  under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
  either express or implied.

  Legal code: https://www.apache.org/licenses/LICENSE-2.0

This package authorizes nothing.
A license grants reuse rights. It is not a warranty that any mathematical claim in this package holds.

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/LICENSE-CODE`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/LICENSE-CODE`
- sha256: `71e9161cece9c292a405401b4d94b84ee84dd4bdf54a66da9e8adb78b8365497`
- words: 1414
- also_byte_identical:
  - `atlas/archive/100_cognitive_warfare/040_bell_positive_extensions_and_projection_residuals/LICENSE-CODE`

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to use, reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/MANIFEST.sha256`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/MANIFEST.sha256`
- sha256: `e4ae1bd69dccea84738ff5ac332d62ddb2b4cf833ac9bd61e3c2a4e38de51bec`
- words: 106

```text
18173e910e14ca7e84998e953d482e4a6d3ed4f20eefbf3e6b0788657ebecc0d  .zenodo.json
af1db0e57d7cc48e3887ecafec6137c2203474c61f0cff89f893f373a504caa9  certified_adaptive_quantum_dynamics.md
20735b37a7282fa8cc47d775e8c36fe03afc926526f3d427672cfb8e5488ab68  certified_adaptive_quantum_dynamics.pdf
86853d72238613af5377d2e84eaa6604ccb36c8c099c1ccad790e6814034d4f5  certified_adaptive_quantum_dynamics.tex
97e3ac273f853bd5b75cf2a213e834c35a05c0e90263822e7cd24d13eae66cd9  033_certified_adaptive_quantum_dynamics_change_log.md
ae52b390c10c568601c96945e09bb0674ae61d488c09d7a93178e63bce2f310a  033_certified_adaptive_quantum_dynamics_claim_ledger.md
41f97c383bec6cfbe9e0141029fc2b0153a9ffb600368dacf479c3315f7ff448  LICENSE
71e9161cece9c292a405401b4d94b84ee84dd4bdf54a66da9e8adb78b8365497  LICENSE-CODE
91ff6fbe2c9b2b41fe8017ce40f33de55b2aa8d4cf1a951b8c781ab289e4e6a3  README.md
f34658c457b0fbfc207cd4d6150e1b53483cf7081738008cc48e230b9daf1347  claim_ledger.yaml
098d86827ee15b6803cc663a0a73ac9b949e84e2b2e9f61df7a4389de86be380  code/caqd/__init__.py
7aa95fac936e32d2a07d43665bd3035595435b5352e4a971b4a678854c0a3dba  code/caqd/adaptive.py
cca2b054c7091d2ee071cb6940fcff65f20e213f95ee52d17e54c7fd4b8e0aab  code/caqd/bounds.py
22e0af8f683631d874e4bb40cb437c81236879c466adc4061a2525ea046220b1  code/caqd/dynamics.py
154a8090f3682e153c3da1f050896a2ba912566e0f440c9569482aa6f3dcd4ef  code/caqd/residuals.py
f727b7f0a4f437b1454418e84f7dcb00c52ef881ae7b91421b00c9a297a53619  code/caqd/spin_chains.py
25a5c363d31516ca1a2ad62a9af29b74e3a4214bc9287a265f2d414e70a0a860  code/pyproject.toml
5c86ff4cd176914163f618dd4c2ec2d5670a40ece7fd9506188a8fe90f991df5  code/tests/__init__.py
472b2ca6f73cdda6d3c323a297ebc731efa89d0d70437c918926a0c16211bad0  code/tests/conftest.py
e09bcd31e8b168b4ec1df022e3fb55d4b4613d9e31b48a28410f42bf59bf4e5d  code/tests/test_adaptive.py
7d2c8bedefcdfc0dba118748189bdc554d36a8b701b0e33d7651a9031e09c3c7  code/tests/test_bounds.py
42417b5e9fa14025828a840b085d8f382666e20b731f5f765063597e0e7f038a  code/tests/test_causal_adaptive_dynamics.py
d117f97142bf8875992958a21e5f998fd676a8f07862bdfe2824e5e7cae3477f  code/tests/test_coverage_edge_cases.py
ff5c87a6d2cc4fe08a516d1a759732e1bb7e0c018cfcc75fe75ba678e569a5ea  code/tests/test_dynamics.py
5da85c0bd20881aab9aee35db60e950b53b0bc31f2c6f0a53fb828acc6571d99  code/tests/test_e2e_scenarios.py
17e17e75c15e639dd5a207599456ab53e4ab5a6998670bfa8daef4ffc0c98bc5  code/tests/test_numerical_refusal.py
e4abd4a0575af122003c035454bb386f3181a760e271b293bfc9e89d5627909d  code/tests/test_release_integrity.py
23e58b49b4556b74545fcb3c5c5c45403e5437765cd030550d310fd750634bac  code/tests/test_residuals.py
d86546d4a718c299cc3592deb9e1a6fef8ddc25dd715472ec70b0c87774ee8fb  code/tests/test_review_regressions.py
ee3d0b18d325c016f84bf553f90733d8398c053c86fb8473528a8c8790908639  code/tests/test_spin_chains.py
4cb10e0db4c1e6da72c77614d1bbc39fd05b1231122c2811752b8f306176915c  jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb
231c527aacda2c5a40537247ee5e2190621d133426f6b59467a7d345031dc0f8  lean4/CAQD.lean
ed5746db29d264cca288c2ccb71a98d18fb11e1a4ab56247f9dc5f3d0bd03b62  lean4/CAQD/AxiomAudit.lean
16cf0740101afc06dc7a9d0390aa82b2f88eb4b3ca2f1ce6328ecfda60875df3  lean4/CAQD/Core.lean
07fa9b477c358d32fbe29fbe424a62c0cd1c8b029d66630bc318d1211766f844  lean4/CAQD/Duhamel.lean
0aee372254c7e3734202ff11248f31d3f5a949a8d318085c1b588083b4c67c7f  lean4/CAQD/ErrorBound.lean
27249facf6af37c727101ceda633d1449edb84f663fcdd9567b1fda741c70d15  lean4/CAQD/LocalDecomposition.lean
55994d4227a8d94fb4858951b6aa344faedb6073b5ab97af70629283bbda913b  lean4/CAQD/ShortTimeRate.lean
03fc3882f8dbfbf025711bff7e9cb68a0e13ee08014e4efa917bfb2c889a95f8  lean4/README.md
b8c2198cfc8679cd779f846d5c0d5efb2631f33080e9f7bde5b81f905ea4f2ce  lean4/axiom_report.txt
427ed50f9b92e33ed4e0110a77abf6b14e16a6dc25cb4e15a0915cecb9ac2cce  lean4/lake-manifest.json
9ff2e6250fa2fdedcf9006f8c77f084cd9239a292ad000c298c8e1f2699a500a  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
2ff176d177091045a8d6209c67d19dd041176e4426cefedf54e2fa00e9c345b4  review_observations.json
cc7871d612ce722c10d2a31b92fd7be43ea3735eccf8d5e0afe6c36047cf4313  review_report.md
dd2362d42b1b059d0e3cd14a3c3ed0aacf89a307f642c251b019bc239c876aa5  scripts/build_paper_artifacts.py
61d49d3e15ea46f111386c2a455e4aff25e94059c41e49449f4d578c3914a6ea  scripts/obstruction-preamble.tex
69bf383930edd9a4da7ef0ce5024a807e9da717ed48fc6de068ec8e8b746a897  scripts/rebuild_release.py
14d1baad2db15ea7fc741d259ff7cd7407da082c79b438356a6cbad66acbf926  scripts/replay_notebook.py
8a404f7e648590a33575f53828db9f9f2540c410b51000f8beba7b2f70f7f891  scripts/reproduce_review.py
ba59b92102ffcc1cbe11f3b2c7dd09f3bb5c81736de0b41a18c01e389c124d9c  tools/rebuild_release.py
bffc6cb6ee3cc6e2236f48088e61903d073bd9b420883e5e866580c0bc682efa  verify_deposit.py
ea31f3b81a742344b1a25c1fbf9ff164c3926c5438c2e061b6008a38346e8583  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/README.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/README.md`
- sha256: `91ff6fbe2c9b2b41fe8017ce40f33de55b2aa8d4cf1a951b8c781ab289e4e6a3`
- words: 678

```markdown
# PO-033: Adaptive Quantum Dynamics from Projection Residuals

The historical directory name says certified. The numerical prototype status is `HEURISTIC_UNCERTIFIED`. C2's algebraic idempotence and C3's regression counterexample are the proved part of the ledger. A certified trajectory would need validated integration, actual-defect control, conservative quadrature, and floating-point enclosures. Those are not in this package.

Jeremy H. Carroll & CODA Research Consortium. Updated 2026-10-11;
version 1.0.1. This is a research preprint package, not a published
Zenodo record. The historical title is retained for traceability.

The manuscript gives a conditional classical bound using the **actual**
trajectory defect and an initial mismatch term. Its edge form applies to ideal
product/cluster-product projected dynamics. The numerical prototype samples that
ideal tangent residual while integrating approximately; it does not bound
integration or quadrature error or enforce a requested tolerance. Its status is
`HEURISTIC_UNCERTIFIED`. `max_bond` means a ceiling on cluster qubits.

The review repaired residual/state timing, full cluster-factor sensing,
one-sided merge accounting, feasible merge selection, cluster-order bias,
periodic two-site bond counting, time origins, density/grid validation, and
rectangular norm witnesses. A regression shows that a norm witness alone does
not establish a best tangent projection. See `review_report.md` for results
and `review_observations.json` for six fully parameterized numerical runs.

Fresh review suite: **136 passed**, **99.01% statement coverage** (710 statements,
7 missed; 95% enforced). Coverage measures exercised source, not a theorem proof.

## Install and verify

Requires Python 3.10 or later. From this directory:

~~~bash
python -m pip install -e './code[dev,notebooks]'
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verify_deposit.py --skip-lean
~~~

The verifier checks both metadata files, six ledger IDs and actual evidence
definitions, the full pytest suite with **at least 95%** statement coverage,
every declared hash, exact ZIP inventory and contents, manuscript digest
association in TeX/PDF, numerical observations, and notebook code-cell replay
from both supported directories. Poppler's `pdfinfo` is needed for the
PDF association check. The explicit Lean skip appears in the result.

For the fresh conditional Lean checks, install the pinned toolchain and run:

~~~bash
python verify_deposit.py
~~~

This runs `lake build` and the axiom audit. Both passed on 2026-10-11
with pinned Lean 4.34.0: 11 declarations, using only `propext`/`Quot.sound`
or no axioms. The proof sources and historical report are preserved, and
`lean4/README.md` states their abstract Nat/Int scope. They do not
mechanize the continuous analytic result or establish solver tolerance satisfaction.

For just the Python suite:

~~~bash
cd code
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -m pytest -q -p no:cacheprovider --cov=caqd --cov-report=term-missing --cov-fail-under=95
~~~

The sampled-bound utilities refuse nonfinite derived estimates and preserve a
streaming accumulator on refusal. Large finite trapezoids avoid intermediate
sum overflow; zero estimates with positive reference error show an infinite
ratio. These checks add no numerical-certification claim.

## Numerical reproduction

From the package root:

~~~bash
python scripts/reproduce_review.py --check
python scripts/replay_notebook.py
python scripts/replay_notebook.py --from-notebook-dir
~~~

The notebook contains editable Python parameters and plots; it has no slider
widgets. Committed outputs are cleared to prevent stale plots from being
mistaken for new evidence. Headless replay executes its code cells and
assertions, not a live Jupyter UI. All reference comparisons are floating-point
observations, not mathematical certification.

## Rebuild manuscript and release

The Markdown manuscript is canonical. Pandoc and XeLaTeX are needed to rebuild
its TeX/PDF. The builder records its source digest and uses a fixed review-date
epoch. Inspect the rendered pages after any content change.

~~~bash
python scripts/build_paper_artifacts.py
python scripts/rebuild_release.py
python scripts/rebuild_release.py --check
~~~

The existing archive filename `certified_adaptive_quantum_dynamics_2026-10-01.zip`
and deterministic ZIP timestamp are retained; the reviewed contents and
metadata date are 2026-10-11 (version 1.0.1). The archive includes payload plus both manifests
and excludes the outer ZIP itself, caches, and transient scratch. The retained
LaTeX log and auxiliary files document the manuscript build.
Rebuilding never publishes to Zenodo.

After extracting the ZIP, enter its `certified_adaptive_quantum_dynamics`
directory and use:

~~~bash
python verify_deposit.py --extracted --skip-lean
~~~

This checks the extracted payload and explicitly omits the outer archive check.
Loose and archive payload inventories must otherwise match exactly. Metadata
and byte integrity checks are not publication sign-off.

## Licenses

Text, figures, and documentation: CC-BY-4.0 (`LICENSE`). Code, notebook,
tooling, and Lean sources: Apache-2.0 (`LICENSE-CODE`). Both deposit metadata
files agree with these existing license files and the package version.

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/review_observations.json`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/review_observations.json`
- sha256: `2ff176d177091045a8d6209c67d19dd041176e4426cefedf54e2fa00e9c345b4`
- words: 231

```json
{
  "certificate_status": "HEURISTIC_UNCERTIFIED",
  "configuration": {
    "times": [
      0.0,
      0.05,
      0.1,
      0.15000000000000002,
      0.2,
      0.25,
      0.30000000000000004,
      0.35000000000000003,
      0.4
    ],
    "adaptive_tol": 0.1,
    "cluster_ceiling_qubits": 4,
    "refine_threshold": 0.03,
    "TFIM": {
      "J": 1,
      "h": 1,
      "initial": "polarized_x"
    },
    "XXZ": {
      "J": 1,
      "delta": 1,
      "h": 0.2,
      "initial": "neel"
    },
    "periodic": false
  },
  "rows": [
    {
      "model": "TFIM",
      "N": 4,
      "observable": "C_mid",
      "method": "mean_field",
      "max_reference_error": 0.4185590672005607,
      "final_sampled_estimate": 2.3999999999999995,
      "min_sampled_margin": -1.5959455978986625e-16,
      "sampled_margin_nonnegative": true,
      "final_clusters": null,
      "estimated_target_met": null
    },
    {
      "model": "TFIM",
      "N": 4,
      "observable": "C_mid",
      "method": "adaptive",
      "max_reference_error": 0.07246891202765082,
      "final_sampled_estimate": 0.29999999999999993,
      "min_sampled_margin": -1.5959455978986625e-16,
      "sampled_margin_nonnegative": true,
      "final_clusters": [
        [
          0,
          1,
          2,
          3
        ]
      ],
      "estimated_target_met": false
    },
    {
      "model": "XXZ",
      "N": 4,
      "observable": "M_stag",
      "method": "mean_field",
      "max_reference_error": 1.0448156401490492,
      "final_sampled_estimate": 4.8,
      "min_sampled_margin": -1.9984014443252818e-15,
      "sampled_margin_nonnegative": true,
      "final_clusters": null,
      "estimated_target_met": null
    },
    {
      "model": "XXZ",
      "N": 4,
      "observable": "M_stag",
      "method": "adaptive",
      "max_reference_error": 0.15535568218036544,
      "final_sampled_estimate": 0.5966221938749097,
      "min_sampled_margin": -1.9984014443252818e-15,
      "sampled_margin_nonnegative": true,
      "final_clusters": [
        [
          0,
          1,
          2,
          3
        ]
      ],
      "estimated_target_met": false
    },
    {
      "model": "TFIM",
      "N": 6,
      "observable": "C_mid",
      "method": "mean_field",
      "max_reference_error": 0.41833034614971887,
      "final_sampled_estimate": 4.0,
      "min_sampled_margin": -8.847089727481716e-16,
      "sampled_margin_nonnegative": true,
      "final_clusters": null,
      "estimated_target_met": null
    },
    {
      "model": "TFIM",
      "N": 6,
      "observable": "C_mid",
      "method": "adaptive",
      "max_reference_error": 0.13918123297112045,
      "final_sampled_estimate": 1.4000000000000021,
      "min_sampled_margin": -8.847089727481716e-16,
      "sampled_margin_nonnegative": true,
      "final_clusters": [
        [
          0,
          1,
          2,
          3
        ],
        [
          4,
          5
        ]
      ],
      "estimated_target_met": false
    }
  ],
  "counterexamples": {
    "two_qubit_final_rate": 0.2995964410743472,
    "two_qubit_final_sampled_estimate": 0.02995964410743472,
    "two_qubit_reference_ZZ_error": 0.0001844703494793265,
    "bell_boundary_site_marginal_rate": 0.0,
    "bell_boundary_full_cluster_rate": 1.9999999999999996
  },
  "recorded_environment": {
    "python": "3.12.14",
    "numpy": "2.5.3",
    "scipy": "1.18.1",
    "caqd": "1.0.0"
  }
}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/review_report.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/review_report.md`
- sha256: `cc7871d612ce722c10d2a31b92fd7be43ea3735eccf8d5e0afe6c36047cf4313`
- words: 844

```markdown
# PO-033 in-place repair review

Reviewed 2026-10-02. The local review started from main commit
`f421aea24666bfd77b9cb5dba7aff00988db0cbc`; package tree
`90d2b9dfd10ca2c9bc4203b7f4f9c460081fbf44`.
Every downloaded original file was checked against its Git blob SHA before edits.
The package was unchanged when checked against newer main
`2548dc15be9f95c6bb4be6fcb0b1077be05528b6`.
Changes are limited to this package. Existing version 1.0.0 and archive name are
retained. No Zenodo publication or PR merge is part of this repair.

## Baseline findings and repairs

| Finding | Evidence | Repair |
|:--|:--|:--|
| Final residual attached to the previous state | Two-qubit all-up TFIM, times 0 and 0.2, one-qubit ceiling: reported final rate and integral zero despite recomputed rate about 0.30 and nonzero reference ZZ error | Propagate first, then sense and record the same time |
| Site marginals miss internally correlated cluster boundaries | Bell pair on sites 0,1 and a mixed qubit on site 2 with Z1Z2: site-marginal rate zero, full-factor rate two | Embed each edge on its full adjacent cluster factors |
| Merge could erase prior interval contributions | Post-merge outgoing rate zero at an endpoint with a positive incoming rate | Store incoming/outgoing rates and accumulated interval estimates |
| Blocked edge and order bias | Strongest infeasible edge could hide another merge; effective Hamiltonians read already updated neighbors | Select among feasible edges; construct all substep Hamiltonians from the same incoming states |
| Periodic bond and basis-order errors | Periodic N=2 has two declared ordered bonds; cluster input order defines a tensor basis | Match ordered terms once; permute densities when canonicalizing cluster site order |
| Input and time-grid mismatch | Invalid density matrices and nonfinite/decreasing grids could be accepted; exact and approximate solvers used different origins | Validate domains, use the first sample as initial time, and require identical reference grids |
| Geometric and witness claims overstated | The three-term differential belongs to a normalized ambient extension; an explicit norm witness does not annihilate the tangent | Correct domains and add a best-approximation counterexample |
| Metadata/ledger/PDF/ZIP contradicted scope correction | Loose hashes passed, but archive check failed on the manuscript; old PDF and descriptions retained certification claims | Align the current manuscript, six claim IDs, metadata, notebook, rendered artifacts, and release contents |
| Release verification ignored declared digests and missing ZIP members | Prior archive loop checked only members that existed and did not compare manifest digest values | Validate exact inventories, all hashes, member uniqueness and canonical metadata, and every archived byte |

Before repair the suite passed **41 tests, 98.17% statement coverage**. The loose
checksum inventory also passed. Neither result detected the counterexamples.
The original release check failed on stale manuscript bytes.

## Fresh validation

- **136 tests passed; 99.01% statement coverage**: 710 statements, 7 misses,
  with a 95% threshold enforced. The suite includes the solver counterexamples,
  density/time-domain checks, norm-witness counterexample, and 23 release and
  evidence-association negative controls.
- Six numerical reference comparisons are recorded in
  `review_observations.json`. Reproduction checks rtol $10^{-10}$ and
  atol $10^{-12}$. The adaptive estimate exceeds the 0.1 target in all three
  nine-sample runs. These are fixture-specific observations, not uniform
  bounds or equal-budget performance comparisons.
- The reviewer notebook has **7 code cells**, cleared committed outputs, and
  physicality/assertion checks for its selected fixture. Headless replay runs
  from both the package and notebook directories. It does not test live widgets.
- The canonical manuscript has a rebuilt **7-page PDF** and associated TeX.
  All pages were rendered and inspected; the equations and tables were also
  inspected at full render size. The build reported no missing glyphs or
  overfull lines. Two same-environment rebuilds yielded identical PDF bytes.
  Both artifacts carry the current manuscript SHA256 association marker.
- The release checker enforces payload/manifest/ZIP inventory and bytes. The
  same scoped verifier is used for loose files and extracted archive payload.
  Byte integrity and source association do not establish mathematical truth.
- **Fresh Lean verification was unavailable.** The toolchain pin, proof sources,
  lockfile, and historical axiom report remain unchanged. The explicit
  `--skip-lean` mode reports the skipped build/audit. The default verifier
  requires both a fresh Lake build and axiom audit; unavailable Lean fails that
  requirement.

The final release check and archive extraction commands are:

~~~bash
python scripts/rebuild_release.py --check
python verify_deposit.py --skip-lean
# Within the extracted certified_adaptive_quantum_dynamics directory:
python verify_deposit.py --extracted --skip-lean
~~~

The payload inventory and checksums in the committed manifests identify the
exact reviewed files. The ZIP includes those payloads and both manifests,
excluding its own outer file and build/cache output.

## Environment and remaining limits

Python 3.12.14, NumPy 2.5.3, SciPy 1.18.1, pytest 8.3.5, pytest-cov 7.1.0,
coverage 7.16.2, PyYAML 6.0.3, and Matplotlib 3.11.2. Numerical commands use one
BLAS/OpenMP thread. Typesetting used Pandoc 3.1.3 and TeX Live 2023 XeLaTeX;
inspection used Poppler.

The solver remains `HEURISTIC_UNCERTIFIED`: sampled ideal tangent
residuals do not enclose actual integration or quadrature error. The classical
actual-defect theorem is conditional; the Lean model is an abstract Nat/Int
finite-sum analogue with mathematical premises passed as hypotheses. The
correlation implication additionally assumes a common exact-edge defect lower
bound. These limitations are stated where the claims appear, in both metadata
descriptions, and in the ledgers.


```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/SHA256SUMS`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/SHA256SUMS`
- sha256: `6c091b8b2885c207ed1c1d35a4f632de998db874094d7f10f345da5025068dea`
- words: 108

```text
18173e910e14ca7e84998e953d482e4a6d3ed4f20eefbf3e6b0788657ebecc0d  .zenodo.json
af1db0e57d7cc48e3887ecafec6137c2203474c61f0cff89f893f373a504caa9  certified_adaptive_quantum_dynamics.md
20735b37a7282fa8cc47d775e8c36fe03afc926526f3d427672cfb8e5488ab68  certified_adaptive_quantum_dynamics.pdf
86853d72238613af5377d2e84eaa6604ccb36c8c099c1ccad790e6814034d4f5  certified_adaptive_quantum_dynamics.tex
97e3ac273f853bd5b75cf2a213e834c35a05c0e90263822e7cd24d13eae66cd9  033_certified_adaptive_quantum_dynamics_change_log.md
ae52b390c10c568601c96945e09bb0674ae61d488c09d7a93178e63bce2f310a  033_certified_adaptive_quantum_dynamics_claim_ledger.md
41f97c383bec6cfbe9e0141029fc2b0153a9ffb600368dacf479c3315f7ff448  LICENSE
71e9161cece9c292a405401b4d94b84ee84dd4bdf54a66da9e8adb78b8365497  LICENSE-CODE
e4ae1bd69dccea84738ff5ac332d62ddb2b4cf833ac9bd61e3c2a4e38de51bec  MANIFEST.sha256
91ff6fbe2c9b2b41fe8017ce40f33de55b2aa8d4cf1a951b8c781ab289e4e6a3  README.md
f34658c457b0fbfc207cd4d6150e1b53483cf7081738008cc48e230b9daf1347  claim_ledger.yaml
098d86827ee15b6803cc663a0a73ac9b949e84e2b2e9f61df7a4389de86be380  code/caqd/__init__.py
7aa95fac936e32d2a07d43665bd3035595435b5352e4a971b4a678854c0a3dba  code/caqd/adaptive.py
cca2b054c7091d2ee071cb6940fcff65f20e213f95ee52d17e54c7fd4b8e0aab  code/caqd/bounds.py
22e0af8f683631d874e4bb40cb437c81236879c466adc4061a2525ea046220b1  code/caqd/dynamics.py
154a8090f3682e153c3da1f050896a2ba912566e0f440c9569482aa6f3dcd4ef  code/caqd/residuals.py
f727b7f0a4f437b1454418e84f7dcb00c52ef881ae7b91421b00c9a297a53619  code/caqd/spin_chains.py
25a5c363d31516ca1a2ad62a9af29b74e3a4214bc9287a265f2d414e70a0a860  code/pyproject.toml
5c86ff4cd176914163f618dd4c2ec2d5670a40ece7fd9506188a8fe90f991df5  code/tests/__init__.py
472b2ca6f73cdda6d3c323a297ebc731efa89d0d70437c918926a0c16211bad0  code/tests/conftest.py
e09bcd31e8b168b4ec1df022e3fb55d4b4613d9e31b48a28410f42bf59bf4e5d  code/tests/test_adaptive.py
7d2c8bedefcdfc0dba118748189bdc554d36a8b701b0e33d7651a9031e09c3c7  code/tests/test_bounds.py
42417b5e9fa14025828a840b085d8f382666e20b731f5f765063597e0e7f038a  code/tests/test_causal_adaptive_dynamics.py
d117f97142bf8875992958a21e5f998fd676a8f07862bdfe2824e5e7cae3477f  code/tests/test_coverage_edge_cases.py
ff5c87a6d2cc4fe08a516d1a759732e1bb7e0c018cfcc75fe75ba678e569a5ea  code/tests/test_dynamics.py
5da85c0bd20881aab9aee35db60e950b53b0bc31f2c6f0a53fb828acc6571d99  code/tests/test_e2e_scenarios.py
17e17e75c15e639dd5a207599456ab53e4ab5a6998670bfa8daef4ffc0c98bc5  code/tests/test_numerical_refusal.py
e4abd4a0575af122003c035454bb386f3181a760e271b293bfc9e89d5627909d  code/tests/test_release_integrity.py
23e58b49b4556b74545fcb3c5c5c45403e5437765cd030550d310fd750634bac  code/tests/test_residuals.py
d86546d4a718c299cc3592deb9e1a6fef8ddc25dd715472ec70b0c87774ee8fb  code/tests/test_review_regressions.py
ee3d0b18d325c016f84bf553f90733d8398c053c86fb8473528a8c8790908639  code/tests/test_spin_chains.py
4cb10e0db4c1e6da72c77614d1bbc39fd05b1231122c2811752b8f306176915c  jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb
231c527aacda2c5a40537247ee5e2190621d133426f6b59467a7d345031dc0f8  lean4/CAQD.lean
ed5746db29d264cca288c2ccb71a98d18fb11e1a4ab56247f9dc5f3d0bd03b62  lean4/CAQD/AxiomAudit.lean
16cf0740101afc06dc7a9d0390aa82b2f88eb4b3ca2f1ce6328ecfda60875df3  lean4/CAQD/Core.lean
07fa9b477c358d32fbe29fbe424a62c0cd1c8b029d66630bc318d1211766f844  lean4/CAQD/Duhamel.lean
0aee372254c7e3734202ff11248f31d3f5a949a8d318085c1b588083b4c67c7f  lean4/CAQD/ErrorBound.lean
27249facf6af37c727101ceda633d1449edb84f663fcdd9567b1fda741c70d15  lean4/CAQD/LocalDecomposition.lean
55994d4227a8d94fb4858951b6aa344faedb6073b5ab97af70629283bbda913b  lean4/CAQD/ShortTimeRate.lean
03fc3882f8dbfbf025711bff7e9cb68a0e13ee08014e4efa917bfb2c889a95f8  lean4/README.md
b8c2198cfc8679cd779f846d5c0d5efb2631f33080e9f7bde5b81f905ea4f2ce  lean4/axiom_report.txt
427ed50f9b92e33ed4e0110a77abf6b14e16a6dc25cb4e15a0915cecb9ac2cce  lean4/lake-manifest.json
9ff2e6250fa2fdedcf9006f8c77f084cd9239a292ad000c298c8e1f2699a500a  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
2ff176d177091045a8d6209c67d19dd041176e4426cefedf54e2fa00e9c345b4  review_observations.json
cc7871d612ce722c10d2a31b92fd7be43ea3735eccf8d5e0afe6c36047cf4313  review_report.md
dd2362d42b1b059d0e3cd14a3c3ed0aacf89a307f642c251b019bc239c876aa5  scripts/build_paper_artifacts.py
61d49d3e15ea46f111386c2a455e4aff25e94059c41e49449f4d578c3914a6ea  scripts/obstruction-preamble.tex
69bf383930edd9a4da7ef0ce5024a807e9da717ed48fc6de068ec8e8b746a897  scripts/rebuild_release.py
14d1baad2db15ea7fc741d259ff7cd7407da082c79b438356a6cbad66acbf926  scripts/replay_notebook.py
8a404f7e648590a33575f53828db9f9f2540c410b51000f8beba7b2f70f7f891  scripts/reproduce_review.py
ba59b92102ffcc1cbe11f3b2c7dd09f3bb5c81736de0b41a18c01e389c124d9c  tools/rebuild_release.py
bffc6cb6ee3cc6e2236f48088e61903d073bd9b420883e5e866580c0bc682efa  verify_deposit.py
ea31f3b81a742344b1a25c1fbf9ff164c3926c5438c2e061b6008a38346e8583  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/zenodo_metadata.json`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/zenodo_metadata.json`
- sha256: `ea31f3b81a742344b1a25c1fbf9ff164c3926c5438c2e061b6008a38346e8583`
- words: 213

```json
{
  "title": "Certified Adaptive Quantum Dynamics from Projection Residuals",
  "upload_type": "publication",
  "publication_type": "preprint",
  "description": "<p>Reviewed research preprint with a classical conditional actual-defect observable bound, a domain-corrected product retraction differential, and a finite cluster-product numerical prototype. Initial mismatch and the premises for an edge decomposition are explicit. The Python solver samples ideal tangent residuals but does not certify numerical integration, quadrature, or requested tolerance; its status is HEURISTIC_UNCERTIFIED. Six reproducible TFIM/XXZ reference comparisons are provided. Lean sources establish conditional abstract Nat/Int finite-sum inequalities with supplied Holder, contractivity, and residual-domination hypotheses, not continuous-time density-matrix analysis. The stored axiom report is historical; a fresh pinned Lean 4.34.0 build and all 11 selected audit declarations passed on 2026-10-11, retaining that conditional scope. Sampled-bound utilities refuse nonfinite derived estimates; this adds no numerical-certification claim. Text and figures are CC-BY-4.0 (LICENSE); code, notebooks, tooling, and Lean sources are Apache-2.0 (LICENSE-CODE).</p>",
  "creators": [
    {
      "name": "Carroll, Jeremy H.",
      "affiliation": "Independent Researcher"
    },
    {
      "name": "CODA Research Consortium",
      "affiliation": "CODA Project"
    }
  ],
  "access_right": "open",
  "license": "cc-by-4.0",
  "keywords": [
    "quantum-simulation",
    "product-mean-field",
    "projection-obstruction",
    "conditional-error-bounds",
    "cluster-dynamics",
    "lean4",
    "spin-chains"
  ],
  "publication_date": "2026-10-11",
  "version": "1.0.1",
  "language": "eng",
  "rights": [
    {
      "id": "cc-by-4.0",
      "description": "Manuscript, figures, and documentation (LICENSE)."
    },
    {
      "id": "apache-2.0",
      "description": "Source code, Lean sources, notebooks, and release tooling (LICENSE-CODE)."
    }
  ]
}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/pyproject.toml`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/code/pyproject.toml`
- sha256: `25a5c363d31516ca1a2ad62a9af29b74e3a4214bc9287a265f2d414e70a0a860`
- words: 120

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "caqd"
version = "1.0.1"
description = "Finite cluster-product dynamics with sampled, uncertified residual estimates"
readme = {text = "Finite adaptive quantum dynamics research prototype", content-type = "text/plain"}
license = { text = "Apache-2.0" }
authors = [{ name = "Jeremy H. Carroll" }, { name = "CODA Research Consortium" }]
requires-python = ">=3.10"
dependencies = [
    "pyyaml>=6",
    "pytest-xdist>=3",
    "numpy>=1.24.0",
    "scipy>=1.10.0",
]

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
]
notebooks = [
    "jupyter>=1.0.0",
    "ipywidgets>=8.0.0",
    "matplotlib>=3.7.0",
]

[tool.setuptools.packages.find]
where = ["."]
include = ["caqd*"]

[tool.pytest.ini_options]
testpaths = ["tests"]
pythonpath = ["."]
addopts = "-v"

[tool.coverage.run]
source = ["caqd"]
omit = ["*/tests/*", "*/__pycache__/*"]

[tool.coverage.report]
fail_under = 95
show_missing = true
skip_empty = true

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/jupyter_notebooks/001_reviewer_adaptive_quantum.ipynb`
- sha256: `4cb10e0db4c1e6da72c77614d1bbc39fd05b1231122c2811752b8f306176915c`
- words: 1194

```text
{
  "cells": [
    {
      "cell_type": "markdown",
      "id": "1fa9e729",
      "metadata": {},
      "source": [
        "# Reviewer notebook: cluster-product dynamics\n",
        "\n",
        "The historical CAQD title is retained. This notebook explores sampled residual estimates and dense numerical reference errors. The analytic actual-defect bound is conditional; these runs are **HEURISTIC_UNCERTIFIED** and do not bound numerical integration or quadrature error.\n",
        "\n",
        "The product retraction differential is marginal preserving on the stated domain. Its norm witness does not establish best tangent approximation. See manuscript sections 2-4 and the claim ledger.\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "b5a7d5c4",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:41.504796Z",
          "iopub.status.busy": "2026-10-01T15:23:41.503898Z",
          "iopub.status.idle": "2026-10-01T15:23:51.934845Z",
          "shell.execute_reply": "2026-10-01T15:23:51.932682Z"
        }
      },
      "outputs": [],
      "source": [
        "import sys\n",
        "from pathlib import Path\n",
        "\n",
        "# Add production code directory to path\n",
        "paper_root = next((p for p in [Path.cwd(), *Path.cwd().parents] if (p / \"code/caqd/__init__.py\").is_file()), None)\n",
        "if paper_root is None:\n",
        "    raise RuntimeError(\"Run from the package root or its notebook directory\")\n",
        "code_dir = str(paper_root / \"code\")\n",
        "if code_dir not in sys.path:\n",
        "    sys.path.insert(0, code_dir)\n",
        "\n",
        "import numpy as np\n",
        "import matplotlib.pyplot as plt\n",
        "\n",
        "# Production CAQD imports\n",
        "from caqd.spin_chains import (\n",
        "    TFIMChain,\n",
        "    XXZChain,\n",
        "    neel_state,\n",
        "    polarized_x_state,\n",
        "    staggered_magnetization,\n",
        "    center_correlation,\n",
        "    transverse_magnetization,\n",
        "    operator_norm,\n",
        ")\n",
        "from caqd.dynamics import evolve_exact, evolve_mean_field\n",
        "from caqd.adaptive import evolve_adaptive\n",
        "from caqd.bounds import verify_bound_honesty, compute_cumulative_bounds\n",
        "\n",
        "print(\"CAQD package loaded successfully from:\", code_dir)\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "metadata": {},
      "outputs": [],
      "source": [
        "# Algebraic differential identity at unit-trace full-rank factors.\n",
        "from caqd.residuals import retraction_tangent_projector\n",
        "a, b = np.diag([0.8, 0.2]), np.diag([0.7, 0.3])\n",
        "z = np.diag([1, 0, 0, -1]).astype(complex)\n",
        "pz = retraction_tangent_projector(a, b, z)\n",
        "assert np.allclose(retraction_tangent_projector(a, b, pz), pz)\n",
        "assert np.allclose(pz.reshape(2,2,2,2).trace(axis1=1, axis2=3), z.reshape(2,2,2,2).trace(axis1=1, axis2=3))\n"
      ]
    },
    {
      "cell_type": "markdown",
      "id": "67552112",
      "metadata": {},
      "source": [
        "### Editable parameters\n",
        "Change the Python arguments below to select TFIM/XXZ, chain size, observable, and heuristic target. There are no slider widgets. The baseline uses a nonzero center-correlation error; max_bond is a cluster-qubit ceiling.\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "3d0e289a",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:51.939249Z",
          "iopub.status.busy": "2026-10-01T15:23:51.938149Z",
          "iopub.status.idle": "2026-10-01T15:23:52.600812Z",
          "shell.execute_reply": "2026-10-01T15:23:52.599128Z"
        }
      },
      "outputs": [],
      "source": [
        "def run_simulation(model_name=\"TFIM\", N=4, J=1.0, field=1.0, obs_name=\"C_mid\", tol=0.1, t_max=0.4):\n",
        "    \"\"\"Execute exact, mean-field, and adaptive CAQD simulations.\"\"\"\n",
        "    times = np.linspace(0.0, t_max, 25)\n",
        "    \n",
        "    # Instantiate Model\n",
        "    if model_name == \"TFIM\":\n",
        "        model = TFIMChain(num_sites=N, J=J, h=field)\n",
        "        rho0 = polarized_x_state(N)\n",
        "    else:\n",
        "        model = XXZChain(num_sites=N, J=J, delta=1.0, h=field)\n",
        "        rho0 = neel_state(N)\n",
        "        \n",
        "    # Select Observable\n",
        "    if obs_name == \"M_stag\":\n",
        "        obs = staggered_magnetization(N)\n",
        "    elif obs_name == \"C_mid\":\n",
        "        obs = center_correlation(N)\n",
        "    else:\n",
        "        obs = transverse_magnetization(N)\n",
        "        \n",
        "    obs_dict = {obs_name: obs}\n",
        "    \n",
        "    # Run exact unitary benchmark\n",
        "    exact_res = evolve_exact(model, rho0, times, obs_dict)\n",
        "    \n",
        "    # Run fixed product mean-field (chi=1)\n",
        "    mf_res = evolve_mean_field(model, rho0, times, obs_dict)\n",
        "    \n",
        "    # Run heuristic adaptive cluster dynamics (CAQD)\n",
        "    adapt_res = evolve_adaptive(model, rho0, obs_dict, times, tol=tol, max_bond=4, refine_threshold=0.03)\n",
        "    \n",
        "    # Compute bounds and verification report\n",
        "    mf_report = verify_bound_honesty(exact_res, mf_res, obs_dict)\n",
        "    adapt_report = verify_bound_honesty(exact_res, adapt_res, obs_dict)\n",
        "    \n",
        "    return {\n",
        "        \"times\": times,\n",
        "        \"model\": model,\n",
        "        \"obs_name\": obs_name,\n",
        "        \"obs\": obs,\n",
        "        \"exact_res\": exact_res,\n",
        "        \"mf_res\": mf_res,\n",
        "        \"adapt_res\": adapt_res,\n",
        "        \"mf_report\": mf_report[obs_name],\n",
        "        \"adapt_report\": adapt_report[obs_name],\n",
        "    }\n",
        "\n",
        "# Execute baseline run\n",
        "sim_data = run_simulation(model_name=\"TFIM\", N=4, J=1.0, field=1.0, obs_name=\"C_mid\", tol=0.1, t_max=0.4)\n",
        "print(\"Simulation complete. Exact, Mean-Field, and Adaptive trajectories ready for inspection.\")\n",
        "\n",
        "# Numerical regression observations, not certification.\n",
        "assert sim_data[\"adapt_res\"].metadata[\"certificate_status\"] == \"HEURISTIC_UNCERTIFIED\"\n",
        "assert np.all(np.diff(sim_data[\"adapt_report\"].certified_bounds) >= -1e-12)\n",
        "assert sim_data[\"mf_report\"].true_errors.max() > 0.1\n",
        "for result in [sim_data[\"exact_res\"], sim_data[\"mf_res\"], sim_data[\"adapt_res\"]]:\n",
        "    for rho in result.states:\n",
        "        assert np.allclose(rho, rho.conj().T, atol=1e-10)\n",
        "        assert np.isclose(np.trace(rho), 1, atol=1e-10)\n",
        "        assert np.linalg.eigvalsh(rho).min() >= -1e-10\n",
        "print(\"Adaptive estimated target met:\", sim_data[\"adapt_res\"].metadata[\"estimated_target_met\"])\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "2710a512",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:52.605690Z",
          "iopub.status.busy": "2026-10-01T15:23:52.605182Z",
          "iopub.status.idle": "2026-10-01T15:23:53.455861Z",
          "shell.execute_reply": "2026-10-01T15:23:53.454246Z"
        }
      },
      "outputs": [],
      "source": [
        "# Plot 1: Observable Trajectories\n",
        "times = sim_data[\"times\"]\n",
        "obs_name = sim_data[\"obs_name\"]\n",
        "exact_exp = sim_data[\"exact_res\"].expectation(obs_name)\n",
        "mf_exp = sim_data[\"mf_res\"].expectation(obs_name)\n",
        "adapt_exp = sim_data[\"adapt_res\"].expectation(obs_name)\n",
        "\n",
        "plt.figure(figsize=(8, 5))\n",
        "plt.plot(times, exact_exp, \"k-\", linewidth=2.5, label=r\"Dense unitary reference\")\n",
        "plt.plot(times, mf_exp, \"r--\", linewidth=2, label=r\"Product Mean-Field ($\\chi=1$)\")\n",
        "plt.plot(times, adapt_exp, \"b-.\", linewidth=2, label=r\"Adaptive prototype\")\n",
        "plt.xlabel(\"Time $t$\", fontsize=12)\n",
        "plt.ylabel(f\"Expectation $\\\\langle {obs_name} \\\\rangle(t)$\", fontsize=12)\n",
        "plt.title(f\"Observable Dynamics: Exact vs Mean-Field vs Adaptive CAQD ({obs_name})\", fontsize=13)\n",
        "plt.legend(frameon=True, fontsize=11)\n",
        "plt.grid(True, linestyle=\":\", alpha=0.6)\n",
        "plt.tight_layout()\n",
        "plt.show()\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "fc58160b",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:53.460854Z",
          "iopub.status.busy": "2026-10-01T15:23:53.460304Z",
          "iopub.status.idle": "2026-10-01T15:23:53.889292Z",
          "shell.execute_reply": "2026-10-01T15:23:53.888778Z"
        }
      },
      "outputs": [],
      "source": [
        "# Plot 2: Sampled estimates and reference comparison\n",
        "mf_v = sim_data[\"mf_report\"]\n",
        "adapt_v = sim_data[\"adapt_report\"]\n",
        "\n",
        "plt.figure(figsize=(8, 5))\n",
        "plt.plot(times, mf_v.true_errors, \"r-\", label=r\"Mean-field reference error $|\\Delta O(t)|$\")\n",
        "plt.plot(times, mf_v.certified_bounds, \"r--\", alpha=0.7, label=r\"Mean-field sampled estimate $B_O^{MF}(t)$\")\n",
        "plt.plot(times, adapt_v.true_errors, \"b-\", label=r\"Adaptive reference error $|\\Delta O_{adapt}(t)|$\")\n",
        "plt.plot(times, adapt_v.certified_bounds, \"b--\", alpha=0.7, label=r\"Adaptive sampled estimate $B_O^{adapt}(t)$\")\n",
        "\n",
        "plt.xlabel(\"Time $t$\", fontsize=12)\n",
        "plt.ylabel(\"Reference error and sampled estimate\", fontsize=12)\n",
        "plt.title(\"Sampled estimates versus numerical reference errors\", fontsize=13)\n",
        "plt.legend(frameon=True, fontsize=10)\n",
        "plt.grid(True, linestyle=\":\", alpha=0.6)\n",
        "plt.tight_layout()\n",
        "plt.show()\n",
        "\n",
        "print(f\"Mean-Field Minimum Margin: {mf_v.min_margin:.6e} (Sampled margin nonnegative: {mf_v.is_honest})\")\n",
        "print(f\"Adaptive Minimum Margin:   {adapt_v.min_margin:.6e} (Sampled margin nonnegative: {adapt_v.is_honest})\")\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "7bea7a88",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:53.893219Z",
          "iopub.status.busy": "2026-10-01T15:23:53.893219Z",
          "iopub.status.idle": "2026-10-01T15:23:54.163468Z",
          "shell.execute_reply": "2026-10-01T15:23:54.162373Z"
        }
      },
      "outputs": [],
      "source": [
        "# Plot 3: Spacetime Heatmap of Local Residual Rates nu_e(t)\n",
        "model = sim_data[\"model\"]\n",
        "mf_res = sim_data[\"mf_res\"]\n",
        "\n",
        "edges = model.edges\n",
        "rate_matrix = np.array([mf_res.residuals[e] for e in edges]) # shape: (num_edges, num_times)\n",
        "\n",
        "plt.figure(figsize=(9, 4))\n",
        "im = plt.imshow(\n",
        "    rate_matrix,\n",
        "    aspect=\"auto\",\n",
        "    origin=\"lower\",\n",
        "    extent=[times[0], times[-1], -0.5, len(edges) - 0.5],\n",
        "    cmap=\"inferno\",\n",
        ")\n",
        "plt.colorbar(im, label=r\"Defect Rate $\\nu_e(t) = \\|n_e(t)\\|_1$\")\n",
        "plt.yticks(range(len(edges)), [f\"Edge {e}\" for e in edges])\n",
        "plt.xlabel(\"Time $t$\", fontsize=12)\n",
        "plt.ylabel(\"Lattice Bond\", fontsize=12)\n",
        "plt.title(\"Spacetime Heatmap of Instantaneous Projection Defect Rates\", fontsize=13)\n",
        "plt.tight_layout()\n",
        "plt.show()\n"
      ]
    },
    {
      "cell_type": "code",
      "execution_count": null,
      "id": "286f32c7",
      "metadata": {
        "execution": {
          "iopub.execute_input": "2026-10-01T15:23:54.166295Z",
          "iopub.status.busy": "2026-10-01T15:23:54.165751Z",
          "iopub.status.idle": "2026-10-01T15:23:54.414892Z",
          "shell.execute_reply": "2026-10-01T15:23:54.413826Z"
        }
      },
      "outputs": [],
      "source": [
        "# Plot 4: Cluster Size / Cluster-qubit ceiling in Adaptive CAQD\n",
        "adapt_res = sim_data[\"adapt_res\"]\n",
        "cluster_hist = adapt_res.metadata.get(\"cluster_history\", [])\n",
        "\n",
        "# Compute max cluster size over time\n",
        "max_cluster_sizes = [max(len(c) for c in snapshot) for snapshot in cluster_hist]\n",
        "\n",
        "plt.figure(figsize=(8, 4))\n",
        "plt.step(times, max_cluster_sizes, \"g-\", where=\"post\", linewidth=2.5, label=r\"Max Cluster Size $K(t)$\")\n",
        "plt.xlabel(\"Time $t$\", fontsize=12)\n",
        "plt.ylabel(\"Maximum Cluster Size (qubits)\", fontsize=12)\n",
        "plt.title(\"Dynamic Variational Subspace Allocation Driven by Residuals\", fontsize=13)\n",
        "plt.ylim(0.5, model.num_sites + 0.5)\n",
        "plt.grid(True, linestyle=\":\", alpha=0.6)\n",
        "plt.legend(frameon=True)\n",
        "plt.tight_layout()\n",
        "plt.show()\n",
        "\n",
        "print(\"Final cluster configuration:\", adapt_res.metadata.get(\"final_clusters\"))\n"
      ]
    },
    {
      "cell_type": "markdown",
      "id": "6679f083",
      "metadata": {},
      "source": [
        "### Reproduction and formal scope\n",
        "- Replay: `python scripts/replay_notebook.py` and `python scripts/replay_notebook.py --from-notebook-dir` from the package root. These execute code cells headlessly, not a live notebook UI.\n",
        "- Suite and archive: `python verify_deposit.py --skip-lean` checks pytest with at least 95% coverage, metadata, hashes, archive inventory, observations, and notebook replay. It explicitly reports Lean skipped.\n",
        "- Lean sources establish conditional Nat/Int finite-sum inequalities using supplied mathematical hypotheses. They do not model density matrices, continuous Duhamel integrals, or the solver. The stored axiom report is historical; a fresh audit requires the pinned toolchain. See `lean4/README.md`.\n"
      ]
    }
  ],
  "metadata": {
    "kernelspec": {
      "display_name": "Python 3",
      "language": "python",
      "name": "python3"
    },
    "language_info": {
      "codemirror_mode": {
        "name": "ipython",
        "version": 3
      },
      "file_extension": ".py",
      "mimetype": "text/x-python",
      "name": "python",
      "nbconvert_exporter": "python",
      "pygments_lexer": "ipython3",
      "version": "3.12.10"
    }
  },
  "nbformat": 4,
  "nbformat_minor": 5
}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/axiom_report.txt`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/axiom_report.txt`
- sha256: `b8c2198cfc8679cd779f846d5c0d5efb2631f33080e9f7bde5b81f905ea4f2ce`
- words: 68

```text
'CAQD.abs_stepPairing_le_sumAbs' depends on axioms: [propext, Quot.sound]
'CAQD.single_step_holder_bound' depends on axioms: [propext, Quot.sound]
'CAQD.sumAbsPairing_le_bound' depends on axioms: [propext, Quot.sound]
'CAQD.duhamel_observable_bound' depends on axioms: [propext, Quot.sound]
'CAQD.trajectory_residual_le_edge_sum' depends on axioms: [propext, Quot.sound]
'CAQD.certificate_honesty' depends on axioms: [propext, Quot.sound]
'CAQD.margin_nonnegative' depends on axioms: [propext, Quot.sound]
'CAQD.certified_tolerance_satisfaction' depends on axioms: [propext, Quot.sound]
'CAQD.refinement_monotonicity' depends on axioms: [propext, Quot.sound]
'CAQD.single_step_rate' does not depend on any axioms
'CAQD.leading_linear_rate_matches_defect_sum' does not depend on any axioms

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/lake-manifest.json`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/lake-manifest.json`
- sha256: `427ed50f9b92e33ed4e0110a77abf6b14e16a6dc25cb4e15a0915cecb9ac2cce`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "caqd_lean",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/README.md`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/lean4/README.md`
- sha256: `03fc3882f8dbfbf025711bff7e9cb68a0e13ee08014e4efa917bfb2c889a95f8`
- words: 302

```markdown
# CAQD: conditional discrete proof scope

The original Lean proof sources, `lean-toolchain`,
`lake-manifest.json`, and `axiom_report.txt` are preserved in this repair.
The toolchain pin is **leanprover/lean4:v4.34.0**. The stored report is historical;
no fresh kernel run was performed during the 2026-10-02 repair because Lake/Lean
were unavailable in that environment.

On 2026-10-11, `lake build` and `lake env lean CAQD/AxiomAudit.lean`
passed under the pinned Lean 4.34.0 toolchain. All 11 selected declarations
were reported: nine depend only on `propext` and `Quot.sound`, and the two
short-time identities have no axiom dependencies. Proof sources and the
historical report remain unchanged. This new replay retains the abstract
conditional scope described below.

`OperatorSpace` has an abstract carrier, Nat-valued operator and trace norm
fields, and an Int-valued pairing. It is not a concrete complex matrix model.
`DiscreteTrajectory` supplies Hölder and propagator contractivity as
hypotheses. The local-rate theorems assume residual domination. No matrix norm
laws, positivity, CPTP construction, continuous derivative, or Duhamel integral
are derived.

- `duhamel_observable_bound` bounds an abstract finite pairing sum.
- `certificate_honesty` and `margin_nonnegative` use an assumed
  local residual bound.
- `certified_tolerance_satisfaction` assumes that the accumulated bound
  already meets tolerance.
- `refinement_monotonicity` assumes pointwise smaller rates for all
  compared edges and steps; it does not establish that a merge achieves this.
- `single_step_rate` and
  `leading_linear_rate_matches_defect_sum` are one-step Nat sum identities,
  not continuous short-time asymptotics.

A logical axiom report lists kernel axioms, not theorem parameters. A theorem can
have only standard logical axioms while still depending on substantial
mathematical hypotheses.

For a fresh scoped check from this directory:

~~~bash
lake build
lake env lean CAQD/AxiomAudit.lean
~~~

The package verifier runs both commands when Lean is not skipped and rejects
`sorryAx`. It does not overwrite the historical report. From the package
root, `python verify_deposit.py --skip-lean` explicitly reports that these
checks were skipped. A successful skipped run is not a fresh proof audit.


```

## `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/obstruction-preamble.tex`

- original: `atlas/archive/080_projection_obstruction/080_certified_adaptive_quantum_dynamics/scripts/obstruction-preamble.tex`
- sha256: `61d49d3e15ea46f111386c2a455e4aff25e94059c41e49449f4d578c3914a6ea`
- words: 72

```tex
% House preamble for certified_adaptive_quantum_dynamics
%
% Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02.
%
% xelatex, not pdflatex: the manuscript uses unicode characters that pdflatex
% cannot set without per-character declarations.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{Latin Modern Roman}
\setmonofont{Latin Modern Mono}[Scale=0.85]
\setmathfont{Latin Modern Math}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy

```
