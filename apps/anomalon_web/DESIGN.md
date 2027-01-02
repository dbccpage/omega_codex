# Anomalon design system (ds/v1, revision 1.4)

One stylesheet and one script for anomalon.com and every `*.anomalon.com` tool:
`/ds/v1/anomalon.css` and `/ds/v1/anomalon.js` in `public/ds/v1/`. Pages use the
token names below, never raw values. Class names start with `an-`.

**Direction: paper and teal.** Graph paper, a ledger and a receipt. The product
is evidence: what was read, what was checked, what is still open. So the look
is a lab notebook rather than a marketing site: warm off-white paper, one teal
for actions, monospaced numbers, dashed perforations and dotted leaders. No
gradients on text, no glass, no stock art, no emoji icons.

Not based on a survey of comparable sites (the UXKIN reference library was not
connected). It keeps the brand that already shipped in v1 and adds identity on top.

## Color

Light is the default on every site. Dark applies only when the visitor picks it
with the header switch (`data-theme="dark"` on `<html>`, kept in
`localStorage("an-theme")`). This keeps the 2026-11-05 rule that a dark OS
setting alone does not turn a site dark.

| Token | Light | Dark | Role |
|---|---|---|---|
| `--an-bg` | `#fbfbf9` | `#0f141a` | Page background (paper) |
| `--an-surface` | `#ffffff` | `#161d25` | Cards, header, inputs |
| `--an-paper` | `#fffefa` | `#19212a` | Receipt background |
| `--an-ink` | `#15202c` | `#e7ebef` | Headings, body text |
| `--an-ink-2` | `#4b5664` | `#b0b9c3` | Secondary text, nav |
| `--an-ink-3` | `#66717d` | `#8f99a4` | Labels, hosts, metadata (≥ 4.5:1 on bg) |
| `--an-line` | `#e2e4e1` | `#26303b` | Hairlines |
| `--an-line-strong` | `#c9cdc8` | `#3a4552` | Input borders, perforations |
| `--an-accent` | `#12706c` | `#4fb7b0` | Primary buttons, links, current tab. The only accent. |
| `--an-accent-hover` | `#0d5b58` | `#6cc9c2` | Hover of the above |
| `--an-accent-ink` | `#ffffff` | `#0c1a1a` | Text on accent |
| `--an-accent-soft` | `#e2f0ee` | `#14302e` | Callouts, selected rows |
| `--an-ok` / `-soft` | `#1f7a4a` / `#e1f1e7` | `#6fcf97` / `#15301f` | Checks passed |
| `--an-warn` / `-soft` | `#8a5a00` / `#f7ecd2` | `#e0b55a` / `#362a12` | Residuals, open questions, needs repair |
| `--an-bad` / `-soft` | `#b3261e` / `#f8e1de` | `#f2867d` / `#3a1c19` | Refused, failed |
| `--an-mute-soft` | `#eceeed` | `#1f2730` | Neutral chips, hover |
| `--an-grid` | teal at 7.5% | teal at 7% | Graph-paper lines in heroes |

Status is never shown by color alone: chips carry a word ("Accepted with residuals").

Measured 2026-11-13 with a script over `/`, `/workbench`, `/app/workbench` and
`/app` at 375, 768 and 1440 px, light and dark: no text below 4.5:1.

## Typography

IBM Plex Sans for text, IBM Plex Mono for data, hashes, labels and receipts.

| Token | Size | Use |
|---|---|---|
| `--an-fs-2xl` | 42px (32px on phones) | Hero headline only, line-height 1.06, tracking -0.035em |
| `--an-fs-xl` | 30px | Page titles |
| `--an-fs-lg` | 20px | Section headings |
| `--an-fs-lede` | 18px | Hero lede |
| `--an-fs-prose` / `--an-fs-md` | 16px | Prose and home page text |
| `--an-fs-sm` | 14px | Tool UI body (dense data screens) |
| `--an-fs-xs` | 12.5px | Labels, metadata |

Weights 400, 500, 600. Prose lines stay under about 65 characters (`max-width: 65ch`).
Tool screens keep 14px on purpose: they show tables, prompts and hashes side by side.

## Spacing and layout

4-based scale: `--an-s1` 4, `s2` 8, `s3` 12, `s4` 16, `s5` 24, `s6` 32, `s7` 48 px.
Side gutter 24px, 16px on phones, plus safe-area insets.

Widths: `--an-w-prose` 620, `--an-w-home` 880, `--an-w-tool` 1200.

The page shell, top to bottom:

1. `.an-header`: brand, site nav, theme switch. Sticky, 56px.
2. `.an-subnav` (signed-in tools only): one row of tool tabs, scrolls sideways on phones.
3. Either `.an-hero` (public pages) or `.an-toolbar` (tool title and actions).
4. Content: `.an-split` (input left, result right; stacks under 860px),
   `.an-docs` (left contents + topics, for research and future paper sites) or
   `.an-page--prose`.
5. `.an-footer`.

`.an-wrap` is the container for anything that should line up with the header.

## Shape and depth

Radius `--an-radius-sm` 4 (chips), `--an-radius` 6 (buttons, inputs, cards),
`--an-radius-lg` 10 (receipt). Two shadows: `--an-shadow-1` for lifted controls,
`--an-shadow-2` for the receipt only. Everything else is flat with hairlines.

## Components

- **Buttons** `.an-btn`: secondary by default (surface, strong line, ink text);
  `--primary` (accent fill, one per view); `--ghost` (quiet); `--lg` for heroes.
  Hover darkens, focus shows a 3px accent ring, disabled is 50% and not-allowed.
  A link styled as a button keeps button colors, never link teal.
- **Chips** `.an-chip--ok|warn|bad|mute`: mono, uppercase, dot plus word.
- **Receipt** `.an-receipt`: the house motif. Head (title, date, engine commit),
  rows of label, dotted leader, value (`--ok`/`--warn` tint the value), dashed
  perforations, foot with the outcome chip and one link. Values come from data
  (the home page receipt is read from the recorded Workbench bundle by
  `hub/build.py`), never typed by hand. `--flat` drops the shadow inside tools.
- **Steps** `.an-steps`: a numbered row of three; stacks on phones.
- **Tool cards** `.an-tools` (2 columns, `--3` for 3), `.an-tool`, `--feature`
  (accent top rule, one per grid), `--placeholder`.
- **Strip** `.an-strip`: one-line provenance note ("Recorded example …, no model ran").
- **Forms** `.an-field`, `.an-input`, `.an-textarea`, `.an-select`; inputs use mono.
- **Data** `.an-table`, `.an-kv`, `.an-summary`, `.an-callout`, `.an-code` with copy.
- **Theme switch** `[data-an-theme]`: icon button, `aria-pressed`; `anomalon.js` handles it.
  Pages put the one-line init script in `<head>` so a chosen dark theme never flashes light.

## Imagery and icons

No photos or illustrations. The mark (rounded square, A-shaped path, teal dot)
and line icons drawn at 1.6px stroke in `currentColor`. Product screenshots and
real receipts are the imagery.

## Using it on a new tool or subdomain

```html
<link rel="stylesheet" href="https://anomalon.com/ds/v1/anomalon.css">
<body class="an">
<div data-an-header data-tool="Paper review" data-nav="Review=/,About=/about"></div>
<main class="an-page an-page--tool"> … </main>
<div data-an-footer data-tool="Paper review" data-source="https://github.com/dbccpage/…"></div>
<script src="https://anomalon.com/ds/v1/anomalon.js" defer></script>
```

Changes to `ds/v1` stay additive: smplxnf and smplcache load it live. A change
that alters an existing class's meaning goes to a new `ds/v2`.
