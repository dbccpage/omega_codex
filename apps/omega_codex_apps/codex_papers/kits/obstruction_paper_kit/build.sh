#!/usr/bin/env bash
# Build one paper without make:  ./build.sh paper.md  ->  paper.pdf
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: $0 paper.md" >&2; exit 1; }
in="$1"; out="${in%.md}.pdf"
dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
pandoc --from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables \
  --pdf-engine=pdflatex --include-in-header="$dir/obstruction_preamble.tex" \
  --lua-filter="$dir/breakcode.lua" \
  --highlight-style=tango \
  -V colorlinks=true -V linkcolor=oblink -V urlcolor=oblink -V citecolor=oblink \
  -V fontsize=11pt -o "$out" "$in"
echo "built $out"
