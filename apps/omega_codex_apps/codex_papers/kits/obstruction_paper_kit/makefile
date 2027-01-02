ENGINE   := pdflatex
PREAMBLE := obstruction_preamble.tex
FILTER   := breakcode.lua
FLAGS := --from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables \
  --pdf-engine=$(ENGINE) --include-in-header=$(PREAMBLE) --lua-filter=$(FILTER) \
  --highlight-style=tango \
  -V colorlinks=true -V linkcolor=oblink -V urlcolor=oblink -V citecolor=oblink \
  -V fontsize=11pt

# This kit is TOOLING ONLY — the papers live in ../<paper-dir>/, not here, so the
# wildcard below is normally empty. Build every paper with:  pwsh ./build_all.ps1
MD  := $(filter-out readme.md,$(wildcard *.md))
PDF := $(MD:.md=.pdf)

all: $(PDF)
	@test -n "$(PDF)" || echo "Nothing to build here (papers live in ../<paper-dir>/). Use 'pwsh ./build_all.ps1', or 'make one paper=<path-without-.md>'."

%.pdf: %.md $(PREAMBLE) $(FILTER)
	pandoc $(FLAGS) -o "$@" "$<"

# build a single paper (path relative to this dir, no .md extension):
#   make one paper="../000_primitive_axiomatics/000_Primitive_Axiomatics_v2_6"
one:
	pandoc $(FLAGS) -o "$(paper).pdf" "$(paper).md"

clean:
	rm -f $(PDF)

.PHONY: all one clean
