#!/usr/bin/env bash
cd "$(dirname "$0")/.."
uv run --with jupyter --with ipywidgets --with numpy --with matplotlib jupyter notebook jupyter_notebooks/000_{{PAPER_SLUG}}_walkthrough.ipynb
