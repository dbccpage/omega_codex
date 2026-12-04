#!/usr/bin/env bash
cd "$(dirname "$0")/.."
uv run --with jupyter --with ipywidgets --with numpy --with scipy --with matplotlib jupyter notebook jupyter_notebooks/001_reviewer_005_projection_memory_curvature.ipynb
