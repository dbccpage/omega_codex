@echo off
cd /d "%~dp0.."
uv run --with jupyter --with ipywidgets --with numpy --with scipy --with matplotlib jupyter notebook jupyter_notebooks/001_reviewer_010_sheaf_predictive_coding_and_quantum_monotone_metrics.ipynb
