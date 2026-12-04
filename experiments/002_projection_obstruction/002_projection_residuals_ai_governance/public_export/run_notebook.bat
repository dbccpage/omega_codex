@echo off
cd /d "%~dp0.."
uv run --with jupyter --with ipywidgets --with numpy --with scipy --with matplotlib jupyter notebook jupyter_notebooks/001_reviewer_002_projection_residuals_ai_governance.ipynb
