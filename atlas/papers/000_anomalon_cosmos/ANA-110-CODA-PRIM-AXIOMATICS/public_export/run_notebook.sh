#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python -m jupyter notebook jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb
