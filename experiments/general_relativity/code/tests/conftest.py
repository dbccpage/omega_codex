"""Pytest bootstrap for the GR-002 paper-local suite.

Import paths (`src` and `code`) are configured via
``experiments/general_relativity/pyproject.toml`` (``[tool.pytest.ini_options]``)
without runtime ``sys.path`` surgery or repo-root escaping.

AuthorityEffect: None.
"""

from __future__ import annotations

