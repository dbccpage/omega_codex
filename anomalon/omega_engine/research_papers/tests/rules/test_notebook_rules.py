"""Tests for Jupyter companion notebook gate rules with mutation injection and recovery."""

import json
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.notebook_rules import (
    NotebookCanonicalNamingRule,
    NotebookExecutionCleanlinessRule,
    NotebookNoUserPathsRule,
)


def _make_valid_notebook_dict() -> dict:
    return {
        "cells": [
            {
                "cell_type": "code",
                "execution_count": 1,
                "source": ["import numpy as np\n", "from pathlib import Path\n"],
                "outputs": [],
            },
            {
                "cell_type": "code",
                "execution_count": 2,
                "source": ["print('Result: OK')\n"],
                "outputs": [{"output_type": "stream", "text": ["Result: OK\n"]}],
            },
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _make_valid_notebook_context() -> PaperContext:
    nb_json = json.dumps(_make_valid_notebook_dict())
    return PaperContext.from_dict({
        "jupyter_notebooks/001_demo_notebook.ipynb": nb_json,
    })


def test_notebook_naming_mutations_and_recovery() -> None:
    rule = NotebookCanonicalNamingRule()
    ctx = _make_valid_notebook_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: legacy reviewer prefix
    mut1 = ctx.with_mutation("jupyter_notebooks/reviewer_qm_001.ipynb", ctx.read_text("jupyter_notebooks/001_demo_notebook.ipynb"))
    res1 = rule.evaluate(mut1)
    assert not res1.passed
    assert any("legacy reviewer prefix" in f.message for f in res1.findings)

    # Mutation 2: outside jupyter_notebooks directory
    mut2 = ctx.with_mutation("root_notebook.ipynb", ctx.read_text("jupyter_notebooks/001_demo_notebook.ipynb"))
    res2 = rule.evaluate(mut2)
    assert not res2.passed
    assert any("outside canonical jupyter_notebooks/" in f.message for f in res2.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_notebook_no_user_paths_mutations_and_recovery() -> None:
    rule = NotebookNoUserPathsRule()
    ctx = _make_valid_notebook_context()
    assert rule.evaluate(ctx).passed

    # Mutation: absolute user path in code cell
    nb_dict = _make_valid_notebook_dict()
    nb_dict["cells"][0]["source"].append("data = open('/home/alice/results.csv')\n")
    mutated = ctx.with_mutation("jupyter_notebooks/001_demo_notebook.ipynb", json.dumps(nb_dict))
    res = rule.evaluate(mutated)
    assert not res.passed
    assert any("contains absolute user path: '/home/alice'" in f.message for f in res.findings)

    # Recovery
    assert rule.evaluate(ctx).passed


def test_notebook_execution_cleanliness_mutations_and_recovery() -> None:
    rule = NotebookExecutionCleanlinessRule()
    ctx = _make_valid_notebook_context()
    assert rule.evaluate(ctx).passed

    # Mutation 1: unexecuted cell (null execution_count)
    nb_unexec = _make_valid_notebook_dict()
    nb_unexec["cells"][1]["execution_count"] = None
    mut1 = ctx.with_mutation("jupyter_notebooks/001_demo_notebook.ipynb", json.dumps(nb_unexec))
    res1 = rule.evaluate(mut1)
    assert not res1.passed
    assert any("null execution_count" in f.message for f in res1.findings)

    # Mutation 2: error output present
    nb_err = _make_valid_notebook_dict()
    nb_err["cells"][1]["outputs"].append({
        "output_type": "error",
        "ename": "ZeroDivisionError",
        "evalue": "division by zero",
        "traceback": ["Traceback..."],
    })
    mut2 = ctx.with_mutation("jupyter_notebooks/001_demo_notebook.ipynb", json.dumps(nb_err))
    res2 = rule.evaluate(mut2)
    assert not res2.passed
    assert any("ZeroDivisionError" in f.message for f in res2.findings)

    # Recovery
    assert rule.evaluate(ctx).passed
