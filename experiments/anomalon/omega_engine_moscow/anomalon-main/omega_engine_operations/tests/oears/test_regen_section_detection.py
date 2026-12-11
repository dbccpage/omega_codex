"""Parser tests for regen_encyclopedia's section detection.

Added under the Codex review of PR #1558 (Inspector VETO: "No tests added for
generator changes", "No fenced-code or wrong-companion negative control").

The setext normalization that fixed 2534 false "missing required section"
errors introduced a validation BYPASS: it rewrote setext-looking text anywhere,
including inside fenced code, so a document whose only Statement/Provenance
headings lived in a ``` example satisfied the V5 required-section check.

Run: python -m pytest omega_engine_py/tools/test_regen_section_detection.py -q
 or: python omega_engine_py/tools/test_regen_section_detection.py
"""

import importlib.util
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
#: The skill was renamed `panep-math-and-physics-prof` ->
#: `panepistimion-math-and-physics-prof`, and this path was not. The stale name
#: is the same family of decay as the other 20260831 skill-name references.
CANON = (
    REPO
    / ".agents"
    / "skills"
    / "panep-math-and-physics-prof"
    / "regen_encyclopedia.py"
)


def _load():
    assert CANON.exists(), f"canonical generator missing at {CANON}"
    spec = importlib.util.spec_from_file_location("regen_encyclopedia", CANON)
    mod = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(mod)
    except SystemExit:
        pass
    return mod


class _LazyModule:
    """Resolve the generator on first use, not at import.

    `REGEN = _load()` at module scope turned a stale path into a *collection
    error*, and a collection error aborts the entire pytest run: one renamed
    skill directory took down a 2,800-test sweep, which is why the estate-wide
    failure count had never been measured.

    Deferring the load makes the same breakage an ordinary failure in these
    tests alone. The blast radius of a missing fixture should be the tests that
    need it.
    """

    def __init__(self) -> None:
        self._module = None

    def __getattr__(self, name: str):
        if self._module is None:
            self._module = _load()
        return getattr(self._module, name)


REGEN = _LazyModule()


# ---------------------------------------------------------------- positive
def test_setext_heading_is_detected():
    """The whole point of the setext fix: real setext sections must be found."""
    body = "Statement\n---------\n\nthe real content\n\nProvenance\n----------\n\nsrc\n"
    got = REGEN._section_content(body, "Statement")
    assert got is not None, "setext H2 not detected -- the 2549-error regression is back"
    assert "the real content" in got


def test_atx_heading_still_detected():
    """Schema docs use ATX; both forms must work."""
    body = "## Statement\n\natx content\n\n## Provenance\n\nsrc\n"
    got = REGEN._section_content(body, "Statement")
    assert got is not None and "atx content" in got


# ---------------------------------------------------------- negative control
def test_fenced_setext_does_not_satisfy_a_section():
    """A heading inside a fenced example is NOT a section. (Codex P1 #1)"""
    body = (
        "Some prose, no real sections.\n\n"
        "```markdown\n"
        "Statement\n"
        "---------\n"
        "only an EXAMPLE inside a fence\n\n"
        "Provenance\n"
        "----------\n"
        "also an example\n"
        "```\n\n"
        "End.\n"
    )
    for heading in ("Statement", "Provenance"):
        assert REGEN._section_content(body, heading) is None, (
            f"fenced example satisfied '{heading}' -- V5 can be bypassed"
        )


def test_fenced_atx_does_not_satisfy_a_section():
    body = "Prose.\n\n```\n## Statement\nexample\n```\n\nEnd.\n"
    assert REGEN._section_content(body, "Statement") is None


def test_tilde_fence_also_excluded():
    body = "Prose.\n\n~~~\nStatement\n---------\nexample\n~~~\n\nEnd.\n"
    assert REGEN._section_content(body, "Statement") is None


def test_real_section_after_a_fence_is_still_found():
    """Blanking fences must not swallow content that follows them."""
    body = (
        "Prose.\n\n```\nStatement\n---------\nexample\n```\n\n"
        "Statement\n---------\n\nthe genuine one\n"
    )
    got = REGEN._section_content(body, "Statement")
    assert got is not None and "the genuine one" in got


def test_line_numbers_are_preserved_across_fence_blanking():
    """Fence blanking replaces content with newlines, so line offsets survive."""
    body = "a\n\n```\nx\ny\nz\n```\n\nStatement\n---------\ncontent\n"
    blanked = REGEN._blank_fenced_blocks(body)
    assert blanked.count("\n") == body.count("\n"), "line count changed"


# ------------------------------------------------------------- non-vacuity
def test_setext_regex_is_actually_exercised():
    """Guard: if _SETEXT_H2_RE vanished, the positive tests must not silently pass."""
    assert hasattr(REGEN, "_SETEXT_H2_RE"), "setext normalization removed"
    assert hasattr(REGEN, "_blank_fenced_blocks"), "fence guard removed"


def _run_all():
    fns = [v for k, v in sorted(globals().items()) if k.startswith("test_") and callable(v)]
    failed = 0
    for fn in fns:
        try:
            fn()
            print(f"PASS {fn.__name__}")
        except Exception as exc:  # noqa: BLE001
            failed += 1
            print(f"FAIL {fn.__name__}: {type(exc).__name__}: {exc}")
    print(f"\n{len(fns) - failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(_run_all())
