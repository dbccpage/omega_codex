"""Check the current CLAUDE.md entrypoint and its local document links."""

import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

REPO_ROOT = Path(__file__).resolve().parents[3]
CLAUDE_MD = REPO_ROOT / "CLAUDE.md"
LOCAL_LINK = re.compile(r"(?<!!)\[[^\]\n]+\]\(([^)]+)\)")
FENCED_CODE = re.compile(r"```.*?```", re.DOTALL)
INLINE_CODE = re.compile(r"`([^`\n]+)`")


def _missing_local_paths(document: str, document_path: Path) -> list[str]:
    missing = []
    prose = FENCED_CODE.sub("", document)
    targets = LOCAL_LINK.findall(prose)
    targets.extend(
        span for span in INLINE_CODE.findall(prose)
        if "/" in span and not any(char.isspace() for char in span)
    )
    for raw_target in targets:
        target = urlsplit(raw_target)
        if target.scheme or target.netloc or not target.path or "<" in raw_target:
            continue
        path = document_path.parent / unquote(target.path)
        if not path.exists():
            missing.append(raw_target)
    return missing


def test_claude_entrypoint_links_resolve() -> None:
    document = CLAUDE_MD.read_text(encoding="utf-8")
    assert _missing_local_paths(document, CLAUDE_MD) == []


def test_claude_entrypoint_delegates_to_current_instructions() -> None:
    document = CLAUDE_MD.read_text(encoding="utf-8")
    for target in ("AGENTS.md", "README.md", ".claude/AGENTS.md"):
        assert target in LOCAL_LINK.findall(document)
        assert (REPO_ROOT / target).is_file()


def test_missing_link_is_reported(tmp_path: Path) -> None:
    entrypoint = tmp_path / "CLAUDE.md"
    (tmp_path / "present.md").write_text("present", encoding="utf-8")
    document = "[present](present.md) [missing](missing.md) [web](https://example.com/x)"
    assert _missing_local_paths(document, entrypoint) == ["missing.md"]


def test_missing_backticked_path_is_reported(tmp_path: Path) -> None:
    entrypoint = tmp_path / "CLAUDE.md"
    document = "Read `missing/guide.md`; see `https://example.com/a`."
    assert _missing_local_paths(document, entrypoint) == ["missing/guide.md"]
