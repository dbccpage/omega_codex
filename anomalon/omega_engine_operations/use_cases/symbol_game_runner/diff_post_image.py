"""Reconstruct the post-image of Python files from a unified diff.

The cochain audit measures obstruction mass by running `ast.parse` over the
files a PR touches. Feeding it anything that is not Python produces a
`syntax_error` defect worth 2.0 -- and the pharmacy farms an antibody from it,
so a parser that mis-slices a diff teaches the immune system to defend against
faults that never existed.

Two failures made that routine. Non-Python paths were kept in the source map,
so a YAML file was reported as a Python syntax error. And every line that was
not a hunk line was appended to whichever file was open at the time, which
meant the `diff --git`, `index`, and `new file mode` headers introducing file
N+1 were appended to the reconstruction of file N. On a diff touching more than
one file that guaranteed a syntax error in all but the last.

Only hunk body lines belong to a post-image: context and additions, nothing
else.

AuthorityEffect: None.
"""

from __future__ import annotations

__all__ = ["python_post_images", "module_name_for"]

_DEV_NULL = "/dev/null"


def module_name_for(path: str) -> str:
    """`a/b/c.py` -> `a.b.c`, the identifier the audit reports defects against."""
    trimmed = path[:-3] if path.endswith(".py") else path
    return trimmed.replace("/", ".").replace("\\", ".")


def _store_post_image(images: dict[str, str], current: str | None, lines: list[str]) -> None:
    if current is not None:
        images[current] = "\n".join(lines)


def _post_image_module(raw: str) -> str | None:
    path = raw[4:].strip()
    # Git prefixes the post-image path with `b/`; a rename or a plain
    # diff may not, so strip it only when present.
    if path.startswith("b/"):
        path = path[2:]
    if path != _DEV_NULL and path.endswith(".py"):
        return module_name_for(path)
    return None


def _append_hunk_line(lines: list[str], raw: str) -> None:
    if raw.startswith("+") or raw.startswith(" "):
        lines.append(raw[1:])
        return
    if raw == "":
        # An empty context line: git may emit it bare rather than as a
        # single space.
        lines.append("")
    # `-` removals are absent from the post-image; `\ No newline at end of
    # file` is a marker, not content. Both are dropped.


def python_post_images(diff_text: str) -> dict[str, str]:
    """Post-image source of each Python file added or modified by `diff_text`.

    Deleted files are omitted: there is no post-image to parse, and reporting a
    defect against a file the PR removes would be a finding nobody can fix.
    """
    images: dict[str, str] = {}
    current: str | None = None
    lines: list[str] = []
    in_hunk = False

    for raw in diff_text.splitlines():
        if raw.startswith("+++ "):
            _store_post_image(images, current, lines)
            current = _post_image_module(raw)
            lines = []
            in_hunk = False
            continue
        if raw.startswith("@@"):
            in_hunk = True
            continue
        if current is None or not in_hunk:
            continue
        _append_hunk_line(lines, raw)

    _store_post_image(images, current, lines)
    return images
