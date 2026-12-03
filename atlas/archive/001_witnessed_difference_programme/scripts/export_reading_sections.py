"""Check the WDP contents and optionally export the manuscript as Markdown sections."""

from __future__ import annotations

import argparse
import os
import re
from pathlib import Path
from urllib.parse import urlsplit

import yaml

ROOT = Path(__file__).resolve().parents[1]
CONTENTS = ROOT / "contents.yaml"
CONTENTS_MD = ROOT / "CONTENTS.md"
SECTION_ID = re.compile(r"[a-z][a-z0-9-]*")
HTML_ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
MARKDOWN_LINK = re.compile(r"(\]\()([^()\s]+)(\))")
SECTION_HEADING = re.compile(
    r"## (?:Chapter \d+[A-Z]? — |Appendix [A-Z](?: —|\.) |"
    r"Theorem map — local acceptance|Limitations & Explicit Nonclaims)"
    r"|### P\.\d+ "
)


def load_sections(manuscript: Path, entries: list[dict]) -> list[str]:
    lines = manuscript.read_bytes().decode("utf-8").splitlines(keepends=True)
    headings: dict[str, int] = {}
    for number, line in enumerate(lines):
        line = line.rstrip("\r\n")
        if line.startswith("#"):
            if line in headings and SECTION_HEADING.match(line):
                raise ValueError(f"Duplicate heading: {line}")
            headings[line] = number

    headings_in_contents = {entry["heading"] for entry in entries if "heading" in entry}
    headings_in_manuscript = {line for line in headings if SECTION_HEADING.match(line)}
    if headings_in_contents != headings_in_manuscript:
        changed = sorted(headings_in_contents ^ headings_in_manuscript)
        raise ValueError(f"Update the contents for these headings: {changed}")

    starts = [0]
    for entry in entries[1:]:
        heading = entry["heading"]
        start = headings[heading]
        declared_start = entry.get("starts_at")
        if declared_start:
            start = headings[declared_start]
            if start >= headings[heading]:
                raise ValueError(f"Expected a part heading before {heading}")
        elif start >= 2 and not lines[start - 1].strip() and HTML_ANCHOR.fullmatch(lines[start - 2].strip()):
            start -= 2
        if start <= starts[-1]:
            raise ValueError(f"Section out of manuscript order: {heading}")
        starts.append(start)
    starts.append(len(lines))
    return ["".join(lines[start:end]) for start, end in zip(starts, starts[1:])]


def relative_link(path: Path, parent: Path) -> str:
    return Path(os.path.relpath(path, parent)).as_posix()


def render_index(contents: dict, output: Path | None = None) -> str:
    manuscript = contents["manuscript"]
    source_link = manuscript if output is None else relative_link(ROOT / manuscript, output)
    yaml_link = "contents.yaml" if output is None else relative_link(CONTENTS, output)
    lines = [
        "# Witnessed Difference Programme contents",
        "",
        f"[Full manuscript]({source_link}) · [YAML contents]({yaml_link})",
        "",
    ]
    for group in contents["reading_order"]:
        lines.extend([f"## {group['title']}", "", group["summary"], ""])
        for entry in group["entries"]:
            link = f"{manuscript}#{entry['anchor']}" if output is None else f"{entry['id']}.md"
            lines.append(f"- [{entry['title']}]({link})")
        lines.append("")

    supplement = contents["supplement"]
    companion_link = supplement["source"] if output is None else f"{supplement['id']}.md"
    lines.extend([
        "## Companion paper and supporting material",
        "",
        f"- [{supplement['title']}]({companion_link}) — {supplement['summary']}",
    ])
    for item in contents["supporting_material"]:
        path = item["path"]
        if output is not None:
            path = relative_link(ROOT / path, output)
        lines.append(f"- [{item['title']}]({path}) — {item['summary']}")
    return "\n".join(lines) + "\n"


def rebase_links(text: str, source: Path, output: Path) -> str:
    def replace(match: re.Match) -> str:
        destination = match[2]
        if destination.startswith("#"):
            destination = relative_link(source, output) + destination
        elif not destination.startswith("/") and not urlsplit(destination).scheme:
            path, separator, fragment = destination.partition("#")
            destination = relative_link(source.parent / path, output) + separator + fragment
        return match[1] + destination + match[3]

    return MARKDOWN_LINK.sub(replace, text)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-contents", action="store_true", help="refresh the linked Markdown contents")
    parser.add_argument("--output-dir", type=Path, help="write reading copies to a new directory")
    args = parser.parse_args()

    contents = yaml.safe_load(CONTENTS.read_text(encoding="utf-8"))
    manuscript = ROOT / contents["manuscript"]
    entries = [entry for group in contents["reading_order"] for entry in group["entries"]]
    supplement = contents["supplement"]
    identifiers = [entry["id"] for entry in entries] + [supplement["id"]]
    if len(set(identifiers)) != len(identifiers) or not all(SECTION_ID.fullmatch(i) for i in identifiers):
        raise ValueError("Contents identifiers must be unique lowercase slugs")
    supplement_source = ROOT / supplement["source"]
    if not supplement_source.is_file():
        raise ValueError(f"Missing companion manuscript: {supplement['source']}")
    for item in contents["supporting_material"]:
        if not (ROOT / item["path"]).exists():
            raise ValueError(f"Missing contents target: {item['path']}")

    sections = load_sections(manuscript, entries)
    index = render_index(contents)
    if args.update_contents:
        CONTENTS_MD.write_text(index, encoding="utf-8")
    elif CONTENTS_MD.read_text(encoding="utf-8") != index:
        raise ValueError("CONTENTS.md is out of date. Run again with --update-contents.")

    output = args.output_dir
    if output is not None:
        output = output.resolve()
        if output.exists():
            parser.error("--output-dir must name a new directory")
        sources = [(entry["id"], manuscript, section) for entry, section in zip(entries, sections, strict=True)]
        sources.append((supplement["id"], supplement_source, supplement_source.read_text(encoding="utf-8")))
        output.mkdir(parents=True)
        for section_id, source, section in sources:
            (output / f"{section_id}.md").write_text(rebase_links(section, source, output), encoding="utf-8", newline="")
        (output / "README.md").write_text(render_index(contents, output), encoding="utf-8")
        print(f"Exported {len(sources)} reading files to {output}")
    print(f"Checked {len(sections)} monograph sections and the WD2 supplement")


if __name__ == "__main__":
    main()
