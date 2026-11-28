"""Pinned source and receipt helpers for external imports."""
from custody import digest
from pathlib import Path
import re


MODULE = r"[A-Za-z_][A-Za-z_0-9'.]*"


IMPORT = re.compile(r"((?:(?:public|private|meta)\s+)*)import\s+(?:(all)\s+)?(" + MODULE + r"(?:\s+" + MODULE + r")*)")


COMMENT_TOKEN = re.compile(r"/-|-/|--")


def checked_text(source):
    raw = Path(source["location"]).read_bytes()
    if digest(raw) != source["sha256"]:
        raise ValueError(f"Source changed: {source['path']}")
    return raw.decode("utf-8-sig")


def header(source):
    """Read only the initial module header. Keep original line numbers."""
    depth = 0
    imports = []
    prelude = False
    for number, raw in enumerate(source.splitlines(), 1):
        chunks = []
        cursor = 0
        for token in COMMENT_TOKEN.finditer(raw):
            if not depth:
                chunks.append(raw[cursor:token.start()])
                if token[0] == "--":
                    cursor = len(raw)
                    break
            if token[0] == "/-":
                depth += 1
                chunks.append(" ")
            elif token[0] == "-/" and depth:
                depth -= 1
            cursor = token.end()
        if not depth:
            chunks.append(raw[cursor:])
        line = "".join(chunks).strip()
        if not line or line == "module":
            continue
        if line == "prelude":
            prelude = True
            continue
        match = IMPORT.fullmatch(line)
        if match:
            qualifier = " ".join(part for part in (match[1].strip(), match[2]) if part)
            imports.extend((number, qualifier, name) for name in match[3].split())
        elif "import" in line.split():
            raise ValueError(f"Unexpected import syntax on line {number}: {line}")
        else:
            break
    return prelude, imports
