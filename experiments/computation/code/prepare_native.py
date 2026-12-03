"""Prepare named, revision-pinned native imports without modifying their source bytes."""
import json
import subprocess
from custody import ROOT, digest, install, repositories, require


def prepare(root=ROOT):
    manifest = json.loads((root / "code/native_sources.json").read_bytes())
    repo = repositories()["omega_codex"]
    for lang, directory, suffix in (("lean", root / "lean4/.lake/pinned", ".lean"),
                                    ("rust", root / "code/.pinned", ".rs")):
        for module, item in manifest[lang].items():
            path = directory / (module.replace(".", "/") + suffix)
            if path.is_file() and digest(path.read_bytes()) == item["sha256"]:
                continue
            revision = item.get("revision", manifest["revision"])
            raw = subprocess.check_output(["git", "-C", str(repo), "cat-file", "blob",
                                           revision + ":" + item["path"]])
            require(digest(raw) == item["sha256"], item["path"])
            install(path, raw)


if __name__ == "__main__":
    prepare()
