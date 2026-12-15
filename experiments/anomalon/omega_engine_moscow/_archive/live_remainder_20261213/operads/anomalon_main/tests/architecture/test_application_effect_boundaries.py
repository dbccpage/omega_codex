"""Application policy may use ports and lexical paths, never native I/O."""

import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FORBIDDEN_MODULES = {"subprocess", "tempfile", "shutil", "fcntl", "msvcrt", "ctypes"}
FILESYSTEM_METHODS = {
    "read_bytes",
    "write_bytes",
    "write_text",
    "mkdir",
    "rmdir",
    "unlink",
    "iterdir",
    "glob",
    "rglob",
    "stat",
    "lstat",
    "is_file",
    "is_dir",
    "is_symlink",
    "touch",
    "rename",
    "cwd",
    "home",
}


def test_application_calls_effects_only_through_owned_ports():
    failures = []
    for path in (ROOT / "application").rglob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8-sig"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                if any(alias.name.split(".")[0] in FORBIDDEN_MODULES for alias in node.names):
                    failures.append((str(path), node.lineno, "native module"))
            if (
                isinstance(node, ast.ImportFrom)
                and (node.module or "").split(".")[0] in FORBIDDEN_MODULES
            ):
                failures.append((str(path), node.lineno, "native module"))
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "open":
                    failures.append((str(path), node.lineno, "builtin open"))
                if isinstance(node.func, ast.Attribute) and node.func.attr in FILESYSTEM_METHODS:
                    # dataclasses.replace is a pure value operation.
                    if ast.unparse(node.func.value) not in {"dataclasses"}:
                        failures.append((str(path), node.lineno, node.func.attr))
                if (
                    isinstance(node.func, ast.Attribute)
                    and ast.unparse(node.func.value) == "os"
                    and node.func.attr
                    in {"open", "replace", "remove", "getcwd", "chdir", "listdir", "scandir"}
                ):
                    failures.append((str(path), node.lineno, "os I/O"))
            if isinstance(node, ast.ExceptHandler) and (
                node.type is None
                or isinstance(node.type, ast.Name)
                and node.type.id in {"Exception", "BaseException"}
            ):
                failures.append((str(path), node.lineno, "indiscriminate catch"))
    assert failures == []
