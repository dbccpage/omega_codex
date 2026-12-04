"""Recreate the paths hashed by the OWE-200 review drivers in a temporary directory."""
from contextlib import contextmanager
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory


@contextmanager
def recorded_checkout():
    folder = Path(__file__).resolve().parent
    root = folder.parents[3]
    with TemporaryDirectory(prefix="owe200-inputs-") as temporary:
        checkout = Path(temporary)
        review = checkout / folder.relative_to(root)
        shutil.copytree(folder, review, ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(root / "lean4/Owe200/Review", review, dirs_exist_ok=True)
        for receipt in review.glob("*/receipt.json"):
            data = json.loads(receipt.read_bytes())
            for module in data.get("project_modules", []):
                rel = Path(module["source"])
                if rel.parts[0] == "lean4":
                    dest = checkout / rel
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(root / rel, dest)
        # This copy was already the registered module before the layout change.
        shutil.copyfile(root / "fm/lean/Math/Owe200/ForkQuotient.lean", review / "ForkQuotient.lean")
        yield review


def replay(entry):
    folder = Path(__file__).resolve().parent
    with recorded_checkout() as review:
        runpy.run_path(str(review / entry.relative_to(folder)), run_name="__main__")
