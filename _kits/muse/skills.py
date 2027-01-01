"""Turn this repo's project skills off (or back on) for your Muse user.

python _kits/muse/skills.py off [SKILL_ID_TO_KEEP ...]
python _kits/muse/skills.py on

Muse stores the choice in your own settings.json. No repo file changes.
"""

import json
import shutil
import subprocess
import sys

import gate


def muse(binary, *args):
    command = [binary, "skills", *args, "--trust-workspace"]
    return subprocess.run(command, cwd=gate.ROOT, capture_output=True, check=True, stdin=subprocess.DEVNULL).stdout.decode("utf-8", "replace")


def targets(skills, action, keep):
    was = "off" if action == "on" else "on"
    return [s["id"] for s in skills if s["scope"] == "project" and s["activation"] == was and s["id"] not in keep]


def main(argv):
    if not argv or argv[0] not in ("on", "off"):
        raise SystemExit(__doc__)
    binary = shutil.which("muse")
    if not binary:
        raise SystemExit("muse is not on PATH")
    action, keep = argv[0], set(argv[1:])
    # A second copy of a skill can surface once the first is off, so look again.
    for _ in range(4):
        ids = targets(json.loads(muse(binary, "list", "--json"))["skills"], action, keep)
        if not ids:
            return
        for number, skill in enumerate(ids, 1):
            muse(binary, "enable" if action == "on" else "disable", skill, "--scope", "project")
            print(f"{number}/{len(ids)} {action} {skill}")
    raise SystemExit(f"still {action}-pending after 4 passes: {ids}")


if __name__ == "__main__":
    main(sys.argv[1:])
