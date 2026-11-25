# code bundle for atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone

Part 1. Unique sources: 6.

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/finite_distinction.py.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/finite_distinction.py`
- sha256: `0ee4752d4500db454d8aac7d9705c67ce98c72d8b3eeaf9b3cc71c1e9b09cd43`
- words: 873

```python
"""Finite observational refinement for the WD2 manuscript.

Relations are the paper's horizon relations: R_0 is the kernel of the
observation, and R_{n+1} keeps two states together only when every one-step
update lands in one R_n class. Words are applied left to right.
"""

from __future__ import annotations

from typing import Callable, Hashable, Sequence


State = Hashable
Symbol = Hashable
Update = Callable[[State, Symbol], State]
Observe = Callable[[State], Hashable]
Report = Callable[[State, Symbol], Hashable]


class MooreMachine:
    """Finite deterministic Moore machine with a declared state tuple."""

    def __init__(
        self,
        states: Sequence[State],
        alphabet: Sequence[Symbol],
        update: Update,
        observe: Observe,
    ) -> None:
        self.states = tuple(states)
        self.alphabet = tuple(alphabet)
        self.update = update
        self.observe = observe

    def run(self, state: State, word: Sequence[Symbol]) -> State:
        current = state
        for symbol in word:
            current = self.update(current, symbol)
        return current

    def readout(self, state: State, word: Sequence[Symbol]) -> Hashable:
        return self.observe(self.run(state, word))


def horizon_signatures(machine: MooreMachine, steps: int) -> list[dict[State, tuple]]:
    """Return signatures for R_0 through R_steps."""
    signature = {state: (machine.observe(state),) for state in machine.states}
    history = [signature]
    for _ in range(steps):
        signature = {
            state: (machine.observe(state),)
            + tuple(signature[machine.update(state, symbol)] for symbol in machine.alphabet)
            for state in machine.states
        }
        history.append(signature)
    return history


def class_count(signature: dict[State, tuple], states: Sequence[State]) -> int:
    return len({signature[state] for state in states})


def same_partition(
    left: dict[State, tuple], right: dict[State, tuple], states: Sequence[State]
) -> bool:
    return all(
        (left[one] == left[other]) == (right[one] == right[other])
        for one in states
        for other in states
    )


def refinement_holds(history: Sequence[dict[State, tuple]], states: Sequence[State]) -> bool:
    """R_{n+1} is finer than R_n, and the first equality is permanent."""
    for index in range(len(history) - 1):
        finer = all(
            history[index + 1][one] != history[index + 1][other]
            or history[index][one] == history[index][other]
            for one in states
            for other in states
        )
        if not finer:
            return False
    for index in range(len(history) - 2):
        if same_partition(history[index], history[index + 1], states):
            if not same_partition(history[index], history[-1], states):
                return False
    return True


def stabilized(machine: MooreMachine) -> tuple[int, int, int]:
    """Return N, b_0, and the number of R_N classes."""
    steps = max(len(machine.states), 1)
    history = horizon_signatures(machine, steps)
    if not refinement_holds(history, machine.states):
        raise ValueError("horizon relations are not a refinement")
    initial = class_count(history[0], machine.states)
    for index in range(steps):
        if same_partition(history[index], history[index + 1], machine.states):
            return index, initial, class_count(history[index], machine.states)
    raise ValueError("finite machine did not stabilize")


def words(alphabet: Sequence[Symbol], length: int) -> tuple[tuple[Symbol, ...], ...]:
    if length == 0:
        return ((),)
    shorter = words(alphabet, length - 1)
    return tuple(prefix + (symbol,) for prefix in shorter for symbol in alphabet)


def word_kernel_agrees(machine: MooreMachine, horizon: int) -> bool:
    """Lemma L1 on this machine: R_horizon is the kernel of words of length at most horizon."""
    history = horizon_signatures(machine, horizon)
    signature = history[horizon]
    bundles: dict[tuple, list[State]] = {}
    for state in machine.states:
        bundles.setdefault(signature[state], []).append(state)
    readable = tuple(
        word
        for length in range(horizon + 1)
        for word in words(machine.alphabet, length)
    )
    for block in bundles.values():
        for word in readable:
            readouts = {machine.readout(state, word) for state in block}
            if len(readouts) != 1:
                return False
    for index, left in enumerate(machine.states):
        for right in machine.states[index + 1 :]:
            if signature[left] == signature[right]:
                continue
            if all(
                machine.readout(left, word) == machine.readout(right, word) for word in readable
            ):
                return False
    return True


def shortest_separating_length(machine: MooreMachine, left: State, right: State) -> int | None:
    """Length of a shortest separating word, or None when the states stay together."""
    horizon, _, _ = stabilized(machine)
    for length in range(horizon + 1):
        for word in words(machine.alphabet, length):
            if machine.readout(left, word) != machine.readout(right, word):
                return length
    return None


def sharp_chain(size: int) -> MooreMachine:
    """Manuscript sharpness witness: one symbol, a chain into the unique output 1."""
    if size < 0:
        raise ValueError("state count is non-negative")

    def update(state: State, symbol: Symbol) -> State:
        if symbol != "a" or not isinstance(state, int):
            raise ValueError("sharp chain has one symbol")
        return min(state + 1, size - 1) if size else state

    def observe(state: State) -> int:
        if not isinstance(state, int):
            raise ValueError("sharp chain states are integers")
        return 1 if size and state == size - 1 else 0

    return MooreMachine(tuple(range(size)), ("a",) if size else (), update, observe)


def sharp_profile(size: int) -> dict[str, object]:
    """Class counts of the sharpness witness through horizon size - 1."""
    machine = sharp_chain(size)
    history = horizon_signatures(machine, max(size, 1))
    horizon, initial, stable = stabilized(machine)
    counts = [class_count(history[index], machine.states) for index in range(size)]
    return {
        "states": size,
        "b0": initial,
        "N": horizon,
        "stable_classes": stable,
        "class_counts": counts,
        "bound": size - initial,
        "word_kernel": word_kernel_agrees(machine, horizon),
    }


def no_escape_profile() -> dict[str, object]:
    """Two states with equal output and update-stable classes. N is 0."""
    machine = MooreMachine((0, 1), ("a", "b"), lambda state, symbol: state, lambda state: 0)
    horizon, initial, stable = stabilized(machine)
    return {
        "N": horizon,
        "b0": initial,
        "stable_classes": stable,
        "separating": shortest_separating_length(machine, 0, 1),
        "word_kernel": word_kernel_agrees(machine, horizon),
    }


def factored_report_profile() -> dict[str, object]:
    """A report that factors through the two endpoint observations preserves R_n."""
    machine = sharp_chain(4)

    def report(state: State, symbol: Symbol) -> tuple:
        if not isinstance(state, int):
            raise ValueError("report state")
        return (machine.observe(state), symbol, machine.observe(machine.update(state, symbol)))

    history = horizon_signatures(machine, 2)
    preserved = True
    for length in range(3):
        for word in words(machine.alphabet, length):
            for left in machine.states:
                for right in machine.states:
                    if history[length][left] != history[length][right]:
                        continue
                    left_state: State = left
                    right_state: State = right
                    for symbol in word:
                        if report(left_state, symbol) != report(right_state, symbol):
                            preserved = False
                        left_state = machine.update(left_state, symbol)
                        right_state = machine.update(right_state, symbol)
    escape = shortest_separating_length(machine, 0, 1)
    return {"reports_preserved": preserved, "escape_length": escape}

```

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/tests/test_proved_rows.py.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/code/tests/test_proved_rows.py`
- sha256: `50155ce6b4a4551d638b7fc264705e544b495090f87c2fe16e8a60f5119671a4`
- words: 153

```python
"""Finite witnesses for the WD2 manuscript. The tests call the shipped checker."""

from finite_distinction import factored_report_profile, no_escape_profile, sharp_profile


def test_sharp_chain_class_counts() -> None:
    empty = sharp_profile(0)
    assert empty["N"] == 0
    assert empty["b0"] == 0
    assert empty["stable_classes"] == 0
    assert empty["class_counts"] == []
    assert empty["word_kernel"] is True

    one = sharp_profile(1)
    assert one["N"] == 0
    assert one["b0"] == 1
    assert one["class_counts"] == [1]

    pair = sharp_profile(2)
    assert pair["b0"] == 2
    assert pair["N"] == 0
    assert pair["class_counts"] == [2, 2]
    assert pair["bound"] == 0

    five = sharp_profile(5)
    assert five["b0"] == 2
    assert five["N"] == 3
    assert five["bound"] == 3
    assert five["stable_classes"] == 5
    assert five["class_counts"] == [2, 3, 4, 5, 5]
    assert five["word_kernel"] is True


def test_update_stable_pair_has_no_separating_word() -> None:
    profile = no_escape_profile()
    assert profile["N"] == 0
    assert profile["b0"] == 1
    assert profile["stable_classes"] == 1
    assert profile["separating"] is None
    assert profile["word_kernel"] is True


def test_factored_reports_preserve_the_horizon_and_the_escape_length_is_two() -> None:
    profile = factored_report_profile()
    assert profile["reports_preserved"] is True
    assert profile["escape_length"] == 2

```

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/Census.lean.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/Census.lean`
- sha256: `f3dccfe776b961e77bf575ed4ecf78eeeb820b678dfcefc48f4b27bd2542b896`
- words: 22

```lean
import FiniteDistinction

open Wd2

#print axioms related_refl
#print axioms related_symm
#print axioms related_trans
#print axioms related_mono
#print axioms related_stable
#print axioms sharp_m5_bound

```

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/FiniteDistinction.lean.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/FiniteDistinction.lean`
- sha256: `84bbd9e11122125bd1de9ac4c64c23c4147862e0eaad0fda2b4d54cc65aeb7fd`
- words: 812

```lean
/-
Finite horizon relations for a deterministic Moore machine.

R_0 is the kernel of the observation. R_{n+1} keeps a pair only when the
observations agree and every one-step update lands in one R_n class.
-/

namespace Wd2

def related (observe : Nat → Nat) (update : Nat → Nat → Nat) (alphabet : List Nat) :
    Nat → Nat → Nat → Bool
  | 0, s, t => observe s == observe t
  | n + 1, s, t =>
      (observe s == observe t) &&
        alphabet.all fun σ => related observe update alphabet n (update s σ) (update t σ)

theorem related_refl (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s : Nat) :
    related observe update alphabet n s s = true := by
  induction n generalizing s with
  | zero => simp [related]
  | succ n ih =>
      simp [related, List.all_eq_true, ih]

theorem related_symm (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t : Nat)
    (h : related observe update alphabet n s t = true) :
    related observe update alphabet n t s = true := by
  induction n generalizing s t with
  | zero =>
      simp [related] at h
      simpa [related] using h.symm
  | succ n ih =>
      simp [related, List.all_eq_true] at h
      simp [related, List.all_eq_true]
      refine ⟨h.1.symm, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (h.2 σ hσ)

theorem related_trans (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t u : Nat)
    (h1 : related observe update alphabet n s t = true)
    (h2 : related observe update alphabet n t u = true) :
    related observe update alphabet n s u = true := by
  induction n generalizing s t u with
  | zero =>
      simp [related] at h1 h2
      simpa [related] using h1.trans h2
  | succ n ih =>
      simp [related, List.all_eq_true] at h1 h2
      simp [related, List.all_eq_true]
      refine ⟨h1.1.trans h2.1, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (update u σ) (h1.2 σ hσ) (h2.2 σ hσ)

theorem related_mono (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n s t : Nat)
    (h : related observe update alphabet (n + 1) s t = true) :
    related observe update alphabet n s t = true := by
  induction n generalizing s t with
  | zero =>
      simp [related, List.all_eq_true] at h
      simpa [related] using h.1
  | succ n ih =>
      unfold related at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      unfold related
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro σ hσ
      exact ih (update s σ) (update t σ) (h.2 σ hσ)

theorem list_all_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ a, a ∈ l → p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
      show (p head && tail.all p) = (q head && tail.all q)
      rw [h head (List.mem_cons_self), ih]
      intro item member
      exact h item (List.mem_cons_of_mem head member)

theorem related_stable (observe : Nat → Nat) (update : Nat → Nat → Nat)
    (alphabet : List Nat) (n : Nat)
    (hfix : ∀ s t, related observe update alphabet (n + 1) s t =
      related observe update alphabet n s t)
    (k s t : Nat) :
    related observe update alphabet (n + k) s t = related observe update alphabet n s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
      rw [(Nat.add_assoc n k 1).symm]
      have step : related observe update alphabet (n + k + 1) s t =
          related observe update alphabet (n + 1) s t := by
        simp only [related]
        apply congrArg (fun bits => (observe s == observe t) && bits)
        exact list_all_congr _ _ alphabet fun σ _ => ih (update s σ) (update t σ)
      rw [step, hfix]

def sharpUpdate (size : Nat) (state symbol : Nat) : Nat :=
  if symbol = 0 then min (state + 1) (size - 1) else state

def sharpObserve (size state : Nat) : Nat :=
  if size = 0 then 0 else if state + 1 = size then 1 else 0

theorem sharp_m5_bound :
    let observe := sharpObserve 5
    let update := sharpUpdate 5
    let alphabet : List Nat := [0]
    (∀ s, s < 5 → related observe update alphabet 3 s s = true) ∧
      related observe update alphabet 0 0 1 = true ∧
      related observe update alphabet 3 0 1 = false ∧
      related observe update alphabet 3 0 4 = false := by
  decide

end Wd2

```

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/lakefile.lean.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/lean4/lakefile.lean`
- sha256: `3e86a1417cf3cb18d5a035dd3f3d3a8095f9212a0412c0481739a6ab2c062108`
- words: 21

```lean
import Lake
open Lake DSL

package «wd2_finite_distinction» where
  version := v!"0.1.0"

@[default_target]
lean_lib «FiniteDistinction» where
  srcDir := "."
  roots := #[`FiniteDistinction]

```

## `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/tools/rebuild_release.py.md`

- original: `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/tools/rebuild_release.py`
- sha256: `67765d195f30f8fa4d581f0a9a722f2cdc79781c20a0951073888318b64fcc44`
- words: 1218

```python
#!/usr/bin/env python3
"""Refresh and verify a paper package's pinned deterministic release archive.

The existing MANIFEST.sha256 defines the release file set. This tool updates
hashes for that set, writes SHA256SUMS, and rebuilds the package's single ZIP.
An explicit ``--include`` extends that set with a package-relative file. A hash
match certifies byte identity only; it does not promote any claim.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import io
import json
import re
import stat
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

LINE = re.compile(r"^([0-9a-f]{64})  (.+)$")
ZIP_DATE = (*datetime.date.today().timetuple()[:3], 12, 0, 0)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        attributes = path.lstat()
    except FileNotFoundError:
        return False
    return path.is_symlink() or bool(
        getattr(attributes, "st_file_attributes", 0) & 0x400
    )


def _regular_control(path: Path) -> None:
    attributes = path.lstat()
    if not stat.S_ISREG(attributes.st_mode) or _is_reparse(path):
        raise ValueError(f"non-regular release control: {path.name}")


def safe_file(package: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    if pure.is_absolute() or not pure.parts or any(part in {"", ".", ".."} for part in pure.parts):
        raise ValueError(f"unsafe manifest path: {relative}")
    path = package.joinpath(*pure.parts)
    try:
        path.resolve(strict=False).relative_to(package.resolve())
    except ValueError as error:
        raise ValueError(f"escaping manifest path: {relative}") from error
    cursor = package
    for part in pure.parts:
        cursor /= part
        if _is_reparse(cursor):
            raise ValueError(f"reparse point in manifest path: {relative}")
    if path.suffix.lower() == ".zip":
        raise ValueError(f"unsupported manifest path: {relative}")
    return path


def read_manifest(path: Path, package: Path) -> list[tuple[str, str]]:
    _regular_control(path)
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not raw or raw.startswith("#"):
            continue
        match = LINE.fullmatch(raw)
        if match is None:
            raise ValueError(f"malformed {path.name} line {lineno}")
        digest, relative = match.groups()
        folded = relative.casefold()
        if folded in seen:
            raise ValueError(f"duplicate {path.name} path: {relative}")
        seen.add(folded)
        safe_file(package, relative)
        entries.append((relative, digest))
    if not entries:
        raise ValueError(f"empty manifest: {path}")
    return entries


def render(entries: list[tuple[str, str]]) -> bytes:
    return ("\n".join(f"{digest}  {relative}" for relative, digest in entries) + "\n").encode()


def current_entries(
    package: Path, includes: tuple[str, ...] = ()
) -> list[tuple[str, str]]:
    paths: list[str] = []
    sys_path = package / "code" / "deposit_paths.py"
    if sys_path.is_file():
        import importlib.util
        spec = importlib.util.spec_from_file_location("deposit_paths", sys_path)
        if spec and spec.loader:
            dp = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(dp)
            excluded_dirs = {
                ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
                ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
                "dist", "build", "htmlcov", "dev_rips", "rt", "target", "b", "scratch",
                "_support", "evidence", "reconstruction_v1",
            }
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log"}
            paths = [p.relative_to(package).as_posix() for p in dp.walk_files(package, excluded_dirs, excluded_names, excluded_suffixes)]
    elif (package / "MANIFEST.sha256").is_file():
        paths = [relative for relative, _ in read_manifest(package / "MANIFEST.sha256", package)]

    folded = {relative.casefold(): relative for relative in paths}
    for relative in includes:
        safe_file(package, relative)
        prior = folded.get(relative.casefold())
        if prior is not None and prior != relative:
            raise ValueError(f"case-folded include collision: {relative} and {prior}")
        if prior is None:
            paths.append(relative)
            folded[relative.casefold()] = relative
    paths.sort()
    refreshed: list[tuple[str, str]] = []
    for relative in paths:
        path = safe_file(package, relative)
        if not path.is_file():
            raise ValueError(f"missing release file: {relative}")
        refreshed.append((relative, sha256_file(path)))
    return refreshed


def archive_path(package: Path) -> Path:
    archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(archives) == 1 and not archives[0].is_symlink():
        return archives[0]
    if archives:
        raise ValueError(f"expected one regular release ZIP, found {[p.name for p in archives]}")
    return package / f"{package.name}_{datetime.date.today().isoformat()}.zip"


def dated_archive_path(package: Path) -> Path:
    metadata_path = package / "zenodo_metadata.json"
    if metadata_path.is_file():
        metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
        publication_date = metadata.get("publication_date")
        if publication_date:
            return package / f"{package.name}_{publication_date}.zip"
    return package / f"{package.name}_{datetime.date.today().isoformat()}.zip"


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    match = re.fullmatch(rf"{re.escape(package.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", archive.name)
    if match is None:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(match.group(1))
    return (day.year, day.month, day.day, 12, 0, 0)


def refresh(package: Path, includes: tuple[str, ...] = ()) -> None:
    old_archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(old_archives) > 1 or any(p.is_symlink() for p in old_archives):
        raise ValueError("expected at most one regular release ZIP before refresh")
    for old in old_archives:
        zip_date_from_name(package, old)
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    for control in (manifest, sums):
        if control.exists() or _is_reparse(control):
            _regular_control(control)
    entries = current_entries(package, includes)
    manifest.write_bytes(render(entries))
    sums_entries = entries + [(manifest.name, sha256_file(manifest))]
    sums_entries.sort(key=lambda item: item[0])
    sums.write_bytes(render(sums_entries))
    archive_entries = list(sums_entries)
    archive_entries.append((sums.name, sha256_file(sums)))
    archive_entries.sort(key=lambda item: item[0])
    target_archive = dated_archive_path(package)
    build_archive(package, target_archive, archive_entries)
    for old in old_archives:
        if old != target_archive:
            old.unlink()


def build_archive(
    package: Path, archive_path_: Path, entries: list[tuple[str, str]]
) -> None:
    with tempfile.NamedTemporaryFile(
        prefix=f".{archive_path_.stem}-", suffix=".zip", dir=package, delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(
            temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
        ) as archive:
            _write_archive_entries(
                archive, package, entries, zip_date_from_name(package, archive_path_)
            )
        temporary.replace(archive_path_)
    finally:
        temporary.unlink(missing_ok=True)


def _write_archive_entries(
    archive: zipfile.ZipFile,
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    for relative, expected in sorted(entries):
        path = safe_file(package, relative)
        data = path.read_bytes()
        if sha256_bytes(data) != expected:
            raise ValueError(f"hash changed while building archive: {relative}")
        info = zipfile.ZipInfo(f"{package.name}/{relative}", date_time=zip_date)
        info.create_system = 3
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compresslevel=9)


def _canonical_archive_bytes(
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> bytes:
    output = io.BytesIO()
    with zipfile.ZipFile(
        output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        _write_archive_entries(archive, package, entries, zip_date)
    return output.getvalue()


def validate(package: Path) -> list[str]:
    errors: list[str] = []
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    try:
        manifest_entries = read_manifest(manifest, package)
        sums_entries = read_manifest(sums, package)
    except (OSError, UnicodeError, ValueError) as error:
        return [str(error)]

    expected_sums = {relative: digest for relative, digest in manifest_entries}
    expected_sums[manifest.name] = sha256_file(manifest)
    if dict(sums_entries) != dict(sorted(expected_sums.items())):
        errors.append("SHA256SUMS does not equal MANIFEST.sha256 plus its digest")
    for relative, digest in sums_entries:
        path = safe_file(package, relative)
        if not path.is_file():
            errors.append(f"missing release file: {relative}")
        elif sha256_file(path) != digest:
            errors.append(f"local hash mismatch: {relative}")

    try:
        archive_path_ = archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        expected_zip_date = zip_date_from_name(package, archive_path_)
        release_day = datetime.date(*expected_zip_date[:3]).isoformat()
        metadata_path = package / "zenodo_metadata.json"
        if metadata_path.is_file():
            metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
            if metadata.get("publication_date") != release_day:
                errors.append("metadata publication_date differs from release ZIP date")
        cff_path = package / "CITATION.cff"
        if cff_path.is_file():
            match = re.search(r"(?m)^date-released:\s*(\d{4}-\d{2}-\d{2})\s*$", cff_path.read_text(encoding="utf-8"))
            if match is not None and match.group(1) != release_day:
                errors.append("CITATION.cff date-released differs from release ZIP date")
        with zipfile.ZipFile(archive_path_) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            archive_entries = list(sums_entries)
            if any(info.filename.endswith("/SHA256SUMS") for info in infos):
                archive_entries.append(("SHA256SUMS", sha256_file(sums)))
                archive_entries.sort(key=lambda item: item[0])
            expected_names = [
                f"{package.name}/{relative}" for relative, _ in sorted(archive_entries)
            ]
            if names != expected_names:
                errors.append("ZIP membership or ordering differs from SHA256SUMS")
            if len({name.casefold() for name in names}) != len(names):
                errors.append("ZIP contains duplicate case-folded members")
            for info, (relative, digest) in zip(infos, sorted(archive_entries)):
                pure = PurePosixPath(info.filename)
                if pure.is_absolute() or ".." in pure.parts:
                    errors.append(f"unsafe ZIP member: {info.filename}")
                if info.date_time != expected_zip_date:
                    errors.append(f"noncanonical ZIP timestamp: {info.filename}")
                if sha256_bytes(archive.read(info)) != digest:
                    errors.append(f"ZIP member hash mismatch: {relative}")
        if archive_path_.read_bytes() != _canonical_archive_bytes(
            package, archive_entries, expected_zip_date
        ):
            errors.append("ZIP envelope differs from canonical deterministic build")
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic release rebuild tool.")
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--include",
        action="append",
        default=[],
        help="package-relative file to add deliberately to each release set",
    )
    args = parser.parse_args()
    package = Path(args.package_path).resolve()
    if not package.is_dir():
        print(f"FAIL: invalid directory: {package}")
        return 1

    try:
        if not args.check:
            refresh(package, tuple(args.include))
        errors = validate(package)
    except (OSError, UnicodeError, ValueError) as error:
        errors = [str(error)]

    if errors:
        for error in errors:
            print(f"FAIL {package.name}: {error}")
        return 1
    print(f"OK {package.name}: manifests and deterministic ZIP agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```
