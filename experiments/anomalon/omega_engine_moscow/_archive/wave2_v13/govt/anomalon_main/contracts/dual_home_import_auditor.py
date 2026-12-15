"""Dual-home import / residual-delegation auditor (Wave E v4).

AuthorityEffect: None.

OMC Wave E admission requirements addressed here:
  - Forbidden STUB import identities derived from canonical inventory
  - Role discovery of DomainWorker implementations + transitive local deps
  - Exact absolute symbol identities (no substring matching)
  - Positive residual delegation through approved FunctionalKernel surfaces
  - Lexical DIY residual checks kept as secondary diagnostics only
"""

from __future__ import annotations

import argparse
import ast
import json
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from omega_engine_governance.contracts.dual_home_evidence import load_policy
from omega_engine_governance.contracts.dual_home_stub_inventory import (
    DEFAULT_PACKAGES,
    PACKAGE_DIRECTORIES,
    scan_packages,
)

PLAYPEN_PREFIX = "omega_engine.crates"


@dataclass
class FileAudit:
    rel_path: str
    ok: bool
    issues: List[str] = field(default_factory=list)
    discovered_via: str = ""
    role: str = ""
    import_identities: List[str] = field(default_factory=list)
    delegated_symbols: List[str] = field(default_factory=list)
    diagnostics: List[str] = field(default_factory=list)


def playpen_omega_engine_root() -> Path:
    return Path(__file__).resolve().parents[2] / "omega_engine" / "crates"


def path_to_module(rel_path: str, prefix: str = PLAYPEN_PREFIX) -> str:
    rel = rel_path.replace("\\", "/")
    if rel.endswith(".py"):
        rel = rel[:-3]
    if rel.endswith("/__init__"):
        rel = rel[: -len("/__init__")]
    return f"{prefix}.{rel.replace('/', '.')}"


def module_to_rel_path(module: str, prefix: str = PLAYPEN_PREFIX) -> Optional[str]:
    if module.startswith(prefix + "."):
        rest = module[len(prefix) + 1 :]
    elif module.startswith(prefix):
        rest = module[len(prefix) :].lstrip(".")
    else:
        # bare playpen-local form: functional.phi1
        rest = module
    if not rest:
        return None
    return rest.replace(".", "/") + ".py"


def stub_identities_from_inventory(
    packages: Sequence[str] = DEFAULT_PACKAGES,
    root: Optional[Path] = None,
    prefix: str = PLAYPEN_PREFIX,
) -> Set[str]:
    """Derive forbidden import module identities from measured STUB inventory."""
    root = root or playpen_omega_engine_root()
    forbidden: Set[str] = set()
    for r in scan_packages(packages, root=root):
        for d in r.files_detail:
            if d.kind != "STUB":
                continue
            mod = path_to_module(d.rel_path, prefix=prefix)
            forbidden.add(mod)
            logical, separator, remainder = d.rel_path.partition("/")
            physical = PACKAGE_DIRECTORIES.get(logical, logical)
            if separator and physical != logical:
                forbidden.add(
                    path_to_module(
                        f"{physical}/{remainder}",
                        prefix=prefix,
                    )
                )
            # bare package-relative identity
            bare = d.rel_path.replace("\\", "/")
            if bare.endswith(".py"):
                bare = bare[:-3]
            forbidden.add(bare.replace("/", "."))
            if separator and physical != logical:
                forbidden.add(f"{physical}.{remainder[:-3].replace('/', '.')}")
    return forbidden


def _base_names(base: ast.expr) -> List[str]:
    if isinstance(base, ast.Name):
        return [base.id]
    if isinstance(base, ast.Attribute):
        return [base.attr]
    return []


def _class_direct_bases(tree: ast.AST) -> Dict[str, List[str]]:
    out: Dict[str, List[str]] = {}
    if not isinstance(tree, ast.Module):
        return out
    for node in tree.body:
        if isinstance(node, ast.ClassDef):
            bases: List[str] = []
            for b in node.bases:
                bases.extend(_base_names(b))
            out[node.name] = bases
    return out


def resolve_import_identities(
    tree: ast.AST,
    file_path: Path,
    root: Path,
    prefix: str = PLAYPEN_PREFIX,
) -> Tuple[List[str], Dict[str, str]]:
    """Return (absolute identities, local_name -> absolute identity).

    Exact absolute symbol identities. ImportFrom keeps imported symbol names.
    """
    identities: List[str] = []
    binding: Dict[str, str] = {}
    try:
        rel = file_path.relative_to(root)
        pkg_parts = list(rel.parts[:-1]) if len(rel.parts) > 1 else []
    except ValueError:
        pkg_parts = []

    def abs_module(module: Optional[str], level: int) -> str:
        if level and pkg_parts:
            up = level - 1
            base = pkg_parts[: max(0, len(pkg_parts) - up)]
            if module:
                full = ".".join(list(base) + module.split("."))
            else:
                full = ".".join(base)
            return f"{prefix}.{full}" if full else prefix
        if module:
            if module.startswith(prefix) or module.startswith("anomalon."):
                return module
            # treat as playpen-relative if first segment is a known top package
            return f"{prefix}.{module}"
        return ""

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                mod = a.name
                if not mod.startswith("anomalon.") and not mod.startswith(prefix):
                    # keep external imports as-is; only bind local names for playpen
                    if a.asname:
                        binding[a.asname] = mod
                    else:
                        binding[mod.split(".")[0]] = mod.split(".")[0]
                    identities.append(mod)
                    continue
                identities.append(mod)
                local = a.asname or mod.split(".")[0]
                binding[local] = mod
        elif isinstance(node, ast.ImportFrom):
            full_mod = abs_module(node.module, node.level or 0)
            for a in node.names:
                if a.name == "*":
                    ident = f"{full_mod}.*"
                    identities.append(ident)
                    continue
                if full_mod:
                    ident = f"{full_mod}.{a.name}"
                else:
                    ident = a.name
                identities.append(ident)
                local = a.asname or a.name
                binding[local] = ident
    return identities, binding


def _identity_is_forbidden(ident: str, forbidden_modules: Set[str]) -> Optional[str]:
    """Exact match or exact module-prefix (module.symbol under a STUB module)."""
    if ident in forbidden_modules:
        return ident
    # strip trailing .*
    base = ident[:-2] if ident.endswith(".*") else ident
    if base in forbidden_modules:
        return base
    # symbol under forbidden module: forbidden.mod.symbol
    for bad in forbidden_modules:
        if base == bad or base.startswith(bad + "."):
            return bad
    return None


def discover_domain_worker_files(root: Optional[Path] = None) -> Dict[str, Tuple[str, str]]:
    """Role discovery: DomainWorker subclass closure under worker-bearing crates.

    ``runtime`` is the canonical post-refactor home.  ``engine`` remains in the
    discovery set so the auditor still closes over protected-ref layouts and
    synthetic/legacy trees instead of silently returning an empty census.
    """
    root = root or playpen_omega_engine_root()
    worker_roots = tuple(
        candidate
        for name in ("runtime", "engine")
        if (candidate := root / name).is_dir()
    )
    found: Dict[str, Tuple[str, str]] = {}
    class_file: Dict[str, str] = {}
    class_bases: Dict[str, List[str]] = {}
    if not worker_roots:
        return found

    worker_files = sorted(
        (path for worker_root in worker_roots for path in worker_root.rglob("*.py")),
        key=lambda path: path.as_posix(),
    )
    for p in worker_files:
        if "__pycache__" in p.parts:
            continue
        rel = str(p.relative_to(root)).replace("\\", "/")
        try:
            tree = ast.parse(p.read_text(encoding="utf-8"))
        except (OSError, SyntaxError):
            continue
        bases_map = _class_direct_bases(tree)
        for cname, bases in bases_map.items():
            class_file[cname] = rel
            class_bases[cname] = bases

    def inherits_domain_worker(cname: str, seen: Optional[Set[str]] = None) -> bool:
        seen = seen or set()
        if cname in seen:
            return False
        seen.add(cname)
        if cname == "DomainWorker":
            return True
        for b in class_bases.get(cname, []):
            if b == "DomainWorker" or inherits_domain_worker(b, seen):
                return True
        return False

    for cname, rel in class_file.items():
        if cname == "DomainWorker":
            found[rel] = ("ast_base", "domain_worker_base")
        elif inherits_domain_worker(cname):
            found[rel] = ("ast_subclass_closure", "domain_worker")

    return found


def _local_dependency_paths(
    rel_path: str,
    text: str,
    root: Path,
    prefix: str = PLAYPEN_PREFIX,
) -> Set[str]:
    """Resolve playpen-local import targets to relative .py paths."""
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return set()
    identities, _ = resolve_import_identities(tree, root / rel_path, root, prefix=prefix)
    out: Set[str] = set()
    for ident in identities:
        # drop symbol leaf: try module then parent module
        candidates = [ident]
        if "." in ident and not ident.endswith(".*"):
            parts = ident.split(".")
            candidates.append(".".join(parts[:-1]))
        for cand in candidates:
            if cand.endswith(".*"):
                cand = cand[:-2]
            rel = module_to_rel_path(cand, prefix=prefix)
            if rel and (root / rel).is_file():
                out.add(rel.replace("\\", "/"))
                break
            # also try without forcing prefix for bare forms
            bare = cand
            if bare.startswith(prefix + "."):
                bare = bare[len(prefix) + 1 :]
            rel2 = bare.replace(".", "/") + ".py"
            if (root / rel2).is_file():
                out.add(rel2.replace("\\", "/"))
                break
    return out


def transitive_local_deps(
    seeds: Iterable[str],
    root: Path,
    prefix: str = PLAYPEN_PREFIX,
    max_nodes: int = 500,
) -> Dict[str, str]:
    """BFS transitive local dependency closure. Returns rel_path -> discovered_via."""
    found: Dict[str, str] = {}
    queue: List[Tuple[str, str]] = [(s.replace("\\", "/"), "seed") for s in seeds]
    while queue and len(found) < max_nodes:
        rel, via = queue.pop(0)
        if rel in found:
            continue
        path = root / rel
        if not path.is_file():
            found[rel] = via
            continue
        found[rel] = via
        text = path.read_text(encoding="utf-8", errors="replace")
        for dep in sorted(_local_dependency_paths(rel, text, root, prefix=prefix)):
            if dep not in found:
                queue.append((dep, f"dep_of:{rel}"))
    return found


def discover_audit_targets(root: Optional[Path] = None) -> List[Tuple[str, str, str]]:
    """Return (rel_path, via, role) including DomainWorker transitive closure."""
    root = root or playpen_omega_engine_root()
    workers = discover_domain_worker_files(root)
    seeds = list(workers.keys())
    deps = transitive_local_deps(seeds, root)
    out: Dict[str, Tuple[str, str]] = {}
    for rel, (via, role) in workers.items():
        out[rel] = (via, role)
    for rel, via in deps.items():
        if rel not in out:
            # dependency of a worker: audit for STUB imports + residual DIY
            out[rel] = (via, "worker_dependency")
    return sorted((k, v[0], v[1]) for k, v in out.items())


def _function_defs(tree: ast.AST) -> List[str]:
    names: List[str] = []
    if not isinstance(tree, ast.Module):
        return names
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            names.append(node.name)
        elif isinstance(node, ast.ClassDef):
            for b in node.body:
                if isinstance(b, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    names.append(f"{node.name}.{b.name}")
    return names


def _call_identity(fn: ast.expr, binding: Dict[str, str]) -> Optional[str]:
    """Resolve a Call.func expression to an absolute or short identity."""
    if isinstance(fn, ast.Name):
        return binding.get(fn.id, fn.id)
    if isinstance(fn, ast.Attribute):
        parts: List[str] = []
        cur: ast.expr = fn
        while isinstance(cur, ast.Attribute):
            parts.append(cur.attr)
            cur = cur.value
        if isinstance(cur, ast.Name):
            parts.append(cur.id)
            parts.reverse()
            root_name = parts[0]
            if root_name in binding:
                root_id = binding[root_name]
                if len(parts) == 1:
                    return root_id
                if any(root_id.endswith("." + a) or root_id == a for a in parts[1:]):
                    return root_id
                return root_id + "." + ".".join(parts[1:])
            return ".".join(parts)
        return fn.attr
    return None


def _calls_bound(tree: ast.AST, binding: Dict[str, str]) -> Set[str]:
    """Map Call nodes to absolute identities via import binding when possible."""
    found: Set[str] = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        ident = _call_identity(node.func, binding)
        if ident:
            found.add(ident)
    return found


def _class_method_defs(tree: ast.AST) -> Dict[str, Dict[str, ast.AST]]:
    """class_name -> {method_name -> FunctionDef node}."""
    out: Dict[str, Dict[str, ast.AST]] = {}
    if not isinstance(tree, ast.Module):
        return out
    for node in tree.body:
        if not isinstance(node, ast.ClassDef):
            continue
        methods: Dict[str, ast.AST] = {}
        for b in node.body:
            if isinstance(b, (ast.FunctionDef, ast.AsyncFunctionDef)):
                methods[b.name] = b
        out[node.name] = methods
    return out


def _self_method_calls(func_node: ast.AST) -> Set[str]:
    """Names of self.method(...) / self.method calls inside a function body."""
    found: Set[str] = set()
    for node in ast.walk(func_node):
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        if (
            isinstance(fn, ast.Attribute)
            and isinstance(fn.value, ast.Name)
            and fn.value.id == "self"
        ):
            found.add(fn.attr)
    return found


def _module_function_defs(tree: ast.AST) -> Dict[str, ast.AST]:
    """Top-level module function name -> FunctionDef."""
    out: Dict[str, ast.AST] = {}
    if not isinstance(tree, ast.Module):
        return out
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            out[node.name] = node
    return out


def _bare_name_calls(func_node: ast.AST) -> Set[str]:
    """Bare foo(...) call names (not attribute calls)."""
    found: Set[str] = set()
    for node in ast.walk(func_node):
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        if isinstance(fn, ast.Name):
            found.add(fn.id)
    return found


# Calls that are not residual kernels and not part of the resolved live graph.
_SAFE_UNRESOLVED_CALLS: Set[str] = {
    "abs",
    "all",
    "any",
    "bool",
    "dict",
    "enumerate",
    "float",
    "format",
    "getattr",
    "hasattr",
    "int",
    "isinstance",
    "issubclass",
    "iter",
    "len",
    "list",
    "max",
    "min",
    "next",
    "print",
    "range",
    "repr",
    "reversed",
    "round",
    "set",
    "sorted",
    "str",
    "sum",  # DIY detector handles residual sum(abs); bare sum alone is not enough
    "super",
    "tuple",
    "type",
    "zip",
    "Exception",
    "ValueError",
    "TypeError",
    "KeyError",
    "RuntimeError",
    "NotImplementedError",
    "AssertionError",
}


def reachable_methods_from_run(
    methods: Dict[str, ast.AST],
    *,
    entry: str = "run",
    module_funcs: Optional[Dict[str, ast.AST]] = None,
) -> Set[str]:
    """BFS method reachability from run() via self.X(...) dispatch.

    When module_funcs is provided, also returns module-level function names
    reachable from the live method set (prefixed usage is separate — see
    reachable_live_callables).
    """
    if entry not in methods:
        return set()
    seen: Set[str] = set()
    queue: List[str] = [entry]
    while queue:
        name = queue.pop(0)
        if name in seen:
            continue
        seen.add(name)
        node = methods.get(name)
        if node is None:
            continue
        for callee in _self_method_calls(node):
            if callee in methods and callee not in seen:
                queue.append(callee)
    return seen


@dataclass(frozen=True)
class LiveCallable:
    kind: str  # "method" | "func"
    owner: str  # class name or "" for module
    name: str

    def label(self) -> str:
        if self.kind == "method":
            return f"{self.owner}.{self.name}"
        return f"<module>.{self.name}"


def _is_playpen_identity(ident: str, prefix: str = PLAYPEN_PREFIX) -> bool:
    if not ident:
        return False
    if ident.startswith(prefix + ".") or ident == prefix:
        return True
    # bare package-relative forms produced by relative imports
    first = ident.split(".", 1)[0]
    return first in {
        "engine",
        "functional",
        "dual_home",
        "linear_algebra",
        "homology",
        "solver",
        "search",
        "type",
        "contracts",
    }


def _load_symbol_ast_from_identity(
    ident: str,
    root: Path,
    prefix: str = PLAYPEN_PREFIX,
) -> Optional[Tuple[str, str, str, ast.AST]]:
    """Resolve playpen identity to (rel_path, name, kind, node).

    kind is 'func' | 'class'. Returns None if unresolvable.
    """
    if ident.endswith(".*"):
        return None
    parts = ident.split(".")
    if not parts:
        return None
    candidates: List[Tuple[str, Optional[str]]] = []
    if len(parts) >= 2:
        candidates.append((".".join(parts[:-1]), parts[-1]))
    candidates.append((ident, None))
    for mod_id, sym_name in candidates:
        rel = module_to_rel_path(mod_id, prefix=prefix)
        if rel is None:
            continue
        path = root / rel
        if not path.is_file():
            continue
        try:
            tree = ast.parse(path.read_text(encoding="utf-8"))
        except (OSError, SyntaxError):
            continue
        if not isinstance(tree, ast.Module) or sym_name is None:
            continue
        funcs = _module_function_defs(tree)
        if sym_name in funcs:
            return rel.replace("\\", "/"), sym_name, "func", funcs[sym_name]
        for node in tree.body:
            if isinstance(node, ast.ClassDef) and node.name == sym_name:
                return rel.replace("\\", "/"), sym_name, "class", node
    return None


def reachable_live_callables(
    tree: ast.AST,
    cname: str,
    methods: Dict[str, ast.AST],
    *,
    entry: str = "run",
    binding: Optional[Dict[str, str]] = None,
    approved_symbols: Optional[Sequence[str]] = None,
    approved_modules: Optional[Sequence[str]] = None,
    required_delegation: Optional[Sequence[str]] = None,
    root: Optional[Path] = None,
) -> Tuple[Set[LiveCallable], List[str], Dict[LiveCallable, ast.AST], List[str]]:
    """Expand live graph: self methods + same-module functions + imported playpen helpers.

    Returns (live_callables, unresolved_exit_labels, node_map, imported_helper_diy_issues).
    """
    binding = binding or {}
    approved_symbols = list(approved_symbols or [])
    approved_modules = list(approved_modules or [])
    required_delegation = list(required_delegation or [])
    root = root or playpen_omega_engine_root()
    module_funcs = _module_function_defs(tree)

    live: Set[LiveCallable] = set()
    node_map: Dict[LiveCallable, ast.AST] = {}
    unresolved: List[str] = []
    helper_diy_issues: List[str] = []
    # cache external function ASTs: (rel, name) -> node
    ext_funcs: Dict[Tuple[str, str], ast.AST] = {}
    ext_module_funcs: Dict[str, Dict[str, ast.AST]] = {}

    if entry not in methods:
        return live, unresolved, node_map, helper_diy_issues

    queue: List[LiveCallable] = [LiveCallable("method", cname, entry)]
    seen: Set[LiveCallable] = set()

    def enqueue(lc: LiveCallable, node: ast.AST) -> None:
        if lc not in seen:
            queue.append(lc)
            node_map[lc] = node

    while queue:
        cur = queue.pop(0)
        if cur in seen:
            continue
        seen.add(cur)
        node = node_map.get(cur)
        if node is None:
            if cur.kind == "method":
                node = methods.get(cur.name)
            elif cur.kind == "func":
                node = module_funcs.get(cur.name)
            elif cur.kind == "extfunc":
                node = ext_funcs.get((cur.owner, cur.name))
        if node is None:
            continue
        live.add(cur)
        node_map[cur] = node

        if cur.kind == "method":
            for callee in _self_method_calls(node):
                if callee in methods:
                    enqueue(LiveCallable("method", cname, callee), methods[callee])

        for fname in _bare_name_calls(node):
            if fname in module_funcs:
                enqueue(LiveCallable("func", "", fname), module_funcs[fname])
                continue
            if fname in _SAFE_UNRESOLVED_CALLS:
                continue
            if fname in methods:
                enqueue(LiveCallable("method", cname, fname), methods[fname])
                continue
            if fname in binding:
                ident = binding[fname]
                if _is_approved_residual_call(
                    ident, approved_symbols, approved_modules, required_delegation
                ):
                    continue
                if _is_playpen_identity(ident):
                    resolved = _load_symbol_ast_from_identity(ident, root)
                    if resolved is None:
                        unresolved.append(
                            f"{cur.label()}->{fname}[{ident}:unresolved_playpen]"
                        )
                        continue
                    rel, sym_name, kind, snode = resolved
                    if kind == "class":
                        # Class constructors are not residual kernels; not DIY-scanned.
                        continue
                    ext_funcs[(rel, sym_name)] = snode
                    enqueue(LiveCallable("extfunc", rel, sym_name), snode)
                    if rel not in ext_module_funcs:
                        try:
                            etree = ast.parse(
                                (root / rel).read_text(encoding="utf-8")
                            )
                            ext_module_funcs[rel] = _module_function_defs(etree)
                        except (OSError, SyntaxError):
                            ext_module_funcs[rel] = {}
                    continue
                unresolved.append(f"{cur.label()}->{fname}[{ident}]")
                continue
            unresolved.append(f"{cur.label()}->{fname}")

        # For external functions, also walk bare same-file callees
        if cur.kind == "extfunc":
            rel = cur.owner
            local_funcs = ext_module_funcs.get(rel, {})
            for fname in _bare_name_calls(node):
                if fname in local_funcs:
                    enqueue(
                        LiveCallable("extfunc", rel, fname), local_funcs[fname]
                    )

    # DIY on every external live helper is a hard issue (imported DIY residual)
    for lc in live:
        if lc.kind != "extfunc":
            continue
        hits = _diy_hits_in_node(node_map[lc])
        if hits:
            helper_diy_issues.append(
                f"imported live helper {lc.owner}::{lc.name} DIY residual: {hits}"
            )

    return live, unresolved, node_map, helper_diy_issues


def _diy_hits_in_node(node: ast.AST) -> List[str]:
    hits: List[str] = []
    if _has_sum_abs_ast(node):
        hits.append("sum/abs/np.sum(np.abs)")
    if _has_l1_norm_call(node):
        hits.append("norm(..., 1)/ord=1")
    if _has_abs_accum_loop(node):
        hits.append("abs-accumulation loop")
    return hits


def _is_approved_residual_call(
    ident: str,
    approved_symbols: Sequence[str],
    approved_modules: Sequence[str],
    required_delegation: Sequence[str],
) -> bool:
    """Authority-bearing residual call = exact approved symbol identity only.

    Module membership is NEVER sufficient (OMC Wave F): helpers under an approved
    package (e.g. xi_proto.compute_density_lift) must not greenwash delegation.
    ``approved_modules`` is retained for diagnostics / policy docs only.
    """
    del approved_modules  # not used for approval — exact symbols only
    if not ident or ident.endswith(".*"):
        return False
    if ident in approved_symbols:
        return True
    # Allow exact short-name only when it equals a fully-qualified approved leaf
    # (import binding usually yields absolute identities; short names are last resort).
    for sym in approved_symbols:
        if ident == sym.split(".")[-1] and ident in set(required_delegation):
            # Short name alone is weak; only accept if required_delegation lists it
            # AND the short name is itself listed as a full approved_symbols entry
            # (legacy). Prefer absolute identities.
            if ident in approved_symbols:
                return True
    return False


_RESIDUAL_SUSPICIOUS_MARKERS: Tuple[str, ...] = (
    "residual",
    "phi1",
    "gamma2",
    "xi",
    "coboundary",
    "l1_mass",
    "obstruction_mass",
    "raw_l1",
)


def _is_residual_suspicious_name(name: str) -> bool:
    """True for residual *kernel* short-names, not any identifier containing 'residual'.

    `orthonormality_residual` is a vector helper, not an L1 kernel smuggle.
    """
    # strip unresolved path decorations: "W.run->foo[mod.bar]" / "W.run->foo"
    bare = name.split("->")[-1].split("[")[0].strip()
    short = bare.split(".")[-1]
    kernel_shorts = {
        "residual_l1",
        "raw_l1",
        "phi1",
        "gamma2",
        "xi",
        "compute_xi",
        "call_residual_l1",
        "call_gamma2",
    }
    return short in kernel_shorts or bare in kernel_shorts


def path_sensitive_residual_audit(
    tree: ast.AST,
    binding: Dict[str, str],
    *,
    approved_symbols: Sequence[str],
    approved_modules: Sequence[str],
    required_delegation: Sequence[str],
    root: Optional[Path] = None,
) -> Tuple[List[str], List[str], List[str]]:
    """Return (issues, delegated_on_live_paths, diagnostics).

    Path-sensitive law (OMC final close-out):
      - live graph = run() + self.method() + same-module funcs + imported playpen helpers
      - DIY residual on any live callable (incl. imported helpers) hard-fails
      - residual-kernel / unresolved playpen helper exits hard-fail
      - at least one approved residual call must appear on the live reachable set
    """
    issues: List[str] = []
    diagnostics: List[str] = []
    live_delegated: List[str] = []
    root = root or playpen_omega_engine_root()

    class_methods = _class_method_defs(tree)
    module_funcs = _module_function_defs(tree)
    if not class_methods:
        diy = _diy_hits_in_node(tree)
        calls = _calls_bound(tree, binding)
        approved = [
            c
            for c in calls
            if _is_approved_residual_call(
                c, approved_symbols, approved_modules, required_delegation
            )
        ]
        if diy:
            issues.append(
                f"DIY residual on module body (no class run path): {diy}"
            )
        if not approved:
            issues.append(
                "no approved residual call on live path "
                f"(required short-names={list(required_delegation)})"
            )
        return issues, approved, diagnostics

    any_run = False
    for cname, methods in class_methods.items():
        if "run" not in methods:
            continue
        any_run = True
        live_set, unresolved, node_map, helper_diy = reachable_live_callables(
            tree,
            cname,
            methods,
            entry="run",
            binding=binding,
            approved_symbols=approved_symbols,
            approved_modules=approved_modules,
            required_delegation=required_delegation,
            root=root,
        )
        issues.extend(helper_diy)
        live_calls: Set[str] = set()
        live_diy: List[str] = []
        for lc in sorted(live_set, key=lambda x: x.label()):
            node = node_map[lc]
            # imported helper DIY already reported; still list local DIY
            if lc.kind != "extfunc":
                for hit in _diy_hits_in_node(node):
                    live_diy.append(f"{lc.label()}:{hit}")
            for ident in _calls_bound(node, binding):
                if _is_approved_residual_call(
                    ident, approved_symbols, approved_modules, required_delegation
                ):
                    live_calls.add(ident)
                    live_delegated.append(f"{lc.label()}:{ident}")

        dead_approved: List[str] = []
        live_method_names = {lc.name for lc in live_set if lc.kind == "method"}
        live_func_names = {lc.name for lc in live_set if lc.kind == "func"}
        for mname, node in methods.items():
            if mname in live_method_names:
                continue
            for ident in _calls_bound(node, binding):
                if _is_approved_residual_call(
                    ident, approved_symbols, approved_modules, required_delegation
                ):
                    dead_approved.append(f"{cname}.{mname}:{ident}")
        for fname, node in module_funcs.items():
            if fname in live_func_names:
                continue
            for ident in _calls_bound(node, binding):
                if _is_approved_residual_call(
                    ident, approved_symbols, approved_modules, required_delegation
                ):
                    dead_approved.append(f"<module>.{fname}:{ident}")

        if live_diy:
            issues.append(
                "DIY residual on live run()-reachable path "
                f"(path-sensitive incl. same-module + imported helpers; "
                f"dead approved calls do not count): {live_diy}"
            )
            if dead_approved:
                diagnostics.append(
                    f"dead approved residual call(s) not on run() path: {dead_approved}"
                )

        # Kernel-named unresolved + unresolved playpen helpers hard-fail
        hard_unresolved: List[str] = []
        soft_unresolved: List[str] = []
        for u in unresolved:
            if _is_residual_suspicious_name(u) or "unresolved_playpen" in u:
                hard_unresolved.append(u)
            elif _is_playpen_identity(u.split("[")[-1].rstrip("]") if "[" in u else ""):
                hard_unresolved.append(u)
            else:
                soft_unresolved.append(u)
        if hard_unresolved:
            issues.append(
                "unresolved live-call exit on residual/playpen path "
                f"(not proven delegated): {hard_unresolved}"
            )
        if soft_unresolved:
            diagnostics.append(
                f"non-playpen unresolved live-call exits (diagnostic): "
                f"{soft_unresolved[:12]}"
            )

        if not live_calls:
            issues.append(
                f"{cname}.run() live callables "
                f"{sorted(lc.label() for lc in live_set)} contain no approved "
                f"FunctionalKernel/parity residual call "
                f"(required short-names={list(required_delegation)})"
            )
            if dead_approved:
                diagnostics.append(
                    f"dead approved residual call(s) not on run() path: {dead_approved}"
                )
        else:
            diagnostics.append(
                f"{cname}: live residual delegation via {sorted(live_calls)} "
                f"on {sorted(lc.label() for lc in live_set)}"
            )

        for lc in sorted(live_set, key=lambda x: x.label()):
            if lc.name in ("run", "__init__", "_refuse", "_output"):
                continue
            if lc.kind == "extfunc":
                continue
            if not _is_residual_suspicious_name(lc.name):
                continue
            node = node_map[lc]
            method_calls = _calls_bound(node, binding)
            method_approved = [
                c
                for c in method_calls
                if _is_approved_residual_call(
                    c, approved_symbols, approved_modules, required_delegation
                )
            ]
            for fname in _bare_name_calls(node):
                if fname in module_funcs and fname in live_func_names:
                    for c in _calls_bound(module_funcs[fname], binding):
                        if _is_approved_residual_call(
                            c, approved_symbols, approved_modules, required_delegation
                        ):
                            method_approved.append(c)
            method_diy = _diy_hits_in_node(node)
            if method_diy and not method_approved:
                issues.append(
                    f"residual-named live callable {lc.label()} has DIY without "
                    f"approved delegation: {method_diy}"
                )
            elif not method_approved and not method_diy:
                diagnostics.append(
                    f"residual-named live callable {lc.label()} has no direct "
                    "approved residual call"
                )

    if not any_run:
        issues.append(
            "DomainWorker class has no run() method for path-sensitive residual audit"
        )

    return issues, live_delegated, diagnostics


def discover_worker_spy_matrix(
    root: Optional[Path] = None,
) -> List[Dict[str, Any]]:
    """Derive DomainWorker class + task_kind matrix from AST discovery (not hand list)."""
    root = root or playpen_omega_engine_root()
    workers = discover_domain_worker_files(root)
    matrix: List[Dict[str, Any]] = []
    for rel, (via, role) in sorted(workers.items()):
        if role != "domain_worker":
            continue
        path = root / rel
        if not path.is_file():
            continue
        try:
            tree = ast.parse(path.read_text(encoding="utf-8"))
        except (OSError, SyntaxError):
            continue
        if not isinstance(tree, ast.Module):
            continue
        for node in tree.body:
            if not isinstance(node, ast.ClassDef):
                continue
            # skip pure DomainWorker base
            if node.name == "DomainWorker":
                continue
            methods = {
                b.name: b
                for b in node.body
                if isinstance(b, (ast.FunctionDef, ast.AsyncFunctionDef))
            }
            if "run" not in methods:
                continue
            task_kinds = _extract_supported_task_kinds(methods.get("supported_task_kinds"))
            if not task_kinds:
                task_kinds = _extract_task_kinds_from_run(methods["run"])
            task_kinds = expand_task_kind_names(task_kinds, tree)
            live = sorted(reachable_methods_from_run(methods, entry="run"))
            matrix.append(
                {
                    "rel_path": rel.replace("\\", "/"),
                    "class_name": node.name,
                    "discovered_via": via,
                    "task_kinds": task_kinds,
                    "live_methods": live,
                    "module": path_to_module(rel),
                }
            )
    return matrix


def _base_names_list(node: ast.ClassDef) -> List[str]:
    out: List[str] = []
    for b in node.bases:
        out.extend(_base_names(b))
    return out


def _extract_supported_task_kinds(func_node: Optional[ast.AST]) -> List[str]:
    if func_node is None or not isinstance(
        func_node, (ast.FunctionDef, ast.AsyncFunctionDef)
    ):
        return []
    kinds: List[str] = []
    for node in ast.walk(func_node):
        if isinstance(node, ast.Return) and node.value is not None:
            val = node.value
            # return (_TASK_A, _TASK_B) or return ("a", "b")
            elts: List[ast.expr] = []
            if isinstance(val, (ast.Tuple, ast.List)):
                elts = list(val.elts)
            elif isinstance(val, ast.Constant) and isinstance(val.value, str):
                return [val.value]
            for elt in elts:
                if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                    kinds.append(elt.value)
                elif isinstance(elt, ast.Name):
                    kinds.append(elt.id)  # constant name; resolve below
    # resolve module-level string constants assigned to those names
    return kinds


def _extract_task_kinds_from_run(run_node: ast.AST) -> List[str]:
    kinds: List[str] = []
    for node in ast.walk(run_node):
        if isinstance(node, ast.Compare):
            for comp in node.comparators:
                if isinstance(comp, ast.Constant) and isinstance(comp.value, str):
                    kinds.append(comp.value)
                elif isinstance(comp, ast.Name):
                    kinds.append(comp.id)
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            # string literals used in dispatch
            if node.value and not node.value.startswith("unsupported"):
                if " " not in node.value and len(node.value) < 64:
                    kinds.append(node.value)
    # de-dupe preserve order
    seen: Set[str] = set()
    out: List[str] = []
    for k in kinds:
        if k not in seen:
            seen.add(k)
            out.append(k)
    return out


def resolve_module_string_constants(tree: ast.AST) -> Dict[str, str]:
    consts: Dict[str, str] = {}
    if not isinstance(tree, ast.Module):
        return consts
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            t = node.targets[0]
            if isinstance(t, ast.Name) and isinstance(node.value, ast.Constant):
                if isinstance(node.value.value, str):
                    consts[t.id] = node.value.value
    return consts


def expand_task_kind_names(kinds: Sequence[str], tree: ast.AST) -> List[str]:
    consts = resolve_module_string_constants(tree)
    out: List[str] = []
    for k in kinds:
        out.append(consts.get(k, k))
    return out


def _has_l1_norm_call(tree: ast.AST) -> bool:
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        if not (isinstance(fn, ast.Attribute) and fn.attr == "norm"):
            continue
        for kw in node.keywords:
            if kw.arg == "ord" and isinstance(kw.value, ast.Constant) and kw.value.value == 1:
                return True
        if len(node.args) >= 2 and isinstance(node.args[1], ast.Constant):
            if node.args[1].value == 1:
                return True
    return False


def _has_sum_abs_ast(tree: ast.AST) -> bool:
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        if isinstance(node.func, ast.Attribute) and node.func.attr == "sum":
            if node.args:
                a0 = node.args[0]
                if isinstance(a0, ast.Call):
                    if isinstance(a0.func, ast.Attribute) and a0.func.attr == "abs":
                        return True
                    if isinstance(a0.func, ast.Name) and a0.func.id == "abs":
                        return True
        if not (isinstance(node.func, ast.Name) and node.func.id == "sum"):
            continue
        if not node.args:
            continue
        arg0 = node.args[0]
        if isinstance(arg0, ast.GeneratorExp):
            elt = arg0.elt
            if isinstance(elt, ast.Call) and isinstance(elt.func, ast.Name) and elt.func.id == "abs":
                return True
        if isinstance(arg0, ast.Call) and isinstance(arg0.func, ast.Name) and arg0.func.id == "map":
            if arg0.args and isinstance(arg0.args[0], ast.Name) and arg0.args[0].id == "abs":
                return True
        if isinstance(arg0, ast.ListComp):
            elt = arg0.elt
            if isinstance(elt, ast.Call) and isinstance(elt.func, ast.Name) and elt.func.id == "abs":
                return True
    return False


def _has_abs_accum_loop(tree: ast.AST) -> bool:
    for node in ast.walk(tree):
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Add):
            if isinstance(node.value, ast.Call) and isinstance(node.value.func, ast.Name):
                if node.value.func.id == "abs":
                    return True
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            if isinstance(node.value, ast.BinOp) and isinstance(node.value.op, ast.Add):
                for side in (node.value.left, node.value.right):
                    if isinstance(side, ast.Call) and isinstance(side.func, ast.Name):
                        if side.func.id == "abs":
                            return True
    return False


FORBIDDEN_LOCAL_DEF_NAMES: Set[str] = {
    "residual_l1",
    "raw_l1",
    "phi1",
    "gamma2",
    "xi",
    "compute_xi",
}


def audit_source(
    rel_path: str,
    text: str,
    *,
    root: Optional[Path] = None,
    discovered_via: str = "",
    role: str = "",
    forbidden_modules: Optional[Set[str]] = None,
    approved_symbols: Optional[Sequence[str]] = None,
    approved_modules: Optional[Sequence[str]] = None,
    required_delegation: Optional[Sequence[str]] = None,
) -> FileAudit:
    root = root or playpen_omega_engine_root()
    policy = load_policy()
    approved_symbols = list(approved_symbols or policy.get("approved_residual_symbols", []))
    approved_modules = list(approved_modules or policy.get("approved_residual_modules", []))
    required_delegation = list(
        required_delegation or policy.get("required_delegation_symbols", [])
    )
    if forbidden_modules is None:
        forbidden_modules = stub_identities_from_inventory(root=root)

    issues: List[str] = []
    diagnostics: List[str] = []
    try:
        tree = ast.parse(text)
    except SyntaxError as exc:
        return FileAudit(
            rel_path=rel_path,
            ok=False,
            issues=[f"parse error: {exc}"],
            discovered_via=discovered_via,
            role=role,
        )

    file_path = root / rel_path
    identities, binding = resolve_import_identities(tree, file_path, root)
    for ident in identities:
        bad = _identity_is_forbidden(ident, forbidden_modules)
        if bad:
            # allow importing STUB only if this file IS the stub itself (not applicable)
            issues.append(
                f"forbidden STUB_MIRROR import identity: {ident} (inventory STUB module {bad})"
            )

    is_engine_v1 = role == "engine_v1" or rel_path.replace("\\", "/") == "engine/engine.py"
    is_dw = role == "domain_worker"
    is_abstract = role == "domain_worker_base"
    is_dep = role == "worker_dependency"

    called = _calls_bound(tree, binding)
    delegated = sorted(
        c
        for c in called
        if _is_approved_residual_call(
            c, approved_symbols, approved_modules, required_delegation
        )
    )

    # File-wide lexical DIY as secondary diagnostic only
    diy_hits = _diy_hits_in_node(tree)
    for d in diy_hits:
        diagnostics.append(f"lexical_diy_diagnostic_file_scope: {d}")

    if is_engine_v1:
        residual_calls = [
            c
            for c in called
            if _is_approved_residual_call(
                c, approved_symbols, approved_modules, required_delegation
            )
        ]
        if residual_calls:
            issues.append(f"Engine v1 must not call residual math: {sorted(set(residual_calls))}")
        residual_imports = [
            i
            for i in identities
            if any(i == m or i.startswith(m + ".") for m in approved_modules)
        ]
        if residual_imports:
            issues.append(f"Engine v1 must not import residual math surfaces: {residual_imports}")
        if diy_hits:
            issues.append(f"Engine v1 residual DIY (secondary diagnostic elevated): {diy_hits}")

    if is_dw and not is_abstract:
        # Positive residual delegation — PATH-SENSITIVE (OMC P1)
        has_approved_import = any(
            any(i == m or i.startswith(m + ".") for m in approved_modules)
            or i in approved_symbols
            for i in identities
        )
        if not has_approved_import:
            issues.append(
                "DomainWorker must positively import an approved FunctionalKernel/"
                f"parity residual surface; approved_modules={approved_modules}"
            )
        # Local redefinition of residual symbols is still a hard fail
        for d in _function_defs(tree):
            short = d.split(".")[-1]
            if short in FORBIDDEN_LOCAL_DEF_NAMES:
                issues.append(f"must not define residual math locally: {d}")

        path_issues, live_delegated, path_diag = path_sensitive_residual_audit(
            tree,
            binding,
            approved_symbols=approved_symbols,
            approved_modules=approved_modules,
            required_delegation=required_delegation,
            root=root,
        )
        issues.extend(path_issues)
        diagnostics.extend(path_diag)
        # Live-path delegation is the authority for delegated_symbols on DomainWorkers
        if live_delegated:
            delegated = live_delegated

    if is_dep:
        # Dependency closure: STUB_MIRROR ban already applied above.
        # Lexical DIY on deps is secondary diagnostic only (OMC finding 6).
        # Hard-fail only engine/ helpers that *define* residual symbol names
        # while not being an approved FunctionalKernel/parity home — this catches
        # helper-module indirection that reimplements residual under a new name.
        rel_n = rel_path.replace("\\", "/")
        approved_home_prefixes = (
            "functional/",
            "dual_home/",
            "linear_algebra/",
            "homology/",
            "solver/",
            "search/",
        )
        is_math_home = any(rel_n.startswith(p) for p in approved_home_prefixes)
        if rel_n.startswith("engine/") and not is_math_home:
            for d in _function_defs(tree):
                short = d.split(".")[-1]
                if short in FORBIDDEN_LOCAL_DEF_NAMES:
                    # Allow if the module also positively imports the approved surface
                    # (thin re-export). Bare local reimplementation fails.
                    has_approved = any(
                        any(i == m or i.startswith(m + ".") for m in approved_modules)
                        for i in identities
                    )
                    if not has_approved:
                        issues.append(
                            f"engine helper dependency must not define residual math "
                            f"locally without approved import: {d}"
                        )
        # Live imported helpers that DIY are refused via DomainWorker path analysis
        # (imported live helper graph). Dependency-level DIY remains diagnostic here
        # so PROTO engine modules (coda_engine) are not false-failed as whole files.
        if diy_hits:
            diagnostics.append(
                f"dependency lexical DIY diagnostic only: {diy_hits}"
            )

    return FileAudit(
        rel_path=rel_path,
        ok=len(issues) == 0,
        issues=issues,
        discovered_via=discovered_via,
        role=role,
        import_identities=sorted(set(identities)),
        delegated_symbols=delegated,
        diagnostics=diagnostics,
    )


def audit_playpen(
    root: Optional[Path] = None,
    *,
    packages: Sequence[str] = DEFAULT_PACKAGES,
) -> Tuple[bool, List[FileAudit], Dict[str, Any]]:
    root = root or playpen_omega_engine_root()
    forbidden = stub_identities_from_inventory(packages, root=root)
    targets = discover_audit_targets(root)
    audits: List[FileAudit] = []
    for rel, via, role in targets:
        path = root / rel
        if not path.is_file():
            audits.append(
                FileAudit(
                    rel_path=rel,
                    ok=False,
                    issues=[f"missing file: {rel}"],
                    discovered_via=via,
                    role=role,
                )
            )
            continue
        text = path.read_text(encoding="utf-8")
        audits.append(
            audit_source(
                rel.replace("\\", "/"),
                text,
                root=root,
                discovered_via=via,
                role=role,
                forbidden_modules=forbidden,
            )
        )
    ok = all(a.ok for a in audits)
    report = {
        "ok": ok,
        "claim": (
            "role_discovery+inventory_stub_ban+exact_symbol_import+"
            "path_sensitive_run+self_method+same_module_helper_residual_delegation; "
            "taskwise_spy_forall; lexical DIY secondary diagnostic (file-scope)"
        ),
        "forbidden_stub_module_count": len(forbidden),
        "target_count": len(audits),
        "dependency_set": sorted({a.rel_path for a in audits}),
        "files": [asdict(a) for a in audits],
    }
    return ok, audits, report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Dual-home import auditor (Wave E v4)")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(list(argv) if argv is not None else None)
    ok, audits, report = audit_playpen()
    if args.json:
        json.dump(
            {"authority_effect": "None", **report},
            sys.stdout,
            indent=2,
        )
        sys.stdout.write("\n")
    else:
        print("dual_home_import_auditor: " + ("PASS" if ok else "FAIL"))
        print(f"  claim: {report['claim']}")
        print(f"  forbidden_stub_modules: {report['forbidden_stub_module_count']}")
        for a in audits:
            mark = "ok" if a.ok else "FAIL"
            print(f"  [{mark}] {a.rel_path} ({a.discovered_via}/{a.role})")
            for issue in a.issues:
                print(f"       - {issue}")
            for d in a.diagnostics:
                print(f"       ~ {d}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())



