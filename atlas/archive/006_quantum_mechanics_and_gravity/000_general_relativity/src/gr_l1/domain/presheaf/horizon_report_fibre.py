"""Finite horizon report-fibre invariance, LGGR witnesses, and observer refinement.

Implements exact finite integer/Fraction models of:
1. DER-12800 / DER-12802 reversible-step report-fibre invariance and
   the 2x2 Hadamard integer-linear inverse 1/2-extension obstruction.
2. Local-Green / Global-Red (LGGR) non-factorization witness dichotomy
   (``WorldLGGRWitness.lean``).
3. Observer-directed strict refinement reverse-factorization, n^2 pair budget,
   Nat prefix non-attainment (``ghost_unrealized``), and explicit ScopeFence
   (``WorldObserverDirectedColimitNoGo.lean``).

Zero floating-point literals, zero numpy/scipy/cmath imports.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Generic, TypeVar

from gr_l1.domain.result import DomainError, Err, Ok, Result

T = TypeVar("T")
G = TypeVar("G")
H = TypeVar("H")

MAX_CARRIER_SIZE: int = 4096
MAX_OBSERVER_CHAIN_STATES: int = 256


def _is_forbidden_float_or_complex(value: object) -> bool:
    if isinstance(value, (float, complex)):
        return True
    cls_name = type(value).__name__.lower()
    return "float" in cls_name or "complex" in cls_name


def _coerce_exact_int(value: object, label: str = "integer") -> Result[int, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} forbids bool: {value!r}"),
            refusal=True,
        )
    if _is_forbidden_float_or_complex(value):
        return Err(
            DomainError("FLOAT_FORBIDDEN", f"{label} forbids float/complex: {value!r}"),
            refusal=True,
        )
    if type(value) is int or isinstance(value, int):
        return Ok(int(value))
    return Err(
        DomainError("INVALID_SCALAR", f"{label} expected int, got {type(value).__name__}"),
        refusal=True,
    )


def _check_no_float_value(value: object, label: str) -> Result[None, DomainError]:
    if _is_forbidden_float_or_complex(value):
        return Err(
            DomainError("FLOAT_FORBIDDEN", f"{label} forbids float/complex: {value!r}"),
            refusal=True,
        )
    return Ok(None)


@dataclass(frozen=True, slots=True)
class ReversibleReadbackReport:
    """DER-12800 / DER-12802 finite reversible-step report-fibre invariance report."""

    carrier_size: int
    report_has_readback: bool
    stepped_has_readback: bool
    readback_after_step_iff: bool
    supplied_readback_valid: bool | None
    stepped_readback_valid: bool | None
    original_fibre_sizes: tuple[tuple[int, int], ...]
    stepped_fibre_sizes: tuple[tuple[int, int], ...]
    fibre_sizes_preserved: bool
    collision_pairs_before: int
    collision_pairs_after: int
    max_multiplicity_before: int
    max_multiplicity_after: int
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReversibleReadbackReport):
            return False
        return (
            self.carrier_size,
            self.report_has_readback,
            self.stepped_has_readback,
            self.readback_after_step_iff,
            self.supplied_readback_valid,
            self.stepped_readback_valid,
            self.original_fibre_sizes,
            self.stepped_fibre_sizes,
            self.fibre_sizes_preserved,
            self.collision_pairs_before,
            self.collision_pairs_after,
            self.max_multiplicity_before,
            self.max_multiplicity_after,
            self.authority_effect,
        ) == (
            other.carrier_size,
            other.report_has_readback,
            other.stepped_has_readback,
            other.readback_after_step_iff,
            other.supplied_readback_valid,
            other.stepped_readback_valid,
            other.original_fibre_sizes,
            other.stepped_fibre_sizes,
            other.fibre_sizes_preserved,
            other.collision_pairs_before,
            other.collision_pairs_after,
            other.max_multiplicity_before,
            other.max_multiplicity_after,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class HadamardObstructionReport:
    """DER-12800 integer-linear Hadamard inverse obstruction report."""

    matrix: tuple[tuple[int, int], tuple[int, int]]
    determinant: int
    matrix_squared: tuple[tuple[int, int], tuple[int, int]]
    k_squared_is_twice_identity: bool
    is_injective: bool
    has_integer_inverse: bool
    requires_half_extension: bool
    rational_inverse: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None
    no_integer_preimage_witness: tuple[int, int] | None
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HadamardObstructionReport):
            return False
        return (
            self.matrix,
            self.determinant,
            self.matrix_squared,
            self.k_squared_is_twice_identity,
            self.is_injective,
            self.has_integer_inverse,
            self.requires_half_extension,
            self.rational_inverse,
            self.no_integer_preimage_witness,
            self.authority_effect,
        ) == (
            other.matrix,
            other.determinant,
            other.matrix_squared,
            other.k_squared_is_twice_identity,
            other.is_injective,
            other.has_integer_inverse,
            other.requires_half_extension,
            other.rational_inverse,
            other.no_integer_preimage_witness,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class LGGRWitness(Generic[T]):
    """Concrete Local-Green / Global-Red separation witness."""

    left: T
    right: T
    local_value: object
    global_left: object
    global_right: object

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LGGRWitness):
            return False
        return (
            self.left,
            self.right,
            self.local_value,
            self.global_left,
            self.global_right,
        ) == (
            other.left,
            other.right,
            other.local_value,
            other.global_left,
            other.global_right,
        )


@dataclass(frozen=True, slots=True)
class LGGRDichotomyReport(Generic[T, G, H]):
    """Dichotomy report: either (diagnostic, global) factors or an LGGR witness exists."""

    pair_factors_through_quotient: bool
    witness: LGGRWitness[T] | None
    quotient_classes: tuple[tuple[T, ...], ...]
    quotient_pair_map: tuple[tuple[int, tuple[G, H]], ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LGGRDichotomyReport):
            return False
        return (
            self.pair_factors_through_quotient,
            self.witness,
            self.quotient_classes,
            self.quotient_pair_map,
            self.authority_effect,
        ) == (
            other.pair_factors_through_quotient,
            other.witness,
            other.quotient_classes,
            other.quotient_pair_map,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class ObserverRefinementStepRecord:
    """Single step in a strictly refining finite observer chain."""

    step_index: int
    coarse_pairs: int
    fine_pairs: int
    reverse_factor_exists: bool
    forward_factor_blocked: bool
    split_witness: tuple[int, int]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ObserverRefinementStepRecord):
            return False
        return (
            self.step_index,
            self.coarse_pairs,
            self.fine_pairs,
            self.reverse_factor_exists,
            self.forward_factor_blocked,
            self.split_witness,
        ) == (
            other.step_index,
            other.coarse_pairs,
            other.fine_pairs,
            other.reverse_factor_exists,
            other.forward_factor_blocked,
            other.split_witness,
        )


@dataclass(frozen=True, slots=True)
class ScopeFence:
    """Explicit scope fence for finite observer-refinement results."""

    frozen_directed_colimit_claimed: bool = False
    topology_or_physics_claimed: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ScopeFence):
            return False
        return (
            self.frozen_directed_colimit_claimed,
            self.topology_or_physics_claimed,
            self.authority_effect,
        ) == (
            other.frozen_directed_colimit_claimed,
            other.topology_or_physics_claimed,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class ObserverRefinementBudgetReport:
    """Finite observer-refinement n^2 budget and Nat-prefix non-attainment report."""

    n_states: int
    steps: int
    max_budget: int
    related_pair_counts: tuple[int, ...]
    step_records: tuple[ObserverRefinementStepRecord, ...]
    reverse_factor_exists_all: bool
    forward_factor_blocked_all: bool
    budget_satisfied: bool
    ghost_unrealized_checked: bool
    prefix_checked_limit: int
    scope_fence: ScopeFence
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ObserverRefinementBudgetReport):
            return False
        return (
            self.n_states,
            self.steps,
            self.max_budget,
            self.related_pair_counts,
            self.step_records,
            self.reverse_factor_exists_all,
            self.forward_factor_blocked_all,
            self.budget_satisfied,
            self.ghost_unrealized_checked,
            self.prefix_checked_limit,
            self.scope_fence,
            self.authority_effect,
        ) == (
            other.n_states,
            other.steps,
            other.max_budget,
            other.related_pair_counts,
            other.step_records,
            other.reverse_factor_exists_all,
            other.forward_factor_blocked_all,
            other.budget_satisfied,
            other.ghost_unrealized_checked,
            other.prefix_checked_limit,
            other.scope_fence,
            other.authority_effect,
        )


def _coerce_int_seq(seq: Sequence[int], label: str) -> Result[list[int], DomainError]:
    out: list[int] = []
    for idx, val in enumerate(seq):
        res = _coerce_exact_int(val, label=f"{label}[{idx}]")
        if isinstance(res, Err):
            return res
        out.append(res.value)
    return Ok(out)


def _validate_reversible_pair(
    step: Sequence[int], step_inv: Sequence[int]
) -> Result[tuple[list[int], list[int]], DomainError]:
    n = len(step)
    if n < 1 or n > MAX_CARRIER_SIZE:
        return Err(
            DomainError(
                "INVALID_CARRIER_SIZE",
                f"Carrier size must be in 1..{MAX_CARRIER_SIZE}, got {n}",
            ),
            refusal=True,
        )
    if len(step_inv) != n:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"step_inv length {len(step_inv)} != step length {n}",
            ),
            refusal=True,
        )
    s_res = _coerce_int_seq(step, "step")
    if isinstance(s_res, Err):
        return s_res
    inv_res = _coerce_int_seq(step_inv, "step_inv")
    if isinstance(inv_res, Err):
        return inv_res
    s_list, inv_list = s_res.value, inv_res.value
    for x in range(n):
        sx, ix = s_list[x], inv_list[x]
        if sx < 0 or sx >= n or ix < 0 or ix >= n:
            return Err(
                DomainError("INDEX_OUT_OF_BOUNDS", f"Step maps outside 0..{n - 1} at {x}"),
                refusal=True,
            )
    for x in range(n):
        if inv_list[s_list[x]] != x or s_list[inv_list[x]] != x:
            return Err(
                DomainError(
                    "NON_REVERSIBLE_STEP",
                    f"step and step_inv are not two-sided inverses at state {x}",
                ),
                refusal=True,
            )
    return Ok((s_list, inv_list))


def _coerce_readback_map(
    readback: Mapping[int, int] | Sequence[int],
) -> Result[dict[int, int], DomainError]:
    out: dict[int, int] = {}
    if isinstance(readback, Mapping):
        for k, v in readback.items():
            k_res = _coerce_exact_int(k, label="readback key")
            if isinstance(k_res, Err):
                return k_res
            v_res = _coerce_exact_int(v, label="readback value")
            if isinstance(v_res, Err):
                return v_res
            out[k_res.value] = v_res.value
        return Ok(out)
    seq_res = _coerce_int_seq(readback, "readback")
    if isinstance(seq_res, Err):
        return seq_res
    for idx, val in enumerate(seq_res.value):
        out[idx] = val
    return Ok(out)


def _fibre_stats(values: Sequence[int]) -> tuple[tuple[tuple[int, int], ...], int, int]:
    counts = Counter(values)
    fibres = tuple(sorted(counts.items()))
    collisions = sum(c * (c - 1) // 2 for c in counts.values())
    max_mult = max(counts.values())
    return fibres, collisions, max_mult


def check_reversible_readback_invariance(
    step: Sequence[int],
    step_inv: Sequence[int],
    report: Sequence[int],
    readback: Mapping[int, int] | Sequence[int] | None = None,
) -> Result[ReversibleReadbackReport, DomainError]:
    """Verify DER-12800/12802 read-back existence and fibre-size invariance under a bijection."""
    pair_res = _validate_reversible_pair(step, step_inv)
    if isinstance(pair_res, Err):
        return pair_res
    s_list, inv_list = pair_res.value
    n = len(s_list)
    if len(report) != n:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"report length {len(report)} != carrier size {n}",
            ),
            refusal=True,
        )
    rep_res = _coerce_int_seq(report, "report")
    if isinstance(rep_res, Err):
        return rep_res
    rep = rep_res.value

    stepped_rep = [rep[s_list[x]] for x in range(n)]
    orig_fibres, coll_before, max_before = _fibre_stats(rep)
    step_fibres, coll_after, max_after = _fibre_stats(stepped_rep)

    report_has_rb = len(set(rep)) == n
    stepped_has_rb = len(set(stepped_rep)) == n

    supplied_valid: bool | None = None
    stepped_valid: bool | None = None
    if readback is not None:
        rb_res = _coerce_readback_map(readback)
        if isinstance(rb_res, Err):
            return rb_res
        rb_map = rb_res.value
        supplied_valid = all(rep[x] in rb_map and rb_map[rep[x]] == x for x in range(n))
        if supplied_valid:
            stepped_valid = all(
                stepped_rep[x] in rb_map and inv_list[rb_map[stepped_rep[x]]] == x
                for x in range(n)
            )
        else:
            stepped_valid = False

    return Ok(
        ReversibleReadbackReport(
            carrier_size=n,
            report_has_readback=report_has_rb,
            stepped_has_readback=stepped_has_rb,
            readback_after_step_iff=(report_has_rb == stepped_has_rb),
            supplied_readback_valid=supplied_valid,
            stepped_readback_valid=stepped_valid,
            original_fibre_sizes=orig_fibres,
            stepped_fibre_sizes=step_fibres,
            fibre_sizes_preserved=(orig_fibres == step_fibres),
            collision_pairs_before=coll_before,
            collision_pairs_after=coll_after,
            max_multiplicity_before=max_before,
            max_multiplicity_after=max_after,
        )
    )


def hadamard_integer_inverse_obstruction(
    matrix: Sequence[Sequence[int]] = ((1, 1), (1, -1)),
) -> Result[HadamardObstructionReport, DomainError]:
    """Check the DER-12800 2x2 integer-linear Hadamard inverse obstruction (needs 1/2 extension)."""
    if len(matrix) != 2 or len(matrix[0]) != 2 or len(matrix[1]) != 2:
        return Err(
            DomainError("SHAPE_MISMATCH", "Hadamard matrix check requires a 2x2 integer matrix"),
            refusal=True,
        )
    parsed: list[list[int]] = []
    for r in range(2):
        row_ints: list[int] = []
        for c in range(2):
            res = _coerce_exact_int(matrix[r][c], label=f"matrix[{r}][{c}]")
            if isinstance(res, Err):
                return res
            row_ints.append(res.value)
        parsed.append(row_ints)

    a, b = parsed[0]
    c, d = parsed[1]
    det = a * d - b * c
    sq = (
        (a * a + b * c, a * b + b * d),
        (c * a + d * c, c * b + d * d),
    )
    k_sq_2i = sq == ((2, 0), (0, 2))
    is_inj = det != 0
    has_int_inv = abs(det) == 1

    rat_inv: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]] | None = None
    witness: tuple[int, int] | None = None
    if det != 0:
        rat_inv = (
            (Fraction(d, det), Fraction(-b, det)),
            (Fraction(-c, det), Fraction(a, det)),
        )
        if not has_int_inv:
            if rat_inv[0][0].denominator != 1 or rat_inv[1][0].denominator != 1:
                witness = (1, 0)
            else:
                witness = (0, 1)

    return Ok(
        HadamardObstructionReport(
            matrix=((a, b), (c, d)),
            determinant=det,
            matrix_squared=sq,
            k_squared_is_twice_identity=k_sq_2i,
            is_injective=is_inj,
            has_integer_inverse=has_int_inv,
            requires_half_extension=(k_sq_2i and not has_int_inv),
            rational_inverse=rat_inv,
            no_integer_preimage_witness=witness,
        )
    )


def _validate_carrier_and_eval(
    elements: Sequence[T],
    zero_rel: Callable[[T, T], bool],
    diagnostic: Callable[[T], G],
    global_obs: Callable[[T], H],
) -> Result[tuple[list[list[bool]], list[G], list[H]], DomainError]:
    n = len(elements)
    if n == 0:
        return Err(DomainError("EMPTY_CARRIER", "Carrier elements must be non-empty"), refusal=True)
    if n > MAX_CARRIER_SIZE:
        return Err(
            DomainError(
                "CARRIER_TOO_LARGE",
                f"Carrier size {n} exceeds limit {MAX_CARRIER_SIZE}",
            ),
            refusal=True,
        )
    diag_vals: list[G] = []
    glob_vals: list[H] = []
    for idx, elem in enumerate(elements):
        chk_e = _check_no_float_value(elem, f"elements[{idx}]")
        if isinstance(chk_e, Err):
            return chk_e
        d_val = diagnostic(elem)
        chk_d = _check_no_float_value(d_val, f"diagnostic(elements[{idx}])")
        if isinstance(chk_d, Err):
            return chk_d
        g_val = global_obs(elem)
        chk_g = _check_no_float_value(g_val, f"global_obs(elements[{idx}])")
        if isinstance(chk_g, Err):
            return chk_g
        diag_vals.append(d_val)
        glob_vals.append(g_val)

    rel_res = _build_and_validate_equiv_matrix(elements, zero_rel, label="zero_rel")
    if isinstance(rel_res, Err):
        return rel_res
    return Ok((rel_res.value, diag_vals, glob_vals))


def _build_and_validate_equiv_matrix(
    elements: Sequence[T],
    rel: Callable[[T, T], bool],
    label: str,
) -> Result[list[list[bool]], DomainError]:
    n = len(elements)
    mat: list[list[bool]] = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            val = rel(elements[i], elements[j])
            if not isinstance(val, bool):
                return Err(
                    DomainError(
                        "INVALID_ZERO_RELATION",
                        f"{label} must return bool, got {type(val).__name__}",
                    ),
                    refusal=True,
                )
            mat[i][j] = val
    for i in range(n):
        if not mat[i][i]:
            return Err(
                DomainError("INVALID_ZERO_RELATION", f"{label} is not reflexive at index {i}"),
                refusal=True,
            )
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return Err(
                    DomainError(
                        "INVALID_ZERO_RELATION",
                        f"{label} is not symmetric at ({i}, {j})",
                    ),
                    refusal=True,
                )
    if not _is_transitive_matrix(mat):
        return Err(
            DomainError("INVALID_ZERO_RELATION", f"{label} is not transitive"),
            refusal=True,
        )
    return Ok(mat)


def _is_transitive_matrix(mat: Sequence[Sequence[bool]]) -> bool:
    n = len(mat)
    for i in range(n):
        for j in range(n):
            if not mat[i][j]:
                continue
            for k in range(n):
                if mat[j][k] and not mat[i][k]:
                    return False
    return True


def find_lggr_witness(
    elements: Sequence[T],
    zero_rel: Callable[[T, T], bool],
    diagnostic: Callable[[T], G],
    global_obs: Callable[[T], H],
) -> Result[LGGRWitness[T] | None, DomainError]:
    """Find an ExactLGGRWitness if diagnostic is congruent yet global_obs separates a pair."""
    prep = _validate_carrier_and_eval(elements, zero_rel, diagnostic, global_obs)
    if isinstance(prep, Err):
        return prep
    mat, diag_vals, glob_vals = prep.value
    n = len(elements)
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] and diag_vals[i] != diag_vals[j]:
                return Err(
                    DomainError(
                        "DIAGNOSTIC_NOT_CONGRUENT",
                        f"diagnostic is not invariant on zero-related pair ({i}, {j})",
                    ),
                    refusal=True,
                )
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] and glob_vals[i] != glob_vals[j]:
                return Ok(
                    LGGRWitness(
                        left=elements[i],
                        right=elements[j],
                        local_value=diag_vals[i],
                        global_left=glob_vals[i],
                        global_right=glob_vals[j],
                    )
                )
    return Ok(None)


def exact_pair_factor_or_lggr_witness(
    elements: Sequence[T],
    zero_rel: Callable[[T, T], bool],
    diagnostic: Callable[[T], G],
    global_obs: Callable[[T], H],
) -> Result[LGGRDichotomyReport[T, G, H], DomainError]:
    """Compute quotient factorization of (diagnostic, global_obs) or return an LGGR witness."""
    prep = _validate_carrier_and_eval(elements, zero_rel, diagnostic, global_obs)
    if isinstance(prep, Err):
        return prep
    mat, diag_vals, glob_vals = prep.value
    wit_res = find_lggr_witness(elements, zero_rel, diagnostic, global_obs)
    if isinstance(wit_res, Err):
        return wit_res
    witness = wit_res.value

    classes: list[tuple[T, ...]] = []
    class_reps: list[int] = []
    visited = [False] * len(elements)
    for i in range(len(elements)):
        if visited[i]:
            continue
        members: list[T] = []
        for j in range(i, len(elements)):
            if mat[i][j]:
                visited[j] = True
                members.append(elements[j])
        classes.append(tuple(members))
        class_reps.append(i)

    if witness is not None:
        return Ok(
            LGGRDichotomyReport(
                pair_factors_through_quotient=False,
                witness=witness,
                quotient_classes=tuple(classes),
                quotient_pair_map=(),
            )
        )

    pair_map = tuple(
        (cls_idx, (diag_vals[rep_idx], glob_vals[rep_idx]))
        for cls_idx, rep_idx in enumerate(class_reps)
    )
    return Ok(
        LGGRDichotomyReport(
            pair_factors_through_quotient=True,
            witness=None,
            quotient_classes=tuple(classes),
            quotient_pair_map=pair_map,
        )
    )


def _stage_to_equiv_matrix(
    n_states: int,
    stage: Sequence[int] | Callable[[int, int], bool],
    stage_idx: int,
) -> Result[list[list[bool]], DomainError]:
    if callable(stage):
        return _build_and_validate_equiv_matrix(
            list(range(n_states)), stage, label=f"stages[{stage_idx}]"
        )
    if len(stage) != n_states:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"stages[{stage_idx}] length {len(stage)} != n_states {n_states}",
            ),
            refusal=True,
        )
    codes_res = _coerce_int_seq(stage, f"stages[{stage_idx}]")
    if isinstance(codes_res, Err):
        return codes_res
    codes = codes_res.value
    return Ok([[codes[i] == codes[j] for j in range(n_states)] for i in range(n_states)])


def _class_ids(mat: Sequence[Sequence[bool]]) -> list[int]:
    n = len(mat)
    cid = [-1] * n
    next_id = 0
    for i in range(n):
        if cid[i] != -1:
            continue
        for j in range(i, n):
            if mat[i][j]:
                cid[j] = next_id
        next_id += 1
    return cid


def _find_split_witness(
    coarse: Sequence[Sequence[bool]], fine: Sequence[Sequence[bool]]
) -> tuple[int, int] | None:
    n = len(coarse)
    for x in range(n):
        for y in range(x + 1, n):
            if coarse[x][y] and not fine[x][y]:
                return (x, y)
    return None


def _check_reverse_and_strict(
    coarse: Sequence[Sequence[bool]],
    fine: Sequence[Sequence[bool]],
    step_idx: int,
) -> Result[tuple[bool, bool, tuple[int, int]], DomainError]:
    n = len(coarse)
    for x in range(n):
        for y in range(n):
            if fine[x][y] and not coarse[x][y]:
                return Err(
                    DomainError(
                        "NOT_A_REFINEMENT",
                        f"Stage {step_idx + 1} fails ZeroRefines stage {step_idx} at ({x}, {y})",
                    ),
                    refusal=True,
                )
    coarse_cid = _class_ids(coarse)
    fine_cid = _class_ids(fine)
    reverse_map: dict[int, int] = {}
    for x in range(n):
        f_id = fine_cid[x]
        c_id = coarse_cid[x]
        if f_id in reverse_map and reverse_map[f_id] != c_id:
            return Ok((False, False, (0, 0)))
        reverse_map[f_id] = c_id
    reverse_ok = all(reverse_map[fine_cid[x]] == coarse_cid[x] for x in range(n))

    split_witness = _find_split_witness(coarse, fine)
    if split_witness is None:
        return Err(
            DomainError(
                "NOT_STRICT_REFINEMENT",
                f"Stage {step_idx + 1} is not a strict refinement of stage {step_idx}",
            ),
            refusal=True,
        )
    forward_blocked = (
        coarse_cid[split_witness[0]] == coarse_cid[split_witness[1]]
        and fine_cid[split_witness[0]] != fine_cid[split_witness[1]]
    )
    return Ok((reverse_ok, forward_blocked, split_witness))


def _check_nat_prefix_non_attainment(prefix_limit: int) -> bool:
    def stage_code(k: int, x: int) -> int:
        return x if x < k else k

    for k in range(prefix_limit + 1):
        for x in range(prefix_limit + 3):
            if min(stage_code(k + 1, x), k) != stage_code(k, x):
                return False
        if stage_code(k, k) != stage_code(k, k + 1):
            return False
        if stage_code(k + 1, k) == stage_code(k + 1, k + 1):
            return False
        # Ghost thread value at (k + 1) is (k + 1), while stateThread(k)(k + 1) == k
        if stage_code(k + 1, k) == k + 1:
            return False
    return True


def check_observer_refinement_budget(
    n_states: int,
    stages: Sequence[Sequence[int] | Callable[[int, int], bool]],
    prefix_limit: int = 8,
) -> Result[ObserverRefinementBudgetReport, DomainError]:
    """Verify reverse quotient factoring, no-forward-factor, and n^2 refinement budget."""
    n_res = _coerce_exact_int(n_states, label="n_states")
    if isinstance(n_res, Err):
        return n_res
    n = n_res.value
    if n < 1 or n > MAX_OBSERVER_CHAIN_STATES:
        return Err(
            DomainError(
                "INVALID_CARRIER_SIZE",
                f"n_states must be in 1..{MAX_OBSERVER_CHAIN_STATES}, got {n}",
            ),
            refusal=True,
        )
    p_res = _coerce_exact_int(prefix_limit, label="prefix_limit")
    if isinstance(p_res, Err):
        return p_res
    p_lim = p_res.value
    if p_lim < 0:
        return Err(
            DomainError("INVALID_SCALAR", f"prefix_limit must be >= 0, got {p_lim}"),
            refusal=True,
        )
    if len(stages) < 1:
        return Err(
            DomainError("EMPTY_STAGE_CHAIN", "stages must contain at least one observer stage"),
            refusal=True,
        )

    matrices: list[list[list[bool]]] = []
    pair_counts: list[int] = []
    for idx, st in enumerate(stages):
        m_res = _stage_to_equiv_matrix(n, st, idx)
        if isinstance(m_res, Err):
            return m_res
        mat = m_res.value
        matrices.append(mat)
        pair_counts.append(sum(1 for row in mat for cell in row if cell))

    step_records: list[ObserverRefinementStepRecord] = []
    for j in range(len(matrices) - 1):
        chk_res = _check_reverse_and_strict(matrices[j], matrices[j + 1], j)
        if isinstance(chk_res, Err):
            return chk_res
        rev_ok, fwd_blocked, witness = chk_res.value
        step_records.append(
            ObserverRefinementStepRecord(
                step_index=j,
                coarse_pairs=pair_counts[j],
                fine_pairs=pair_counts[j + 1],
                reverse_factor_exists=rev_ok,
                forward_factor_blocked=fwd_blocked,
                split_witness=witness,
            )
        )

    steps = len(step_records)
    max_budget = n * n
    budget_ok = (steps + pair_counts[-1] <= max_budget) and (steps <= max_budget)
    return Ok(
        ObserverRefinementBudgetReport(
            n_states=n,
            steps=steps,
            max_budget=max_budget,
            related_pair_counts=tuple(pair_counts),
            step_records=tuple(step_records),
            reverse_factor_exists_all=all(r.reverse_factor_exists for r in step_records),
            forward_factor_blocked_all=all(r.forward_factor_blocked for r in step_records),
            budget_satisfied=budget_ok,
            ghost_unrealized_checked=_check_nat_prefix_non_attainment(p_lim),
            prefix_checked_limit=p_lim,
            scope_fence=ScopeFence(),
        )
    )


__all__ = [
    "HadamardObstructionReport",
    "LGGRDichotomyReport",
    "LGGRWitness",
    "MAX_CARRIER_SIZE",
    "MAX_OBSERVER_CHAIN_STATES",
    "ObserverRefinementBudgetReport",
    "ObserverRefinementStepRecord",
    "ReversibleReadbackReport",
    "ScopeFence",
    "check_observer_refinement_budget",
    "check_reversible_readback_invariance",
    "exact_pair_factor_or_lggr_witness",
    "find_lggr_witness",
    "hadamard_integer_inverse_obstruction",
]
