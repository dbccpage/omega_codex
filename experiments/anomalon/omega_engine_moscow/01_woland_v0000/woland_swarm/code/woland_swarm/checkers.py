"""Exact rational checkers for declared finite carriers.

Terms: holds_on the matrices, coboundaries, and bit sections passed in.
supplies_terms: rank comparison, consecutive coboundary composition, the
three-bit join, and QR06 through QR10 finite diagnostics.
Receipt: authority_effect and authorized_by stay None.

Canonical grades are int or fractions.Fraction. Float values are refused.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

AUTHORITY_EFFECT = None
authorized_by = None

Matrix = tuple[tuple[Fraction, ...], ...]
Vector = tuple[Fraction, ...]


def _reject_float(value: object, label: str) -> None:
    if isinstance(value, float):
        raise TypeError(f"{label} refuses float")


def _exact(value: object, label: str) -> Fraction:
    _reject_float(value, label)
    if type(value) is bool:
        raise TypeError(f"{label} refuses bool")
    if type(value) is int:
        return Fraction(value)
    if type(value) is Fraction:
        return value
    raise TypeError(f"{label} must be int or Fraction, got {type(value).__name__}")


def _assert_exact_tree(value: object, label: str) -> None:
    if value is None or type(value) in (bool, int, str, Fraction):
        return
    if type(value) is tuple:
        for item in value:
            _assert_exact_tree(item, label)
        return
    raise TypeError(f"{label} carries {type(value).__name__}")


@dataclass(frozen=True, slots=True)
class Receipt:
    """Checked result. authority_effect and authorized_by stay None."""

    code: str
    accepted: bool
    holds_on: str
    supplies_terms: tuple[str, ...]
    payload: tuple[object, ...] = ()
    authority_effect: None = None
    authorized_by: None = None

    def __post_init__(self) -> None:
        if self.authority_effect is not None or self.authorized_by is not None:
            raise ValueError("authority effect and authorized_by stay None")
        if type(self.accepted) is not bool:
            raise TypeError("accepted must be bool")
        if type(self.code) is not str or not self.code:
            raise ValueError("code must be a non-empty str")
        if type(self.holds_on) is not str or not self.holds_on:
            raise ValueError("holds_on must be a non-empty str")
        if type(self.supplies_terms) is not tuple or not all(
            type(item) is str and item for item in self.supplies_terms
        ):
            raise TypeError("supplies_terms must be a tuple of non-empty str")
        _assert_exact_tree(self.payload, self.code)


def _as_matrix(rows: Sequence[Sequence[object]], label: str) -> Matrix:
    if not rows:
        raise ValueError(f"EMPTY_MATRIX: {label}")
    width: int | None = None
    built: list[tuple[Fraction, ...]] = []
    for row in rows:
        if not row:
            raise ValueError(f"EMPTY_ROW: {label}")
        exact_row = tuple(_exact(entry, label) for entry in row)
        if width is None:
            width = len(exact_row)
        elif len(exact_row) != width:
            raise ValueError(f"RAGGED_MATRIX: {label}")
        built.append(exact_row)
    return tuple(built)


def _row_reduce(matrix: Matrix) -> tuple[list[list[Fraction]], list[int]]:
    row_count = len(matrix)
    col_count = len(matrix[0])
    reduced = [list(row) for row in matrix]
    pivots: list[int] = []
    pivot_row = 0
    for col in range(col_count):
        if pivot_row >= row_count:
            break
        source = None
        for candidate in range(pivot_row, row_count):
            if reduced[candidate][col] != 0:
                source = candidate
                break
        if source is None:
            continue
        if source != pivot_row:
            reduced[pivot_row], reduced[source] = reduced[source], reduced[pivot_row]
        scale = reduced[pivot_row][col]
        reduced[pivot_row] = [entry / scale for entry in reduced[pivot_row]]
        for other in range(row_count):
            if other == pivot_row or reduced[other][col] == 0:
                continue
            factor = reduced[other][col]
            reduced[other] = [
                reduced[other][index] - factor * reduced[pivot_row][index]
                for index in range(col_count)
            ]
        pivots.append(col)
        pivot_row += 1
    return reduced, pivots


def matrix_rank(rows: Sequence[Sequence[object]]) -> int:
    """Exact rank over Fraction. The grade is an int."""
    matrix = _as_matrix(rows, "matrix")
    _reduced, pivots = _row_reduce(matrix)
    return len(pivots)


def _matmul(left: Matrix, right: Matrix) -> Matrix:
    if len(left[0]) != len(right):
        raise ValueError("SHAPE_MISMATCH")
    shared = len(right)
    out_cols = len(right[0])
    product: list[tuple[Fraction, ...]] = []
    for row in left:
        built: list[Fraction] = []
        for col in range(out_cols):
            total = Fraction(0)
            for index in range(shared):
                total += row[index] * right[index][col]
            built.append(total)
        product.append(tuple(built))
    return tuple(product)


def _apply(matrix: Matrix, vector: Sequence[Fraction]) -> Vector:
    if len(matrix[0]) != len(vector):
        raise ValueError("SHAPE_MISMATCH")
    return tuple(
        sum((row[index] * vector[index] for index in range(len(vector))), Fraction(0))
        for row in matrix
    )


def _nullspace(matrix: Matrix) -> tuple[Vector, ...]:
    reduced, pivots = _row_reduce(matrix)
    col_count = len(matrix[0])
    pivot_set = set(pivots)
    basis: list[Vector] = []
    for free_col in range(col_count):
        if free_col in pivot_set:
            continue
        vector = [Fraction(0) for _ in range(col_count)]
        vector[free_col] = Fraction(1)
        for row_index, pivot_col in enumerate(pivots):
            vector[pivot_col] = -reduced[row_index][free_col]
        basis.append(tuple(vector))
    return tuple(basis)


def _nonzero(vector: Sequence[Fraction]) -> bool:
    return any(entry != 0 for entry in vector)


def rank_qd_equals_rank_d(
    operator_d: Sequence[Sequence[object]],
    operator_q: Sequence[Sequence[object]],
) -> Receipt:
    """Compare rank(QD) with rank(D) on the declared rational matrices.

    When the ranks differ, payload carries a nonzero defect Dx with QDx = 0
    when one is found in the nullspace of QD.
    """
    matrix_d = _as_matrix(operator_d, "D")
    matrix_q = _as_matrix(operator_q, "Q")
    if len(matrix_q[0]) != len(matrix_d):
        raise ValueError("SHAPE_MISMATCH: Q columns must equal D rows")
    product = _matmul(matrix_q, matrix_d)
    rank_d = len(_row_reduce(matrix_d)[1])
    rank_qd = len(_row_reduce(product)[1])
    equal = rank_qd == rank_d
    defect: Vector | None = None
    if not equal:
        for kernel_vector in _nullspace(product):
            image = _apply(matrix_d, kernel_vector)
            if _nonzero(image) and not _nonzero(_apply(matrix_q, image)):
                defect = image
                break
    payload: tuple[object, ...] = (
        ("rank_d", rank_d),
        ("rank_qd", rank_qd),
        ("equal", equal),
    )
    if defect is not None:
        payload = payload + (("defect", defect),)
    return Receipt(
        code="RANK_QD_EQUALS_RANK_D" if equal else "RANK_QD_DIFFERS",
        accepted=equal,
        holds_on="declared finite rational matrices D and Q",
        supplies_terms=("rank(QD)=rank(D)", "Fraction row reduction"),
        payload=payload,
    )


def visibility_match_example() -> Receipt:
    """Q keeps the image of D, so the two ranks agree."""
    operator_d = ((1, 0), (0, 0))
    operator_q = ((1, 0), (0, 1))
    return rank_qd_equals_rank_d(operator_d, operator_q)


def visibility_gap_example() -> Receipt:
    """Q kills the nonzero image of D. rank(QD) is below rank(D)."""
    operator_d = ((1,), (0,))
    operator_q = ((0, 1),)
    return rank_qd_equals_rank_d(operator_d, operator_q)


def consecutive_coboundary_is_zero(
    coboundary_k: Sequence[Sequence[object]],
    coboundary_next: Sequence[Sequence[object]],
) -> Receipt:
    """Report whether coboundary_next composed after coboundary_k is the zero matrix."""
    current = _as_matrix(coboundary_k, "d_k")
    nxt = _as_matrix(coboundary_next, "d_next")
    if len(nxt[0]) != len(current):
        raise ValueError("SHAPE_MISMATCH: d_next columns must equal d_k rows")
    product = _matmul(nxt, current)
    is_zero = all(entry == 0 for row in product for entry in row)
    return Receipt(
        code="COBOUNDARY_COMPOSITION_ZERO" if is_zero else "COBOUNDARY_COMPOSITION_NONZERO",
        accepted=is_zero,
        holds_on="declared consecutive coboundary matrices",
        supplies_terms=("d_next composed with d_k is the zero matrix",),
        payload=(("zero", is_zero), ("product", product)),
    )


def triangle_coboundary_pair() -> tuple[Matrix, Matrix]:
    """Oriented triangle: d1 after d0 is the zero row."""
    coboundary_0: Matrix = (
        (Fraction(-1), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(-1)),
    )
    coboundary_1: Matrix = ((Fraction(1), Fraction(1), Fraction(1)),)
    return coboundary_0, coboundary_1


def triangle_coboundary_receipt() -> Receipt:
    coboundary_0, coboundary_1 = triangle_coboundary_pair()
    return consecutive_coboundary_is_zero(coboundary_0, coboundary_1)


def _pairs(sections: Sequence[tuple[int, int]], label: str) -> frozenset[tuple[int, int]]:
    built: set[tuple[int, int]] = set()
    for pair in sections:
        if type(pair) is not tuple or len(pair) != 2:
            raise TypeError(f"{label} sections must be pairs")
        left, right = pair
        if type(left) is not int or type(right) is not int or left not in (0, 1) or right not in (0, 1):
            raise ValueError(f"{label} bits must be int 0 or 1")
        built.add((left, right))
    return frozenset(built)


def _overlap_covers(sections: frozenset[tuple[int, int]]) -> bool:
    if not sections:
        return False
    left_bits = {pair[0] for pair in sections}
    right_bits = {pair[1] for pair in sections}
    return left_bits == {0, 1} and right_bits == {0, 1}


def global_assignments(
    ab: Sequence[tuple[int, int]],
    bc: Sequence[tuple[int, int]],
    ac: Sequence[tuple[int, int]],
) -> tuple[tuple[int, int, int], ...]:
    """Enumerate all eight bit triples and keep those inside every pairwise section."""
    ab_set = _pairs(ab, "AB")
    bc_set = _pairs(bc, "BC")
    ac_set = _pairs(ac, "AC")
    found: list[tuple[int, int, int]] = []
    for first in (0, 1):
        for second in (0, 1):
            for third in (0, 1):
                if (first, second) in ab_set and (second, third) in bc_set and (first, third) in ac_set:
                    found.append((first, second, third))
    return tuple(found)


def three_bit_join(
    ab: Sequence[tuple[int, int]],
    bc: Sequence[tuple[int, int]],
    ac: Sequence[tuple[int, int]],
) -> Receipt:
    """Join of three binary sections. An empty global set is the obstruction."""
    sections = global_assignments(ab, bc, ac)
    ab_set = _pairs(ab, "AB")
    bc_set = _pairs(bc, "BC")
    ac_set = _pairs(ac, "AC")
    covered = _overlap_covers(ab_set) and _overlap_covers(bc_set) and _overlap_covers(ac_set)
    empty = len(sections) == 0
    return Receipt(
        code="THREE_BIT_JOIN_OBSTRUCTION" if empty else "THREE_BIT_JOIN_NONEMPTY",
        accepted=True,
        holds_on="three binary pairwise sections on bits 0 and 1",
        supplies_terms=("global join of AB, BC, and AC", "eight-triple enumeration"),
        payload=(
            ("globals", sections),
            ("global_count", len(sections)),
            ("enumerated", 8),
            ("join_empty", empty),
            ("overlap_covered", covered),
        ),
    )


def three_bit_obstruction() -> Receipt:
    """AB = BC = {00, 11} and AC = {01, 10}. The global join is empty."""
    ab = ((0, 0), (1, 1))
    bc = ((0, 0), (1, 1))
    ac = ((0, 1), (1, 0))
    receipt = three_bit_join(ab, bc, ac)
    matched = receipt.payload[0][1] == () and receipt.payload[4][1] is True
    return Receipt(
        code="THREE_BIT_JOIN_OBSTRUCTION",
        accepted=matched,
        holds_on="SW-04 obstruction sections AB=BC={00,11}, AC={01,10}",
        supplies_terms=("empty global join", "overlap still covers both bits"),
        payload=receipt.payload,
    )


def three_bit_positive_control() -> Receipt:
    """Same AB and BC, with AC = {00, 11}. Globals are exactly 000 and 111."""
    ab = ((0, 0), (1, 1))
    bc = ((0, 0), (1, 1))
    ac = ((0, 0), (1, 1))
    receipt = three_bit_join(ab, bc, ac)
    matched = receipt.payload[0][1] == ((0, 0, 0), (1, 1, 1)) and receipt.payload[4][1] is True
    return Receipt(
        code="THREE_BIT_JOIN_POSITIVE",
        accepted=matched,
        holds_on="SW-04 positive control AC={00,11}",
        supplies_terms=("globals are 000 and 111",),
        payload=receipt.payload,
    )


def _zeros(size: int) -> Matrix:
    return tuple(tuple(Fraction(0) for _ in range(size)) for _ in range(size))


def _edge_swap(size: int, left: int, right: int) -> Matrix:
    if type(size) is not int or type(left) is not int or type(right) is not int:
        raise TypeError("edge swap indices must be int")
    if not (0 <= left < size and 0 <= right < size) or left == right:
        raise ValueError("edge swap requires two distinct basis indices inside [0, size)")
    rows = [list(row) for row in _zeros(size)]
    rows[left][right] = Fraction(1)
    rows[right][left] = Fraction(1)
    return tuple(tuple(row) for row in rows)


def _transpose(matrix: Matrix) -> Matrix:
    return tuple(tuple(matrix[row][col] for row in range(len(matrix))) for col in range(len(matrix[0])))


def _rule_laplacian(rule: Matrix) -> Matrix:
    square = _matmul(rule, rule)
    return tuple(
        tuple(square[row][col] - rule[row][col] for col in range(len(rule)))
        for row in range(len(rule))
    )


def _smul(scalar: Fraction, matrix: Matrix) -> Matrix:
    return tuple(tuple(scalar * entry for entry in row) for row in matrix)


def _tripotent_identity(rule: Matrix) -> bool:
    square = _matmul(rule, rule)
    cube = _matmul(square, rule)
    if cube != rule:
        return False
    laplacian = _rule_laplacian(rule)
    return _matmul(laplacian, laplacian) == _smul(Fraction(2), laplacian)


def qr06_tripotent_laplacian() -> Receipt:
    """Finite edge swap: r^3 = r and (r^2 - r)^2 = 2(r^2 - r). A scaled copy does not."""
    rule = _edge_swap(4, 0, 1)
    holds = _tripotent_identity(rule)
    symmetric = rule == _transpose(rule)
    scaled = _smul(Fraction(2), rule)
    scaled_holds = _tripotent_identity(scaled)
    accepted = holds is True and symmetric is True and scaled_holds is False
    return Receipt(
        code="QR06",
        accepted=accepted,
        holds_on="4-dimensional edge swap of basis 0 and 1",
        supplies_terms=("r^3 = r", "(r^2 - r)^2 = 2(r^2 - r)", "authority_effect None"),
        payload=(
            ("identity_holds", holds),
            ("symmetric", symmetric),
            ("scaled_identity_holds", scaled_holds),
        ),
    )


def qr07_edge_swap_images() -> Receipt:
    """Images of the four checked directions of one edge Laplacian."""
    laplacian = _rule_laplacian(_edge_swap(4, 0, 1))
    plus = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))
    minus = (Fraction(1), Fraction(-1), Fraction(0), Fraction(0))
    rest_one = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
    rest_two = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    images = (
        _apply(laplacian, plus),
        _apply(laplacian, minus),
        _apply(laplacian, rest_one),
        _apply(laplacian, rest_two),
    )
    expected = (
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(2), Fraction(-2), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    )
    return Receipt(
        code="QR07",
        accepted=images == expected,
        holds_on="edge Laplacian on the first two basis vectors in dimension 4",
        supplies_terms=("four rational images", "authority_effect None"),
        payload=(("images", images),),
    )


def _path_laplacian() -> Matrix:
    first = _rule_laplacian(_edge_swap(3, 0, 1))
    second = _rule_laplacian(_edge_swap(3, 1, 2))
    return tuple(
        tuple(first[row][col] + second[row][col] for col in range(3))
        for row in range(3)
    )


def _dot(left: Sequence[Fraction], right: Sequence[Fraction]) -> Fraction:
    return sum((left[index] * right[index] for index in range(len(left))), Fraction(0))


def qr08_path_zero_mode() -> Receipt:
    """On the path of three vertices the constant vector is a zero mode."""
    laplacian = _path_laplacian()
    constant = (Fraction(1), Fraction(1), Fraction(1))
    spike = (Fraction(1), Fraction(0), Fraction(0))
    constant_image = _apply(laplacian, constant)
    spike_image = _apply(laplacian, spike)
    energy = _dot(spike, spike_image)
    zero = constant_image == (Fraction(0), Fraction(0), Fraction(0))
    return Receipt(
        code="QR08",
        accepted=zero is True and energy > 0,
        holds_on="path 0-1-2 combinatorial Laplacian",
        supplies_terms=("constant vector maps to zero", "spike energy is a positive Fraction"),
        payload=(("constant_image", constant_image), ("spike_energy", energy)),
    )


def _squared_uniform_overlap(left: set[int], right: set[int]) -> Fraction:
    if not left or not right:
        raise ValueError("a uniform orbit state needs a nonempty class")
    if any(type(item) is not int for item in left) or any(type(item) is not int for item in right):
        raise TypeError("class members must be int")
    shared = len(left & right)
    return Fraction(shared * shared, len(left) * len(right))


def qr09_partition_overlap() -> Receipt:
    """Classes of one partition overlap by 1 or by 0 in this finite check."""
    same = _squared_uniform_overlap({0, 1}, {0, 1})
    disjoint = _squared_uniform_overlap({0, 1}, {2})
    return Receipt(
        code="QR09",
        accepted=same == Fraction(1) and disjoint == Fraction(0),
        holds_on="two classes inside one three-element partition",
        supplies_terms=("squared uniform overlap is 1 or 0", "authority_effect None"),
        payload=(("same", same), ("disjoint", disjoint)),
    )


def _class_size_from_flat_state(dimension: int, members: set[int]) -> Fraction:
    if type(dimension) is not int or dimension <= 0 or not members:
        raise ValueError("class must sit inside the positive dimension")
    if any(type(item) is not int or item < 0 or item >= dimension for item in members):
        raise ValueError("class must sit inside the positive dimension")
    inner = sum(1 for index in range(dimension) if index in members)
    return Fraction(dimension * inner * inner, dimension * inner)


def qr10_flat_class_size() -> Receipt:
    """Flat-state count on a 3-element set with a 2-element class."""
    size = _class_size_from_flat_state(3, {0, 1})
    return Receipt(
        code="QR10",
        accepted=size == Fraction(2),
        holds_on="dimension 3 and class {0, 1}",
        supplies_terms=("N times squared flat overlap recovers the class size", "authority_effect None"),
        payload=(("class_size", size),),
    )


def run_qr06_through_qr10() -> tuple[Receipt, ...]:
    """Each diagnostic carries authority_effect None and no float payload."""
    results = (
        qr06_tripotent_laplacian(),
        qr07_edge_swap_images(),
        qr08_path_zero_mode(),
        qr09_partition_overlap(),
        qr10_flat_class_size(),
    )
    expected_codes = ("QR06", "QR07", "QR08", "QR09", "QR10")
    for receipt, code in zip(results, expected_codes, strict=True):
        if receipt.code != code or receipt.authority_effect is not None or receipt.authorized_by is not None:
            raise RuntimeError("QR_AUTHORITY_EFFECT")
        _assert_exact_tree(receipt.payload, code)
    return results


def run_declared_controls() -> tuple[Receipt, ...]:
    """Run the finite controls owned by this module. Mismatch raises."""
    match = visibility_match_example()
    gap = visibility_gap_example()
    coboundary = triangle_coboundary_receipt()
    broken = consecutive_coboundary_is_zero(
        triangle_coboundary_pair()[0],
        ((1, 0, 0),),
    )
    obstruction = three_bit_obstruction()
    positive = three_bit_positive_control()
    diagnostics = run_qr06_through_qr10()
    checks = (
        match.accepted is True and match.payload[0] == ("rank_d", 1) and match.payload[1] == ("rank_qd", 1),
        gap.accepted is False and gap.code == "RANK_QD_DIFFERS" and gap.payload[3][0] == "defect",
        coboundary.accepted is True and coboundary.code == "COBOUNDARY_COMPOSITION_ZERO",
        broken.accepted is False and broken.code == "COBOUNDARY_COMPOSITION_NONZERO",
        obstruction.accepted is True and obstruction.payload[1] == ("global_count", 0),
        positive.accepted is True and positive.payload[0][1] == ((0, 0, 0), (1, 1, 1)),
        all(item.accepted is True and item.authority_effect is None for item in diagnostics),
    )
    if not all(checks):
        raise RuntimeError("CHECKER_CONTROL_MISMATCH")
    return (match, gap, coboundary, broken, obstruction, positive, *diagnostics)


__all__ = [
    "AUTHORITY_EFFECT",
    "Receipt",
    "authorized_by",
    "consecutive_coboundary_is_zero",
    "global_assignments",
    "matrix_rank",
    "qr06_tripotent_laplacian",
    "qr07_edge_swap_images",
    "qr08_path_zero_mode",
    "qr09_partition_overlap",
    "qr10_flat_class_size",
    "rank_qd_equals_rank_d",
    "run_declared_controls",
    "run_qr06_through_qr10",
    "three_bit_join",
    "three_bit_obstruction",
    "three_bit_positive_control",
    "triangle_coboundary_receipt",
    "visibility_gap_example",
    "visibility_match_example",
]
