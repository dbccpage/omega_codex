"""Finite fiber descent for a supplied report on Bool × Bool.

The carrier, the report, the section, and the four transformations are
supplied data. Counts below are enumerations of that finite data, not a
general existence principle.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

State = tuple[bool, bool]
Mark = bool
Transform = Callable[[State], State]
ReportFn = Callable[[State], Mark]
SectionFn = Callable[[Mark], State]

CARRIER: tuple[State, ...] = tuple(product((False, True), repeat=2))
MARKS: tuple[Mark, ...] = (False, True)

# Rational population instance copied from the TFQM monograph witness.
# No quantum hypothesis is used: only these fractions and the two maps.
TFQM_PROVENANCE = (
    "atlas/papers/006_quantum_mechanics_and_gravity/"
    "010_theory_of_finite_quantum_mechanics/paper.md section 3.2; "
    "code/python/wdp_generator_crosswalk_control.py rotation_population_witness"
)
PSI_PLUS: tuple[Fraction, Fraction] = (Fraction(3, 5), Fraction(4, 5))
PSI_MINUS: tuple[Fraction, Fraction] = (Fraction(3, 5), -Fraction(4, 5))


def report(state: State) -> Mark:
    return state[0]


def section(mark: Mark) -> State:
    return (mark, False)


def exclusive_or(left: bool, right: bool) -> bool:
    return (left and not right) or (not left and right)


def obstruction_pairs(
    states: Sequence[State],
    present: ReportFn,
    need: Callable[[State], object],
) -> list[tuple[State, State]]:
    """Pairs with equal report and unequal demand."""
    return [
        (left, right)
        for left in states
        for right in states
        if present(left) == present(right) and need(left) != need(right)
    ]


def descends(states: Sequence[State], present: ReportFn, transform: Transform) -> bool:
    """Fiber law for `present ∘ transform`."""
    return not obstruction_pairs(states, present, lambda state: present(transform(state)))


def selected(present: ReportFn, transform: Transform, sect: SectionFn) -> Callable[[Mark], Mark]:
    def selected_at(mark: Mark) -> Mark:
        return present(transform(sect(mark)))

    return selected_at


def compose(outer: Transform, inner: Transform) -> Transform:
    def composed(state: State) -> State:
        return outer(inner(state))

    return composed


def hidden_toggle(state: State) -> State:
    left, right = state
    return (left, not right)


def hidden_leak(state: State) -> State:
    left, right = state
    return (exclusive_or(left, right), right)


def visible_toggle(state: State) -> State:
    left, right = state
    return (not left, right)


def quarter_turn(state: State) -> State:
    left, right = state
    return (right, not left)


NAMED_TRANSFORMS: dict[str, Transform] = {
    "hidden_toggle": hidden_toggle,
    "hidden_leak": hidden_leak,
    "visible_toggle": visible_toggle,
    "quarter_turn": quarter_turn,
}


def truth_table(transform: Transform) -> tuple[tuple[State, State], ...]:
    return tuple((state, transform(state)) for state in CARRIER)


def retract(state: State) -> State:
    return section(report(state))


def escape_marks(transform: Transform, sect: SectionFn = section) -> tuple[Mark, ...]:
    """Marks whose selected point leaves the section image."""
    found: list[Mark] = []
    for mark in MARKS:
        image = transform(sect(mark))
        if image != sect(report(image)):
            found.append(mark)
    return tuple(found)


@dataclass(frozen=True)
class PredicateProfile:
    """Six readings. Escape and literal invariance are complementary here.

    Observational zero is not that complementarity: the report of a section
    residual vanishes for every transformation, whether or not the points agree.
    """

    escapes: bool
    descent_failure: bool
    projected_motion: bool
    composition_defect: bool
    literal_invariance: bool
    observational_zero: bool
    escape_at: tuple[Mark, ...]


def predicate_profile(
    transform: Transform,
    sect: SectionFn = section,
) -> PredicateProfile:
    escapes_at = escape_marks(transform, sect)
    literal = not escapes_at
    demand_agrees = descends(CARRIER, report, transform)
    chosen = selected(report, transform, sect)
    projected = any(chosen(mark) != mark for mark in MARKS)
    square = compose(transform, transform)
    chosen_square = selected(report, square, sect)
    composition_defect = any(chosen_square(mark) != chosen(chosen(mark)) for mark in MARKS)
    observational_zero = True
    for mark in MARKS:
        image = transform(sect(mark))
        folded = sect(report(image))
        if report(image) != report(folded):
            observational_zero = False
    return PredicateProfile(
        escapes=bool(escapes_at),
        descent_failure=not demand_agrees,
        projected_motion=projected,
        composition_defect=composition_defect,
        literal_invariance=literal,
        observational_zero=observational_zero,
        escape_at=escapes_at,
    )


def sections() -> tuple[SectionFn, ...]:
    """The four sections of `report`: the hidden bit is an arbitrary Bool map."""

    def constant(bit: bool) -> SectionFn:
        def sect(mark: Mark) -> State:
            return (mark, bit)

        return sect

    def copy_mark(mark: Mark) -> State:
        return (mark, mark)

    def flip_mark(mark: Mark) -> State:
        return (mark, not mark)

    return (constant(False), constant(True), copy_mark, flip_mark)


def _index(state: State) -> int:
    return CARRIER.index(state)


def boolean_tables() -> tuple[tuple[Mark, Mark], ...]:
    """All four maps Bool → Bool, stored as `(image of false, image of true)`."""
    return tuple(product(MARKS, repeat=2))


def descended_boolean_tables(images: tuple[State, ...]) -> tuple[tuple[Mark, Mark], ...]:
    """Boolean maps `f` with `f(report(x)) = report(T(x))` for every carrier point."""
    found: list[tuple[Mark, Mark]] = []
    for table in boolean_tables():
        agrees = True
        for state, image in zip(CARRIER, images, strict=True):
            mark_index = 0 if report(state) is False else 1
            if table[mark_index] is not report(image):
                agrees = False
                break
        if agrees:
            found.append(table)
    return tuple(found)


def _selected_bits(
    images: tuple[State, ...],
    sect_states: tuple[State, State],
) -> tuple[Mark, Mark]:
    return (
        report(images[_index(sect_states[0])]),
        report(images[_index(sect_states[1])]),
    )


def _compose_images(
    outer: tuple[State, ...],
    inner: tuple[State, ...],
) -> tuple[State, ...]:
    return tuple(outer[_index(inner[_index(state)])] for state in CARRIER)


@dataclass(frozen=True)
class Exhaustion:
    map_count: int
    section_count: int
    descent_count: int
    law_matches_existence: bool
    sections_agree_when_descent_holds: bool
    composition_iff_fiber_law: bool
    observational_zero_always: bool


def exhaust_transformations() -> Exhaustion:
    """Enumerate all 256 self-maps and all 4 sections of the report.

    Fiber law matches existence of a descended Boolean map. When the law
    holds, every section selects that same map. Selected composition agrees
    for every inner map if and only if the outer map obeys the fiber law.
    The report residual of every section escape is zero.
    """
    sects = sections()
    sect_states = tuple((sect(False), sect(True)) for sect in sects)
    maps = tuple(product(CARRIER, repeat=len(CARRIER)))
    descent_count = 0
    law_matches = True
    sections_agree = True
    composition_iff = True
    observational_zero = True
    standard_states = sect_states[0]
    for images in maps:
        law = descends(CARRIER, report, lambda state, images=images: images[_index(state)])
        descended = descended_boolean_tables(images)
        if law != bool(descended):
            law_matches = False
        if law:
            descent_count += 1
            if len(descended) != 1:
                sections_agree = False
            chosen = tuple(_selected_bits(images, states) for states in sect_states)
            if any(bits != chosen[0] for bits in chosen):
                sections_agree = False
        for states in sect_states:
            for mark_state in states:
                image = images[_index(mark_state)]
                if report(image) != report(section(report(image))):
                    observational_zero = False
    for outer in maps:
        outer_law = descends(
            CARRIER, report, lambda state, outer=outer: outer[_index(state)]
        )
        agrees_for_every_inner = True
        outer_selected = _selected_bits(outer, standard_states)
        for inner in maps:
            inner_selected = _selected_bits(inner, standard_states)
            sequential_bits = (
                outer_selected[int(inner_selected[0])],
                outer_selected[int(inner_selected[1])],
            )
            composite_selected = _selected_bits(_compose_images(outer, inner), standard_states)
            if sequential_bits != composite_selected:
                agrees_for_every_inner = False
                break
        if outer_law != agrees_for_every_inner:
            composition_iff = False
            break
    return Exhaustion(
        map_count=len(maps),
        section_count=len(sects),
        descent_count=descent_count,
        law_matches_existence=law_matches,
        sections_agree_when_descent_holds=sections_agree,
        composition_iff_fiber_law=composition_iff,
        observational_zero_always=observational_zero,
    )


@dataclass(frozen=True)
class UniquenessCase:
    name: str
    source_size: int
    mark_count: int
    descended_maps: int
    surjective: bool
    unique: bool
    subsingleton_marks: bool


def _count_descended(
    source: tuple[object, ...],
    marks: tuple[object, ...],
    present: Callable[[object], object],
    transform: Callable[[object], object],
) -> tuple[int, bool]:
    tables = tuple(product(marks, repeat=len(marks)))
    position = {mark: index for index, mark in enumerate(marks)}
    descended = 0
    for table in tables:
        agrees = True
        for state in source:
            reported = present(state)
            if table[position[reported]] != present(transform(state)):
                agrees = False
                break
        if agrees:
            descended += 1
    surjective = True
    for mark in marks:
        hit = False
        for state in source:
            if present(state) == mark:
                hit = True
                break
        if not hit:
            surjective = False
            break
    return descended, surjective


def uniqueness_controls() -> tuple[UniquenessCase, ...]:
    """Empty-source and non-surjective boundaries for total-map uniqueness.

    A unique total self-map of a singleton codomain does not make the empty
    report surjective. Two marks with an empty source, and a singleton source
    whose report misses a mark, each have more than one descended total map.
    """
    one_mark = (0,)
    two_marks = (False, True)
    empty: tuple[object, ...] = ()
    empty_one_count, empty_one_surj = _count_descended(
        empty, one_mark, lambda _state: 0, lambda state: state
    )
    empty_two_count, empty_two_surj = _count_descended(
        empty, two_marks, lambda _state: False, lambda state: state
    )
    missed_count, missed_surj = _count_descended(
        (0,), two_marks, lambda _state: True, lambda state: state
    )
    onto_count, onto_surj = _count_descended(
        two_marks, two_marks, lambda state: state, lambda state: not state
    )
    return (
        UniquenessCase(
            "empty_source_singleton_mark",
            0,
            1,
            empty_one_count,
            empty_one_surj,
            empty_one_count == 1,
            True,
        ),
        UniquenessCase(
            "empty_source_two_marks",
            0,
            2,
            empty_two_count,
            empty_two_surj,
            empty_two_count == 1,
            False,
        ),
        UniquenessCase(
            "unrealized_bool_mark",
            1,
            2,
            missed_count,
            missed_surj,
            missed_count == 1,
            False,
        ),
        UniquenessCase(
            "surjective_negation",
            2,
            2,
            onto_count,
            onto_surj,
            onto_count == 1,
            False,
        ),
    )


def population(vector: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (vector[0] * vector[0], vector[1] * vector[1])


def rotate(vector: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    left, right = vector
    return (
        Fraction(3, 5) * left - Fraction(4, 5) * right,
        Fraction(4, 5) * left + Fraction(3, 5) * right,
    )


@dataclass(frozen=True)
class PopulationDescent:
    """Exact rational descent failure. Provenance is `TFQM_PROVENANCE`."""

    shared_population: tuple[Fraction, Fraction]
    rotated_plus: tuple[Fraction, Fraction]
    rotated_minus: tuple[Fraction, Fraction]
    population_plus: tuple[Fraction, Fraction]
    population_minus: tuple[Fraction, Fraction]
    same_report: bool
    split_demand: bool


def population_descent() -> PopulationDescent:
    shared = population(PSI_PLUS)
    rotated_plus = rotate(PSI_PLUS)
    rotated_minus = rotate(PSI_MINUS)
    pop_plus = population(rotated_plus)
    pop_minus = population(rotated_minus)
    return PopulationDescent(
        shared_population=shared,
        rotated_plus=rotated_plus,
        rotated_minus=rotated_minus,
        population_plus=pop_plus,
        population_minus=pop_minus,
        same_report=shared == population(PSI_MINUS),
        split_demand=pop_plus != pop_minus,
    )
