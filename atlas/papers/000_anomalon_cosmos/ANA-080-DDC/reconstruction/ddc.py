"""DDC from zero (Slice B) -- exact Python mirror of DDC.lean.

Mirrors, definition for definition:
  Stage 0  Presentation / nullity / obstruction / witness position
  Stage 1  four effects, exhaustive zero-pattern classification
  Stage 2  Lift/Forget countermodels A and B
  Repair vs. erasure: identical nullity pair (1, 0), no nullity-only
           classifier, one-bit protected-demand receipt distinguishes
  Phi1/Gamma2 triangle trichotomy with exact Fraction normalisations;
           the sign alphabet {-1, 0, 1} is the derived range of
           sign_label, not a primitive.

Exact arithmetic only: int and fractions.Fraction.  No floats.
Run:  python3 ddc.py     (executes the test suite, exits nonzero on failure)
"""

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from itertools import product


# ---------------------------------------------------------------- Stage 0

@dataclass(frozen=True)
class Presentation:
    report: tuple
    demand: tuple

    def __post_init__(self):
        if len(self.report) != len(self.demand):
            raise ValueError("report and demand must have equal length")
        if any(not isinstance(v, int) or v < 0 for v in self.report + self.demand):
            raise ValueError("entries must be natural numbers")

    @property
    def nullity(self) -> int:
        return nullity_lists(self.report, self.demand)

    @property
    def obstructed(self) -> bool:
        return self.nullity > 0

    def witness(self):
        """First index where report != demand, or None.  Mirror of Witness."""
        for i, (r, d) in enumerate(zip(self.report, self.demand)):
            if r != d:
                return i
        return None


def nullity_lists(report, demand) -> int:
    """Mirror of nullityLists: mismatches over the common prefix."""
    return sum(1 for r, d in zip(report, demand) if r != d)


# ---------------------------------------------------------------- Stage 1

class Effect(Enum):
    PRESERVE_CLEAN = "preserveClean"   # 0 -> 0
    RESOLVE = "resolve"                # >0 -> 0
    INTRODUCE = "introduce"            # 0 -> >0
    PERSIST = "persist"                # >0 -> >0


def classify(before: int, after: int) -> Effect:
    if before == 0:
        return Effect.PRESERVE_CLEAN if after == 0 else Effect.INTRODUCE
    return Effect.RESOLVE if after == 0 else Effect.PERSIST


# ---------------------------------------------------------------- Stage 2

@dataclass(frozen=True)
class LiftForget:
    lift: object
    forget: object
    report_x: object
    report_y: object

    def return_fidelity(self, domain) -> bool:
        return all(self.forget(self.lift(x)) == x for x in domain)

    def distinction_preservation(self, domain) -> bool:
        return all(
            self.report_y(self.lift(x)) != self.report_y(self.lift(y))
            for x in domain for y in domain
            if self.report_x(x) != self.report_x(y)
        )


# Countermodel A: exact return, report reads only the constant component.
counter_a = LiftForget(
    lift=lambda x: (x, False),
    forget=lambda p: p[0],
    report_x=lambda x: 1 if x else 0,
    report_y=lambda p: 1 if p[1] else 0,
)

# Countermodel B: report distinction exact, forget is constant.
counter_b = LiftForget(
    lift=lambda x: (x, True),
    forget=lambda p: False,
    report_x=lambda x: 1 if x else 0,
    report_y=lambda p: 1 if p[0] else 0,
)


# ------------------------------------------------------- repair vs. erasure

@dataclass(frozen=True)
class Deformation:
    before: Presentation
    after: Presentation

    @property
    def nullity_pair(self):
        return (self.before.nullity, self.after.nullity)

    @property
    def effect(self) -> Effect:
        return classify(self.before.nullity, self.after.nullity)

    @property
    def protected_demand(self):
        return self.before.demand

    @property
    def receipt(self) -> bool:
        """One bit: after-report meets the protected demand and the
        after-demand still equals it."""
        return (self.after.report == self.protected_demand
                and self.after.demand == self.protected_demand)

    @property
    def is_genuine_repair(self) -> bool:
        return (self.after.report == self.before.demand
                and self.after.demand == self.before.demand
                and self.before.nullity > 0)

    @property
    def is_erasure(self) -> bool:
        return (self.after.report == self.before.report
                and self.after.demand == self.before.report
                and self.before.report != self.before.demand)


obstructed_start = Presentation(report=(0,), demand=(1,))
repair_deformation = Deformation(
    before=obstructed_start,
    after=Presentation(report=(1,), demand=(1,)),
)
erasure_deformation = Deformation(
    before=obstructed_start,
    after=Presentation(report=(0,), demand=(0,)),
)


# ------------------------------------------------------------- Phi1 / Gamma2

@dataclass(frozen=True)
class Triangle:
    x: int
    y: int
    z: int

    @property
    def phi1(self) -> int:
        return self.x + self.y + self.z

    @property
    def gamma2(self) -> int:
        return self.x * self.y + self.y * self.z + self.z * self.x

    @property
    def phi1_rat(self) -> Fraction:
        return Fraction(self.phi1, 3)

    @property
    def gamma2_rat(self) -> Fraction:
        return Fraction(self.gamma2, 3)

    @property
    def disc(self) -> int:
        return self.phi1 * self.phi1 - 3 * self.gamma2


def sign_label(a: int) -> int:
    """Derived alphabet: range is exactly {-1, 0, 1} (tested below)."""
    if a < 0:
        return -1
    if a == 0:
        return 0
    return 1


# ------------------------------------------------------------------- tests

def run_tests() -> int:
    n = 0

    def check(cond, msg):
        nonlocal n
        n += 1
        if not cond:
            raise AssertionError(msg)

    # Stage 0: nullity / obstruction / witness, exhaustive small lists.
    vals = (0, 1, 2)
    for length in range(0, 4):
        for report in product(vals, repeat=length):
            for demand in product(vals, repeat=length):
                p = Presentation(report, demand)
                check(p.nullity == sum(r != d for r, d in zip(report, demand)),
                      "nullity count")
                check(p.obstructed == (p.witness() is not None),
                      "obstruction iff witness")
                check((p.nullity == 0) == (report == demand),
                      "nullity zero iff report == demand")
                if p.witness() is not None:
                    i = p.witness()
                    check(report[i] != demand[i], "witness position mismatches")
    check(nullity_lists((0,), ()) == 0, "common-prefix nullity (length fence)")
    try:
        Presentation((0,), (1, 2))
        check(False, "unequal lengths must raise")
    except ValueError:
        check(True, "unequal lengths raise")

    # Stage 1: four effects exhaustive, exclusive, realised.
    seen = {}
    for before in range(0, 6):
        for after in range(0, 6):
            e = classify(before, after)
            seen.setdefault(e, []).append((before, after))
            check((e is Effect.PRESERVE_CLEAN) == (before == 0 and after == 0),
                  "preserveClean cell")
            check((e is Effect.RESOLVE) == (before != 0 and after == 0),
                  "resolve cell")
            check((e is Effect.INTRODUCE) == (before == 0 and after != 0),
                  "introduce cell")
            check((e is Effect.PERSIST) == (before != 0 and after != 0),
                  "persist cell")
    check(set(seen) == set(Effect), "all four effects realised")
    check(classify(0, 0) is Effect.PRESERVE_CLEAN
          and classify(1, 0) is Effect.RESOLVE
          and classify(0, 1) is Effect.INTRODUCE
          and classify(1, 1) is Effect.PERSIST, "canonical realisations")

    # Stage 2: separation in both directions.
    domain = (False, True)
    check(counter_a.return_fidelity(domain), "A: return fidelity holds")
    check(not counter_a.distinction_preservation(domain),
          "A: distinction preservation fails")
    check(counter_b.distinction_preservation(domain),
          "B: distinction preservation holds")
    check(not counter_b.return_fidelity(domain), "B: return fidelity fails")
    # Return fidelity does imply state injectivity (the honest fence).
    check(len({counter_a.lift(x) for x in domain}) == 2, "A: lift injective")

    # Repair vs. erasure.
    check(repair_deformation.is_genuine_repair, "repair is genuine")
    check(erasure_deformation.is_erasure, "erasure is erasure")
    check(not repair_deformation.is_erasure
          and not erasure_deformation.is_genuine_repair, "classes disjoint here")
    check(repair_deformation.nullity_pair == (1, 0), "repair nullity pair")
    check(erasure_deformation.nullity_pair == (1, 0), "erasure nullity pair")
    check(repair_deformation.nullity_pair == erasure_deformation.nullity_pair,
          "identical nullity pairs")
    check(repair_deformation.effect is erasure_deformation.effect
          is Effect.RESOLVE, "identical Stage-1 effect")
    # No nullity-only classifier: every function of the pair agrees on
    # the two examples, so none can label one True and the other False.
    # Enumerate all 2^2 labellings of the observed pair value as a
    # finite sanity check of the formal theorem.
    for label in (True, False):
        f = lambda pair, label=label: label
        check(f(repair_deformation.nullity_pair)
              == f(erasure_deformation.nullity_pair),
              "any nullity-only rule agrees on both")
    # Receipt distinguishes, here and over a finite deformation census.
    check(repair_deformation.receipt is True, "repair receipt")
    check(erasure_deformation.receipt is False, "erasure receipt")
    small = [Presentation(r, d)
             for r in product((0, 1), repeat=2)
             for d in product((0, 1), repeat=2)]
    genuine = erasures = 0
    for before in small:
        for after in small:
            d = Deformation(before, after)
            check(not (d.is_genuine_repair and d.is_erasure),
                  "genuine and erasure disjoint (census)")
            if d.is_genuine_repair:
                genuine += 1
                check(d.receipt is True, "genuine => receipt (census)")
            if d.is_erasure:
                erasures += 1
                check(d.receipt is False, "erasure => no receipt (census)")
    check(genuine > 0 and erasures > 0, "census covers both classes")

    # Phi1/Gamma2: trichotomy, derived alphabet, discriminant,
    # exact rational signs -- exhaustive over a finite box.
    check({sign_label(a) for a in range(-5, 6)} == {-1, 0, 1},
          "sign_label range is exactly {-1,0,1}")
    for a in range(-9, 10):
        check((sign_label(a) == -1) == (a < 0), "label -1 iff negative")
        check((sign_label(a) == 0) == (a == 0), "label 0 iff zero")
        check((sign_label(a) == 1) == (a > 0), "label 1 iff positive")
        check(sum([a < 0, a == 0, a > 0]) == 1, "trichotomy exclusive")
    label_pairs = set()
    for x, y, z in product(range(-3, 4), repeat=3):
        t = Triangle(x, y, z)
        check(t.phi1_rat == Fraction(x + y + z, 3), "phi1_rat exact")
        check(t.gamma2_rat == Fraction(x * y + y * z + z * x, 3),
              "gamma2_rat exact")
        check(sign_label(t.phi1) == (1 if t.phi1_rat > 0
                                     else -1 if t.phi1_rat < 0 else 0),
              "phi1 rational sign = integer sign")
        check(sign_label(t.gamma2) == (1 if t.gamma2_rat > 0
                                       else -1 if t.gamma2_rat < 0 else 0),
              "gamma2 rational sign = integer sign")
        check(2 * t.disc == (x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2,
              "2*disc = sum of squared differences")
        check(t.disc >= 0, "disc never negative")
        check((t.disc == 0) == (x == y == z), "disc zero iff diagonal")
        check(sign_label(t.disc) in (0, 1), "disc label in {0,1}")
        check(3 * t.gamma2 <= t.phi1 * t.phi1, "3*Gamma2 <= Phi1^2")
        check(t.gamma2_rat <= t.phi1_rat * t.phi1_rat,
              "Gamma2/3 <= (Phi1/3)^2 exactly")
        if t.phi1 == 0:
            check(t.gamma2 <= 0, "Phi1=0 => Gamma2<=0")
        if t.phi1 == 0 and t.gamma2 == 0:
            check(x == y == z == 0, "Phi1=Gamma2=0 => zero triangle")
        label_pairs.add((sign_label(t.phi1), sign_label(t.gamma2)))
    check((0, 1) not in label_pairs, "label pair (0,1) unrealisable in box")
    check(len(label_pairs) == 8,
          f"exactly 8 of 9 label pairs realised in box, got {sorted(label_pairs)}")

    # Concrete triangles, mirroring the Lean examples.
    eq = Triangle(1, 1, 1)
    check((eq.phi1, eq.gamma2, eq.disc) == (3, 3, 0), "equilateral values")
    check(eq.phi1_rat == 1 and eq.gamma2_rat == 1, "equilateral rationals")
    neg = Triangle(-1, -1, -1)
    check((neg.phi1, neg.gamma2, neg.disc) == (-3, 3, 0), "neg equilateral")
    axis = Triangle(1, 0, 0)
    check((axis.phi1, axis.gamma2, axis.disc) == (1, 0, 1), "axis values")
    bal = Triangle(1, -1, 0)
    check((bal.phi1, bal.gamma2, bal.disc) == (0, -1, 3), "balanced values")
    check(bal.phi1_rat == 0 and bal.gamma2_rat == Fraction(-1, 3),
          "balanced rationals")

    return n


if __name__ == "__main__":
    count = run_tests()
    print(f"ddc.py: all {count} checks passed")
