"""Small model controls for U0 rounds 66–75. Run directly with Python 3.10+."""

import re
from fractions import Fraction
from itertools import product
from pathlib import Path


def check(label, observed, expected):
    if observed != expected:
        raise ValueError(f"{label}: got {observed!r}, expected {expected!r}")
    print(f"{label}: {observed!r}")


def swatch_and_reply():
    # 'amber' is this example's comparison target. Alice's cue never moves it.
    positions = (("amber", "ochre"), ("ochre", "amber"))
    rows = [(layout.index("amber"), 0, word, "orange")
            for layout, word in product(positions, ("orange", "white"))]
    check("66 / fixed-swatch and left-side reaches coincide",
          [side == left for side, left, _, _ in rows], [True, True, False, False])
    check("66 / echo and constant orange replies coincide",
          [echo == constant for _, _, echo, constant in rows], [True, False, True, False])


    paired_takes = list(product(positions, positions, ("orange", "white")))
    check("66 / before-and-after side sequences matching the always-left rule",
          sum((first.index("amber"), second.index("amber")) == (0, 0)
              for first, second, _ in paired_takes), 2)
    check("66 / always-left takes preserving the physical swatch across the cue",
          sum(first[0] == second[0] for first, second, _ in paired_takes), 4)


    source = Path(__file__).with_name("prompt_66.md").read_text(encoding="utf-8")
    table = re.findall(
        r"^\| (\d+) \| (orange|white|\*silent\*) \| ([LR]) \| ([YN]) \| ([MS]1) \| (?:\*\*)?([LR])(?:\*\*)? \|$",
        source, re.MULTILINE,
    )
    check("66 / Fugu schedule row numbering", [int(row[0]) for row in table], list(range(1, 25)))
    choices = product(("orange", "white", "*silent*"), "LR", "YN", ("M1", "S1"))
    check("66 / Fugu schedule covers each crossed condition once",
          sorted(row[1:5] for row in table) == sorted(choices), True)
    check("66 / Fugu schedule's recorded end sides agree with its swaps",
          all((start != end) == (swap == "Y") for _, _, start, swap, _, end in table), True)


def effect_of_asking():
    # In this two-take schedule practice and a preliminary question coincide.
    standard = [(0, 0), (1, 1)]
    reversed_order = [(1, 0), (0, 1)]
    for label, schedule, expected in (("original", standard, True),
                                      ("reversed", reversed_order, False)):
        question_rule = [asked for asked, _ in schedule]
        practice_rule = [practised for _, practised in schedule]
        check(f"67 / {label} schedule gives identical predictions",
              question_rule == practice_rule, expected)


def descriptions():
    # Hypothetical, speaker-attributed entries; neither model is human testimony.
    looking = [("amber", "orange", "doubtfully"), ("amber", "orange", "curiously")]
    check("68 / distinct (swatch, word) records and manner descriptions",
          (len({row[:2] for row in looking}), len({row[2] for row in looking})), (1, 2))
    towels = [("wet", "clammy"), ("wet", "cooling")] * 2
    check("69 / hits for constant wet and constant clammy rules on four invented rows",
          (sum(word == "wet" for word, _ in towels),
           sum(feel == "clammy" for _, feel in towels)), (4, 2))


    # The extra comparison rule declares a tie whenever the two word labels match.
    pairs = [towels[:2], towels[1:3]]
    check("69 / comparisons tied by the word rule and by the attributed labels",
          [(left[0] == right[0], left[1] == right[1]) for left, right in pairs], [(True, False)] * 2)


def timing():
    check("70 / same six-frame lag in seconds at 24 and 30 frames per second",
          (Fraction(6, 24), Fraction(6, 30)), (Fraction(1, 4), Fraction(1, 5)))
    check("70 / elapsed totals on the same two successive edges",
          tuple(map(sum, ((1, 1), (2, 3)))), (2, 5))
    for hand_frame in (102, 105):
        durations = (hand_frame - 100, 106 - hand_frame)
        check(f"70 / total with hand cue at frame {hand_frame}", sum(durations), 6)
    takes = [(2, 0), (1, 1)]
    check("71 / total absolute frame errors", [sum(map(abs, p)) for p in takes], [2, 2])
    check("71 / squared Euclidean frame errors",
          [sum(x * x for x in p) for p in takes], [4, 2])


def transmission():
    # Nine 'rushed' files, one 'fine' file. Keep the public texts identical.
    copied = [("rushed", "Liv-1")] * 9 + [("fine", "Tom-1")]
    independent = [("rushed", f"report-{k}") for k in range(9)] + [("fine", "report-9")]
    check("72 / stripped files are identical",
          [word for word, _ in copied] == [word for word, _ in independent], True)
    for label, rows, expected in (("copied", copied, Fraction(1, 2)),
                                  ("independent", independent, Fraction(9, 10))):
        originals = set(rows)
        share = Fraction(sum(word == "rushed" for word, _ in originals), len(originals))
        check(f"72 / share of original reports in {label} history", share, expected)
    # Assign both copy-history originals to the same take; ten outputs still remain.
    first_take = {word for word, _ in copied}
    check("72 / sole take has a rushed report and unanimous rushed reports",
          ("rushed" in first_take, first_take == {"rushed"}), (True, False))
    # Alice records a shade and a finish. Bob's label depends only on the shade.
    alice = list(product(("light", "dark"), ("matte", "glossy")))
    bob = {a: a[0] for a in alice}
    check("73 / preimage sizes of Bob's two labels",
          [sum(bob[a] == shade for a in alice) for shade in ("light", "dark")], [2, 2])
    check("73 / reverse finish predictions correct across all four cases",
          [sum(rule[shade == "dark"] == finish for shade, finish in alice)
           for rule in product(("matte", "glossy"), repeat=2)], [2, 2, 2, 2])


    familiar, held_out = alice[:-1], alice[-1]
    extensions = [table for table in product(("light", "dark"), repeat=len(alice))
                  if all(table[i] == bob[a] for i, a in enumerate(familiar))]
    check("73 / held-out labels allowed by the three familiar rows",
          sorted({table[alice.index(held_out)] for table in extensions}), ["dark", "light"])


def grip_and_presence():
    # By construction the disconnector interrupts only the person's path.
    def grip(person, motor, connected):
        return bool(person and connected or motor), False  # pressure, bypass load

    peer = (True, False)
    motor = (False, True)
    check("74 / connected grip views for peer and motor alone",
          [grip(*source, True) for source in (peer, motor)], [(True, False)] * 2)
    check("74 / disconnected views with the motor still able to load the strand",
          [grip(*source, False) for source in (peer, motor)], [(False, False), (True, False)])
    check("74 / a motor can mask a simultaneous contribution even across disconnection",
          [grip(True, True, c) for c in (True, False)],
          [grip(False, True, c) for c in (True, False)])
    choices = list(product((0, 1), repeat=2))  # previous, current
    check("74 / (previous,current) choices separating prompt and delayed replies",
          [(old, new) for old, new in choices if old != new], [(0, 1), (1, 0)])
    # The label names a rival interpretation, not a reading Jeremy supplied.
    telling = "I was, and now I am."
    cases = [(telling, "division encountered then"), (telling, "division supplied later")]
    check("75 / distinct tellings and distinct readings",
          (len({text for text, _ in cases}), len({reading for _, reading in cases})), (1, 2))


    orders = [("a", "b"), ("b", "a")]
    check("75 / identical retained marks with opposite first tokens",
          (set(orders[0]) == set(orders[1]), orders[0][0] == orders[1][0]), (True, False))


if __name__ == "__main__":
    swatch_and_reply()
    effect_of_asking()
    descriptions()
    timing()
    transmission()
    grip_and_presence()
