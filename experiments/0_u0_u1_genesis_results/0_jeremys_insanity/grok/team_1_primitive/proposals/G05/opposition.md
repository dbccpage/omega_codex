# Opposition to G05

No `prose.md` or `math.md` was on disk. The statement opposed is `Witness.lean` and `example.py`.

## What stays inside the brief

The carrier is one point, `Unit`. The comparison returns `()`. The zero test is constantly false, so the self-comparison lies outside the zero test. Sameness of that point with itself fails (`proposals/G05/Witness.lean` lines 16–31). The Python check records the same split and also records `point == point` (`proposals/G05/example.py` lines 19–24). That matches `singleton_nonzero_self`: a nonzero self-comparison on one point, with the only point still equal to itself (`fm/lean/PrimitiveVocabulary.lean` lines 35–39). The attempt to refute this instance does not land.

## Where a wider reading breaks

"Not a sameness of that point with itself" does not mean "not the same point." The Lean conjunct `∀ y : Unit, y = ()` and the Python assert `point == point` already contradict that reading. Host equality holds. The zero test does not.

"Every one-point carrier fails self-sameness" is also wider than the brief, and it fails on the same comparison with a different zero test. Let `Z` hold of `()`. Then `Z (D () ())` holds, so the point is sameness with itself. The brief's instance is the constantly false test. A different test is a different term.

The failed zero test also does not yield `() ≠ ()`, and it does not feed G03. G03 needs diagonal zero before an off-diagonal failure can force host inequality. Here the diagonal zero is the hypothesis that was dropped. The packet does not say the point fails to be identical, does not say every self-comparison is nonzero, and does not state a wall.
