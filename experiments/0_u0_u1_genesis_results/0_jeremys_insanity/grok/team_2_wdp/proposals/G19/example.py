"""G19. Five names. No sixth name WD2-T1, and no theorem of that name."""

NAMES = [
    "related_refl",
    "related_symm",
    "related_trans",
    "related_mono",
    "related_stable",
]

assert len(NAMES) == 5
assert len(set(NAMES)) == 5
assert NAMES == [
    "related_refl",
    "related_symm",
    "related_trans",
    "related_mono",
    "related_stable",
]
assert "WD2-T1" not in NAMES


def has_wd2_t1_theorem(names):
    return "WD2-T1" in names


assert has_wd2_t1_theorem(NAMES) is False
