"""G39 kill: five counters are not one sequence.

item cost, glyph tally, carrier cardinality, demand, homological degree.
"""

counters = (2, 3, 4, 5, 6)

assert len(counters) == 5
assert len(set(counters)) == 5
assert counters != (counters[0],) * 5
