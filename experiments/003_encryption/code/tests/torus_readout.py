"""Enumerate the 2x2 torus using the edge order of engine_majorana."""
from collections import Counter
from itertools import product


def horizontal(row, column):
    return 2 * (row % 2) + column % 2


def vertical(row, column):
    return 4 + 2 * (row % 2) + column % 2


def syndrome(edge, row, column):
    return (edge[horizontal(row, column)] ^ edge[vertical(row, column + 1)]
            ^ edge[horizontal(row + 1, column)] ^ edge[vertical(row, column)])


def loops(edge):
    return (edge[horizontal(0, 0)] ^ edge[horizontal(0, 1)],
            edge[vertical(0, 0)] ^ edge[vertical(1, 0)])


vertices = [(row, column) for row in range(2) for column in range(2)]
edges = [((r, c), (r, (c + 1) % 2)) for r, c in vertices]
edges += [((r, c), ((r + 1) % 2, c)) for r, c in vertices]
closed = [edge for edge in product((0, 1), repeat=8)
          if all(syndrome(edge, r, c) == 0 for r, c in vertices)]
changes = {tuple(vertex[2 * a[0] + a[1]] ^ vertex[2 * b[0] + b[1]]
                 for a, b in edges)
           for vertex in product((0, 1), repeat=4)}
classes = {min(tuple(a ^ b for a, b in zip(edge, change)) for change in changes)
           for edge in closed}
assert (len(closed), len(changes), len(classes)) == (32, 8, 4)
assert all(loops(edge) == loops(tuple(a ^ b for a, b in zip(edge, change)))
           for edge in closed for change in changes)
assert len({loops(edge) for edge in classes}) == 4
print('32 zero-syndrome records, 4 classes, loop labels:', Counter(map(loops, closed)))
