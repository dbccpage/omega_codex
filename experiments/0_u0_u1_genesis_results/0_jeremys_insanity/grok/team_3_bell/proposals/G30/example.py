"""G30. Kill. Two report shapes are data. Inequality does not select the Born rule."""
shape_one = ("oneWeight", 1)
shape_two = ("twoWeights", (9, 25), (16, 25))

assert shape_one != shape_two
assert 9 + 16 == 25
