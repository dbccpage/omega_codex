panel_a = (False, False)
panel_b = (False, True)


def attended(panel):
    return panel[0]


def bystander(panel):
    return panel[1]


def party_comparison(left, right):
    return attended(left) != attended(right)


def party_not(bit):
    return not bit


assert attended(panel_a) == attended(panel_b)
assert bystander(panel_a) != bystander(panel_b)
assert panel_a != panel_b
assert party_comparison(panel_a, panel_b) is False
assert party_not(attended(panel_a)) == party_not(attended(panel_b))
