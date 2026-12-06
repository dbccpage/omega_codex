# Pair used: (False, False) and (False, True). Collision is the first bit, not Prod.snd.
left_input = (False, False)
right_input = (False, True)


def transcript(pair):
    return pair[0]


assert transcript(left_input) == transcript(right_input)
assert left_input[1] != right_input[1]
assert left_input != right_input


def records_both(record):
    bit = transcript(left_input)
    return record.get(bit) == left_input and record.get(bit) == right_input


assert records_both({False: left_input}) is False
assert records_both({False: right_input}) is False
assert records_both({}) is False
