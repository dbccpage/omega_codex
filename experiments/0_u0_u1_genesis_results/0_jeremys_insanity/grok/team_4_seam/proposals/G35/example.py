"""G35. Five stored fields do not set a standing bit."""

packet = {
    "report": True,
    "jurisdiction": True,
    "permission": True,
    "procedure": True,
    "appeal": True,
}

held_without = {"packet": packet, "standing": False}
held_with = {"packet": dict(packet), "standing": True}

assert set(packet) == {"report", "jurisdiction", "permission", "procedure", "appeal"}
assert len(packet) == 5
assert all(packet[field] is True for field in packet)
assert held_without["packet"] == held_with["packet"]
assert held_without["standing"] is False
assert held_with["standing"] is True
assert "standing" not in packet


def admits_standing_function(left, right):
    return not (left["packet"] == right["packet"] and left["standing"] != right["standing"])


assert not admits_standing_function(held_without, held_with)
