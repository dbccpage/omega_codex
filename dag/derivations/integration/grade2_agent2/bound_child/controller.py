"""Caller-bound replay and terminalization for the retained-profile bridge."""

from pfp.infrastructure.adapters import retained_profile_cec_bridge as bridge


def replay_child_for(problem, packet, receipt) -> bool:
    """Verify the accepted receipt for this packet and this exact caller value."""
    try:
        return (
            bridge._problem_replays(problem)
            and type(packet) is bridge.CECChildPacketV1
            and type(receipt) is bridge.CECChildEvaluationV1
            and receipt.accepted is True
            and bridge.replay_cec_child_packet(packet, receipt)
            and packet.parent == problem
        )
    except (AttributeError, TypeError, ValueError, bridge.CanonicalizationError):
        return False


def terminalize_declared_search(problem, same_level, cec_packets, exhaustion):
    """Keep the declared search family intact when checking its exhaustion."""
    def replay(packet, receipt):
        return replay_child_for(problem, packet, receipt)

    return bridge._terminalize_declared_search_impl(
        problem, same_level, cec_packets, exhaustion, _cec_replay=replay
    )
