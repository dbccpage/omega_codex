"""Eight-step stopping times for the review rule in situated_inquiry_check.py."""
from collections import Counter
from itertools import accumulate, product


def first_stop(increments):
    return next((step for step, total in enumerate(accumulate(increments), 1)
                 if step >= 4 and total <= -3), None)


def window_comparison():
    horizon = 8
    delays = []
    for delay in range(horizon + 1):
        increments = [-1] * delay + [4] * (horizon - delay)
        stop = first_stop(increments)
        delays.append({"initial_losses": delay, "stop": stop,
                       "realized": sum(increments[:stop]), "full_horizon": sum(increments)})

    stops = Counter()
    profitable_completions_lost = 0
    for increments in product((-1, 4), repeat=horizon):
        stop = first_stop(increments)
        stops[str(stop) if stop else "never"] += 1
        if stop is not None and stop < horizon and sum(increments) > 0:
            profitable_completions_lost += 1

    return {"horizon": horizon, "delays": delays, "first_stop_counts": dict(stops),
            "positive_completions_cut_short": profitable_completions_lost}
