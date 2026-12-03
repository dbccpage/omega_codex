"""Replay the finite tasks from The Upper Paleolithic Transition. Python 3, standard library."""

from collections import defaultdict
from itertools import product
from statistics import median


BITS = (0, 1)
HUNGER, SEX, FIGHT = (3, 0, 0), (0, 3, 0), (0, 0, 3)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def reflex(drives, pulse):
    """A food reach, an approach gated by a contact pulse, or protective bracing."""
    strongest = drives.index(max(drives))
    return (1, pulse, 0)[strongest]


def contacts(motor, second_motor, port, reversal):
    pair = (motor ^ reversal, second_motor)
    return pair if port == 0 else pair[::-1]


def compatible_controls(log):
    # Fit the four possible stable relationships between a motor bit and a port bit.
    return [(port, reversal) for port, reversal in product(BITS, repeat=2)
            if all(pair[port] == motor ^ reversal for motor, pair in log)]


def control_task():
    hits = trials = tied = disconnected = stale_hits = restored_hits = reflex_hits = 0
    for port, reversal in product(BITS, repeat=2):
        log = []
        for drive_a, drive_b in product((HUNGER, FIGHT), repeat=2):
            a, b = reflex(drive_a, 0), reflex(drive_b, 0)
            log.append((a, contacts(a, b, port, reversal)))
        fitted, = compatible_controls(log)
        guessed_port, guessed_reversal = fitted
        # New drive and independent partner pulses were absent from training.
        for pulse_a, pulse_b in product(BITS, repeat=2):
            a, b = reflex(SEX, pulse_a), reflex(SEX, pulse_b)
            observation = contacts(a, b, port, reversal)
            require(observation[guessed_port] == a ^ guessed_reversal, "transfer")
        # Ask for each possible effect. Use the inferred inverse to choose a command.
        # A rewired body reverses the consequence of that same command.
        reversed_log = [(a, contacts(a, b, port, 1-reversal))
                        for a, b in product(BITS, repeat=2)]
        updated, = compatible_controls(reversed_log)
        for goal, partner in product(BITS, repeat=2):
            reflex_command = reflex(SEX, goal)
            reflex_hits += contacts(reflex_command, partner, port, reversal)[port] == goal
            command = goal ^ guessed_reversal
            hits += contacts(command, partner, port, reversal)[port] == goal
            stale_hits += contacts(command, partner, port, 1-reversal)[port] == goal
            new_command = goal ^ updated[1]
            restored_hits += contacts(new_command, partner, port, 1-reversal)[port] == goal
            trials += 1
        # Echo: the second port tracks the controller just as faithfully.
        echo_log = [(a, contacts(a, a, port, reversal)) for a in BITS]
        tied += len(compatible_controls(echo_log)) == 2
        # Yoked playback: same screen movies at each motor setting, no causal linkage.
        playback = [(m, pair) for m in BITS for _, pair in log]
        disconnected += not compatible_controls(playback)
    require((hits, trials, stale_hits, restored_hits, tied, disconnected) ==
            (16, 16, 0, 16, 4, 4), "control and counterexamples")
    require(reflex_hits == 8, "reflex-only baseline")
    print(f"Drives alone {reflex_hits}/{trials}; motor control: {hits}/{trials}; frozen after reversal {stale_hits}/{trials}; "
          f"relearned {restored_hits}/{trials}. Echo ties {tied}/4; playback no fit {disconnected}/4.")


def partner_task():
    # At the next tick an approach-ready body receives a pulse and may answer.
    # With its reproductive drive active this reflex and a simple contact relay
    # have identical output for every input. Expose only the next-tick answers.
    def peer(pulses):
        return tuple(reflex(SEX, p) for p in pulses)

    changes = relay_matches = total = 0
    for history in product(BITS, repeat=3):
        tape = peer(history)
        for at in range(3):
            altered = list(history)
            altered[at] ^= 1
            new_reply = peer(altered)
            changes += new_reply != tape
            relay_matches += new_reply == tuple(altered)
            total += 1
    require((changes, relay_matches, total) == (24, 24, 24), "partner counterexample")
    print("Partner: live response differs from old tape on 24/24 single-pulse edits. "
          "An impersonal relay reproduces the live response on all 24.")


def reach_task():
    # Depth exists in the environment. The actor receives only a contact bit.
    # Downstream action 0 ends the reach; 1 adds a reach at an effort cost.
    def contact(distance, span):
        return int(distance <= span)

    def relief(distance, span, choice):
        return int(span * (1 + choice) >= distance) - choice * 0.25

    def trial_reward(distance, span, writer, reader, read_mark):
        first_touch = contact(distance, span)
        outside_mark = writer[first_touch]
        action = reader[read_mark(outside_mark)]
        return relief(distance, span, action)

    distances = (1, 2)
    maps = list(product(BITS, repeat=2))
    # Across the delay internal trial memory is cleared. Offer a writable two-sided
    # token and search all 16 write/read conventions using only resulting drive relief.
    scored = {}
    for writer, reader in product(maps, repeat=2):
        scored[writer, reader] = sum(trial_reward(d, 1, writer, reader, lambda m: m)
                                     for d in distances)
    best = max(scored.values())
    winners = [code for code, score in scored.items() if score == best]

    def optimal_hits(span, distance_set, writer, reader, transform):
        count = 0
        for d in distance_set:
            score = trial_reward(d, span, writer, reader, transform)
            count += score == max(relief(d, span, action) for action in BITS)
        return count

    for writer, reader in winners:
        intact = optimal_hits(2, (2, 4), writer, reader, lambda m: m)
        erased = optimal_hits(2, (2, 4), writer, reader, lambda m: 0)
        flipped = optimal_hits(2, (2, 4), writer, reader, lambda m: 1-m)
        require((intact, erased, flipped) == (2, 1, 0), "delayed mark controls")
    require(len(winners) == 2, "two interchangeable codes should earn maximal relief")
    # Combine the two tasks. Inscribe the mark through the calibrated motor port.
    # Trial-specific memory clears before read-back; learned wiring and code persist.
    retained = wiped = opposed = combined_trials = 0
    for port, reversal in product(BITS, repeat=2):
        training = [(a, contacts(a, b, port, reversal)) for a, b in product(BITS, repeat=2)]
        (learned_port, sign), = compatible_controls(training)
        for (writer, reader), d, partner in product(winners, (2, 4), BITS):
            touch = contact(d, 2)
            move = writer[touch] ^ sign
            tablet = contacts(move, partner, port, reversal)
            optimum = max(relief(d, 2, a) for a in BITS)
            def succeeds(mark):
                return relief(d, 2, reader[mark]) == optimum
            value = tablet[learned_port]
            retained += succeeds(value)
            wiped += succeeds(0)
            opposed += succeeds(1-value)
            combined_trials += 1
    require((retained, wiped, opposed, combined_trials) == (32, 16, 0, 32), "combined task")
    # Can this observation distinguish the same two depths? Moving the objects OR
    # changing the body can make both contact histories identical.
    def distinguishes(ds, span):
        return len({contact(d, span) for d in ds}) == len(ds)
    require(distinguishes((1, 2), 1) and not distinguishes((1, 2), 2)
            and not distinguishes((2, 3), 1), "body and niche")
    print("Reach: first touch separates distances 1/2 at span 1; merges them at span 2. "
          "Moving both out of reach also merges them. "
          f"{len(winners)}/16 optimal mark codes; transferred actions per code "
          f"intact {intact}/2, erased {erased}/2, flipped {flipped}/2.")
    print(f"Combined reach, motor and external mark: intact {retained}/{combined_trials}; "
          f"wiped {wiped}/{combined_trials}; flipped {opposed}/{combined_trials}.")


def authorship_task():
    # The possible histories and the persistence of a motor trace are added terms.
    # A second body may leave a mark alone, change it, or replace it with an equal mark.
    histories = list(product(BITS, repeat=3))
    unknown = defaultdict(set)
    with_recall = defaultdict(set)
    witnessed = defaultdict(set)
    for original, peer_mark, rewrote in histories:
        final = peer_mark if rewrote else original
        unknown[final].add(rewrote)
        with_recall[original, final].add(rewrote)
        witnessed[final, rewrote].add(rewrote)
    definite = {k: s for k, s in with_recall.items() if len(s) == 1}
    require(not any(len(v) == 1 for v in unknown.values()), "current mark does not identify writer")
    require(definite == {(0, 1): {1}, (1, 0): {1}}, "only a changed mark certifies replacement")
    require(all(len(v) == 1 for v in witnessed.values()), "separate write witness")
    print("Last writer: current mark 0/2 distinct views determinate; adding the remembered "
          "original resolves 2/4; an accurate write-event flag resolves 4/4.")


def score_slips(slips, times):
    groups = defaultdict(list)
    for slip, time in zip(slips, times):
        groups[slip].append(time)
    require(len(slips) == len(times) == 12 and len(groups) == 4
            and all(len(g) == 3 for g in groups.values()), "incomplete ledger")
    fs, fl, ss, sl = (median(groups[k]) for k in product(BITS, repeat=2))
    lean = (fl - fs, sl - ss)
    beat = (ss - fs, sl - fl)
    if min(lean) >= 6 and beat == (0, 0):
        return "lean"
    if min(beat) >= 6 and lean == (0, 0):
        return "beat"
    raise ValueError("outside these two noiseless fixture families")


def institution_task():
    # Hidden from the manager until the respective worksheet fields are released.
    base = [(0, 1), (1, 1), (0, 0), (1, 0), (0, 0), (0, 1),
            (1, 0), (1, 1), (1, 0), (0, 0), (1, 1), (0, 1)]
    views = defaultdict(lambda: defaultdict(set))
    for swap, timing_column in product(BITS, repeat=2):
        slips = tuple((y, x) if swap else (x, y) for x, y in base)
        times = tuple(12 + 12 * row[timing_column] for row in base)
        verdict = score_slips(slips, times)
        records = {"teller": slips, "timer": times,
                   "totals": (tuple(sorted(slips)), tuple(sorted(times))),
                   "joined": tuple(zip(slips, times))}
        for name, record in records.items():
            views[name][record].add(verdict)
    counts = {name: (sum(len(answers) == 1 for answers in by_view.values()), len(by_view))
              for name, by_view in views.items()}
    require(counts == {"teller": (0, 2), "timer": (0, 2), "totals": (0, 1),
                       "joined": (4, 4)}, "worksheet collision")
    # Three desk reports, each declaring where its description came from.
    single = {"timer": (), "clerk": ("timer",), "manager": ("clerk",)}
    separate = {"timer": (), "teller": (), "manager": ("timer",)}
    def roots(records, node):
        parents = records[node]
        if not parents:
            return {node}
        return set().union(*(roots(records, p) for p in parents))
    def sources(records):
        return set().union(*(roots(records, desk) for desk in records))
    require(len(sources(single)) == 1 and len(sources(separate)) == 2, "declared origins")
    print(f"Institution, determinate reports/distinct views: {dict(counts)}. "
          "Three voices can have one declared origin or two.")


def constraint_task():
    # Each local rule excludes one of eight 3-bit assignments and is a 3-literal clause.
    candidates = list(product(BITS, repeat=3))
    def accepts(plan, rules):
        return all(any(bit != forbidden for bit, forbidden in zip(plan, veto))
                   for veto in rules)
    def solutions(rules):
        return [plan for plan in candidates if accepts(plan, rules)]
    split = len(candidates) // 2
    offices = [candidates[:split], candidates[split:]]
    require(all(len(solutions(o)) == 4 for o in offices), "local feasibility")
    require(not solutions(candidates), "joint infeasibility")
    withdrawn = candidates[-1]
    require(solutions(candidates[:-1]) == [withdrawn], "witness for repaired instance")
    print("Constraints: 4/8 assignments pass each office separately; 0/8 pass both. "
          "With the veto on 111 removed, only 111 passes all seven.")


if __name__ == "__main__":
    control_task()
    partner_task()
    reach_task()
    authorship_task()
    institution_task()
    constraint_task()
