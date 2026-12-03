"""Two finite interpretations of Participation.lean. Run with Python 3.10+."""

from collections import defaultdict
from dataclasses import dataclass, replace
from enum import Enum
from itertools import product
from pathlib import Path
import sys

# Reuse the two-port apparatus when running this file directly from its own folder.
if __package__:
    from ..upper_paleolithic_transition.experiment import compatible_controls, contacts
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from upper_paleolithic_transition.experiment import compatible_controls, contacts


BITS = (0, 1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def mark_task():
    """Enumerate every binary writer/reader and both possible contact conditions."""
    maps = tuple(product(BITS, repeat=2))
    coordinated = isolated_changed = cases = 0
    for writer, reader, contact in product(maps, maps, BITS):
        mark = writer[contact]
        original = reader[mark]
        new_reader = (reader[1], reader[0])
        coordinated += new_reader[1 - mark] == original
        isolated_changed += reader[1 - mark] != original
        cases += 1
    check((coordinated, isolated_changed, cases) == (32, 16, 32), "mark controls")
    print(f"Recode both ends: {coordinated}/{cases} actions preserved. "
          f"Flip the mark alone: {isolated_changed}/{cases} actions changed.")


def port_task():
    """Change the question after calibration and externally set both ports."""
    observations = defaultdict(set)
    training_views = {}
    goal_hits = port_hits = total = 0
    for port, reversal in product(BITS, repeat=2):
        log = [(a, contacts(a, b, port, reversal)) for a, b in product(BITS, repeat=2)]
        (learned_port, _), = compatible_controls(log)
        # On these balanced data the direction of the total change reveals polarity.
        counts = tuple(tuple(sorted(sum(pair) for a, pair in log if a == command))
                       for command in BITS)
        training_views[port, reversal] = counts
        inferred_flip = int(sum(counts[1]) < sum(counts[0]))
        for goal, other in product(BITS, repeat=2):
            out = contacts(goal ^ inferred_flip, other, port, reversal)
            goal_hits += out[port] == goal
        for pair in product(BITS, repeat=2):
            target = pair[port]
            port_hits += pair[learned_port] == target
            observations[counts, sum(pair)].add(target)
            total += 1
    for reversal in BITS:
        check(training_views[0, reversal] == training_views[1, reversal], "port exchange")
    check((goal_hits, port_hits, total) == (16, 16, 16), "old goal and new port query")
    for (_, count), targets in observations.items():
        expected = {0, 1} if count == 1 else {int(count == 2)}
        check(targets == expected, "what a count warrants")
    print("Count-only controller: 16/16 on the original motor task. After the clamp, "
          "the port learner reads 16/16. At total 1, either requested bit fits.")


class Delivery(Enum):
    HECKLING = "heckling"
    BAFFLED = "baffled"


@dataclass(frozen=True)
class NamedTake:
    laughed: bool
    performer_words: Delivery | None
    partner_words: Delivery | None = None

    def next_take(self, aim=Delivery.BAFFLED):
        if self.performer_words is None:
            return "leave open"
        return "keep" if self.performer_words == aim else "stretch the lean"



@dataclass(frozen=True)
class Turn:
    cue_on_film: bool
    spoke: bool


def play(grin):
    # These players agreed in advance to hand over the line on the grin.
    return Turn(cue_on_film=grin, spoke=grin)


def twins_task():
    live = play(True)
    edited = replace(live, cue_on_film=False)
    withheld = play(False)
    check(edited.cue_on_film == withheld.cue_on_film and edited.spoke != withheld.spoke,
          "redaction versus withholding")

    # The first rehearsal asks only whether the room laughed. The participants
    # supply the new contrast and the retake rule in this invented interpretation.
    laughed = True
    before = "keep" if laughed else "retry"
    first_words = NamedTake(laughed, Delivery.HECKLING)
    partner_replies = replace(first_words, partner_words=Delivery.BAFFLED)
    corrected = replace(partner_replies, performer_words=Delivery.BAFFLED)
    withdrawn = replace(partner_replies, performer_words=None)
    revised_path = [first_words, partner_replies, corrected]
    direct_words = NamedTake(laughed, Delivery.BAFFLED)
    direct_path = [direct_words, replace(direct_words, partner_words=Delivery.BAFFLED)]
    check(revised_path[-1] == direct_path[-1] and revised_path != direct_path, "route")
    check(corrected.partner_words == withdrawn.partner_words == Delivery.BAFFLED, "attribution")
    check((before, partner_replies.next_take(), corrected.next_take(), withdrawn.next_take())
          == ("keep", "stretch the lean", "keep", "leave open"), "rehearsal rules")
    possible = tuple(Delivery) + (None,)
    by_laugh = defaultdict(set)
    by_words = defaultdict(set)
    for heard_laugh, performer, partner in product((False, True), possible, possible):
        take = NamedTake(heard_laugh, performer, partner)
        by_laugh[heard_laugh].add(take.next_take())
        by_words[performer].add(take.next_take())
    check(all(len(v) == 3 for v in by_laugh.values()) and
          all(len(v) == 1 for v in by_words.values()), "report adequacy")
    print("Cue absent on both films. After redaction the terminal spoke; "
          "after live withholding it waited.")
    print(f"Same laugh. Before the concern: {before}. After the objection: "
          f"{partner_replies.next_take()}. After revision: {corrected.next_take()}. "
          f"If withdrawn: {withdrawn.next_take()}.")
    print("Across 18 named takes, each laughter value fits three plans. "
          "Each performer's response fixes one plan under the agreed rule.")


@dataclass(frozen=True)
class Cues:
    lean_frame: int
    beat_frame: int


class TimingQuestion(Enum):
    FRAME = "At which frame?"
    LATER = "Later than frame 12?"

    def read(self, frame):
        return frame if self is TimingQuestion.FRAME else frame > 12


@dataclass(frozen=True)
class AfterLandmark:
    mark: int

    def read(self, frame):
        return frame > self.mark


class Pass(Enum):
    DECLINED = "partner passed"


@dataclass(frozen=True)
class Request:
    opening: tuple[NamedTake, ...]
    aim: Delivery
    question: TimingQuestion | AfterLandmark
    partner_move: Cues | Pass

    def trial_available(self):
        if not self.opening:
            return False
        wants_trial = self.opening[-1].next_take(self.aim) == "stretch the lean"
        return wants_trial and isinstance(self.partner_move, Cues)

    def predictions(self):
        if self.trial_available():
            cues = self.partner_move
            return self.question.read(cues.lean_frame), self.question.read(cues.beat_frame)
        return None

    def laws_for_answer(self, reported):
        """The scorer sees the agreed answer and the two public rival predictions."""
        pair = self.predictions()
        if pair is None:
            raise ValueError("no offered test to score")
        return {law for law, answer in zip(("lean", "beat"), pair) if answer == reported}


class Decision(Enum):
    KEEP = "keep this take"
    RETRY = "try the same concern again"
    REVISE = "reopen with the new concern"
    WITHDRAW = "close the request"


@dataclass(frozen=True)
class Retake:
    request: Request
    observed_frame: int
    decision: Decision
    performer_words: str
    partner_words: str | None

    def __post_init__(self):
        if not self.request.trial_available():
            raise ValueError("a retake needs a requested and offered trial")

    def matching_laws(self):
        return self.request.laws_for_answer(self.request.question.read(self.observed_frame))


def retake_task():
    # These records are invented. All frames use the same final tap as origin.
    opening = (NamedTake(True, Delivery.HECKLING),
               NamedTake(True, Delivery.HECKLING, Delivery.BAFFLED))
    request = Request(opening, Delivery.BAFFLED, TimingQuestion.FRAME, Cues(24, 12))
    check(opening[-1].next_take(Delivery.HECKLING) == "keep", "aim changes plan")
    for offer, exact, later in (
        (Cues(24, 12), (24, 12), (True, False)),
        (Cues(24, 24), (24, 24), (True, True)),
        (Cues(24, 36), (24, 36), (True, True)),
    ):
        tried = replace(request, partner_move=offer)
        check(tried.predictions() == exact, "exact predictions")
        check(replace(tried, question=TimingQuestion.LATER).predictions() == later, "coarse predictions")
        print(f"Lean {offer.lean_frame}, beat {offer.beat_frame}: "
              f"exact predictions {exact}; later than 12? {later}.")

    # Refusals, an already met aim, and withdrawn requests give no trial.
    withdrawal = replace(opening[-1], performer_words=None)
    for unavailable in (replace(request, opening=()), replace(request, partner_move=Pass.DECLINED),
                        replace(request, aim=Delivery.HECKLING),
                        replace(request, opening=opening + (withdrawal,))):
        check(unavailable.predictions() is None, "no offered test")
        try:
            Retake(unavailable, 24, Decision.KEEP, "keep it", None)
        except ValueError:
            continue
        raise ValueError("fabricated a retake without an available trial")

    split = replace(request, partner_move=Cues(24, 36))
    trials = [
        (24, Decision.KEEP, "That pause made the machine sound lost.", {"lean"}),
        (24, Decision.RETRY, "Still heckling. Can we try again?", {"lean"}),
        (36, Decision.KEEP, "That one worked for me.", {"beat"}),
        (30, Decision.KEEP, "Keep it. The interruption worked.", set()),
        (24, Decision.REVISE, "The word is tender. That is what I want to try.", {"lean"}),
        (24, Decision.WITHDRAW, "Let's drop my request.", {"lean"}),
    ]
    for frame, decision, words, expected in trials:
        trial = Retake(split, frame, decision, words, "I heard an impatient machine.")
        check(trial.matching_laws() == expected, "timing under the offered cues")
        check(trial.request.opening == opening and trial.performer_words == words
              and trial.partner_words == "I heard an impatient machine.", "preserve both accounts")
        matches = ", ".join(sorted(trial.matching_laws())) or "neither"
        print(f"Frame {frame}: {matches}. Performer: {trial.performer_words} "
              f"Next: {trial.decision.value}.")
    coarse = replace(split, question=TimingQuestion.LATER)
    check(Retake(coarse, 24, Decision.KEEP, "keep", None).matching_laws() == {"lean", "beat"},
          "one observed frame, coarser question")
    coincident = replace(split, partner_move=Cues(24, 24))
    check(Retake(coincident, 24, Decision.KEEP, "keep", None).matching_laws() == {"lean", "beat"},
          "both laws fit coincident cues")


def choose_retake(opening, aim, question, offers):
    """Choose from Tom's actual offers before the entrance or subsequent replies exist."""
    for cues in offers:
        request = Request(opening, aim, question, cues)
        pair = request.predictions()
        if pair is not None and pair[0] != pair[1]:
            return request
    return None


def landmark_task():
    # Same public history and menu for either declaration and either rival.
    opening = (NamedTake(True, Delivery.HECKLING),
               NamedTake(True, Delivery.HECKLING, Delivery.BAFFLED))
    aim = Delivery.BAFFLED
    early, late = Cues(10, 14), Cues(22, 26)
    menu = (early, late)
    first, second = AfterLandmark(12), AfterLandmark(24)
    expected = {first: ((False, True), (True, True)),
                second: ((False, False), (False, True))}

    for question, intended in ((first, early), (second, late)):
        predictions = tuple(Request(opening, aim, question, c).predictions() for c in menu)
        check(predictions == expected[question], "landmark predictions from delivered cues")
        for order in (menu, tuple(reversed(menu))):
            picked = choose_retake(opening, aim, question, order)
            check(picked is not None and picked.partner_move == intended, "order or declaration")
        for error in (0, 1, 2):
            lean_answers, beat_answers = (
                {question.read(f + e) for e in range(-error, error + 1)}
                for f in (intended.lean_frame, intended.beat_frame))
            check(lean_answers.isdisjoint(beat_answers) == (error < 2), "frame error")
        print(f"After {question.mark}? Rival answers on early and late offers: {predictions}.")

    # Examine both constant choices. Also let Tom withhold or widen the menu.
    for fixed in menu:
        check(sum(choose_retake(opening, aim, q, (fixed,)) is not None
                  for q in (first, second)) == 1, "each fixed trial misses a question")
        check(choose_retake(opening, aim, TimingQuestion.FRAME, (fixed,)) is not None,
              "retaining the exact frame distinguishes both rivals on each trial")
    for q in (first, second):
        check(choose_retake(opening, aim, q, ()) is None, "Tom passed")
        check(choose_retake(opening, aim, q, (Cues(10, 26),)) is not None, "spanning offer")
    closed = opening + (replace(opening[-1], performer_words=None),)
    check(choose_retake(closed, aim, first, menu) is None, "Liv withdrew")

    # A scorer who receives a constant can agree with every observation and separate no rivals.
    question = AfterLandmark(99)
    for c in menu:
        request = Request(opening, aim, question, c)
        for frame in (c.lean_frame, c.beat_frame):
            take = Retake(request, frame, Decision.KEEP, "keep", None)
            check(take.matching_laws() == {"lean", "beat"}, "constant coarse report")
    check(choose_retake(opening, aim, question, menu) is None, "uninformative menu")

    # Invented entries. Retain the first record when the next question changes.
    request = choose_retake(opening, aim, second, menu)
    take = Retake(request, 26, Decision.REVISE, "The pause still felt sharp. Try the first pause.",
                  "I liked the longer silence.")
    check(take.matching_laws() == {"beat"}, "original yes at the second landmark")
    check(Request(opening, aim, first, late).predictions() == (True, True),
          "revised question applied to the old trial")
    next_request = choose_retake(opening, aim, first, menu)
    check(next_request.partner_move == early and take.request.question == second
          and take.decision is Decision.REVISE, "revision leaves prior take intact")
    print(f"Frame 26, after 24: beat fits. Liv: {take.performer_words} Tom: {take.partner_words}")
    print("After 12 on that same late take: both predict yes. New offer: lean 10, beat 14.")


if __name__ == "__main__":
    mark_task()
    port_task()
    twins_task()
    retake_task()
    landmark_task()
