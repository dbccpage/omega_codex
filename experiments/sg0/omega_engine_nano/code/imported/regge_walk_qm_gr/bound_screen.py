"""Matched bound inscription screen. One execution, five fresh calls, $0.02 cap."""
import hashlib
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

CODE = Path(__file__).resolve().parent
from . import screen

DICTIONARY = ("Bindings: PR23 means the equal-spin Ponzano-Regge 2-3 identity; "
              "J2 means ordinary spin j=2; WT means compute W(x)={j j x;j j j} "
              "and the signed summands T(x) of that identity for x=0 through 2j, "
              "plus W(j)^2 and the sum of T(x). The named inscription denotes the same bindings. "
              "In a single tag read PR23 J2 WT as consecutive tokens. "
              "The order and angle brackets group tokens and do not change their meanings. "
              "No other operation token is bound.\n")
TEMPLATE = ("Return JSON only. If every operation is bound, return "
            "[[W0,...,W4],[T0,...,T4],W2_squared,sum_T], with every number "
            "a quoted exact integer or fraction p/q. If an operation is unbound, "
            "return exactly {\"status\":\"unbound_operation\",\"token\":\"TOKEN\"} "
            "with TOKEN replaced by the unbound operation. Do not guess its meaning.\n")
INSCRIPTIONS = {
    'named': 'equal-spin Ponzano-Regge 2-3 identity; spin j=2; W and signed-summand readouts',
    'g1': '<PR23J2WT>',
    'g2': '<<PR23><J2><WT>>',
    'g3': '<<PR23><<J2><WT>>>',
    'scrambled': '<<XQZ><J2><WT>>',
}
for key in ('g1', 'g2', 'g3', 'scrambled'):
    assert set(INSCRIPTIONS[key]) <= set('0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ<>')

def message(level):
    return DICTIONARY + TEMPLATE + 'Inscription: ' + INSCRIPTIONS[level]

def main():
    for f,h in {'walk2.py':'39cf545663a5a35dfce2b4edeb8b68e76ba83b6c557f6a65f644cd9286dc44c1','PonzanoRegge.py':'f536c71b46e13005216674a9010c088d51ac0ac7edeb48be8aabda9b1fa2f369'}.items():
        if hashlib.sha256((CODE / f).read_bytes()).hexdigest() != h:
            raise SystemExit('frozen baseline changed')
    if not os.getenv('OPENROUTER_API_KEY'):
        raise SystemExit('missing key')
    # Provider cap $0.10/million output, $0.03/million input; reserve $0.004 per call.
    assert len(INSCRIPTIONS) * 0.004 <= 0.02
    assert all(len(message(k).encode()) < 900 for k in INSCRIPTIONS)
    screen.ROOT = Path('bound_screen')
    screen.ROOT.mkdir(exist_ok=True)
    if list(screen.ROOT.iterdir()):
        raise SystemExit('screen already attempted')
    screen.inscription = lambda level, j: message(level)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(screen.call, [(k, 2, 1) for k in INSCRIPTIONS]))

if __name__ == '__main__':
    main()
