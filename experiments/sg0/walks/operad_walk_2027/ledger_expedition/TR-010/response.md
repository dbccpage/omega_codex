{
  "assumptions": [
    "D is a fixed comparison domain, p a fixed report, and d a fixed demand; changing any of them changes the task.",
    "A witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y), retained with a typed non-reducible certificate if it is to count at a downstream port.",
    "The shared middle port is the only place where upstream admission and downstream refusal can be jointly witnessed.",
    "|curl|=0 is a finite-probe observation of zero recorded residual at that port, not by itself a universal negative.",
    "Unavailability of a witness and demonstrated absence of obstruction are distinct statuses.",
    "Two guards means an original witnessed obstruction is admitted upstream and independently refused downstream; one guard + accident means upstream suppresses or fails to retain the witness before downstream is exercised.",
    "The nearby spared case is one where the same original witnessed pair, unchanged d, and certificate reach the shared middle and are then refused downstream."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 2,
      "pred": {
        "O": 2,
        "M": 2,
        "Z": 1
      },
      "const": {
        "a": 0,
        "b": 1
      },
      "hold": [
        "O(a,b)",
        "not M(a,b)",
        "Z(a)"
      ],
      "fail": [
        "not (O(a,b) and not M(a,b) and Z(a))"
      ]
    }
  },
  "evidence": "Finite observation: only zero residual at tested shared-middle probes may be recorded. If the original pair x,y with p(x)=p(y), d(x)!=d(y) is absent from the retained record, no downstream refusal has been exercised on that pair. Mathematical inference attacked: '|curl|=0 therefore demonstrated absence or two guards' needs the unrecorded rule that every retained original obstruction forces nonzero residual; the two-point model O(a,b), not M(a,b), Z(a) refutes that implication, since an original obstruction exists while the witness is not retained and the tested probe still reports zero. Lost witness: M(a,b) false means the shared middle never carried the pair. Changed demand: narrowing d or weakening acceptance before the middle makes the failure vanish without solving the original D,p,d task. Hidden rule: classifying unavailability as demonstrated absence. Proposed action, not finite observation: require the machine-readable shared-middle tuple with unchanged d, witness=true, original_pair=true, certificate, and curl circuit, plus an actual downstream refusal on that tuple; otherwise classify the result as unresolved unavailability or one guard + accident. The signature is scoped to the fixed original D,p,d and tested probes, and spares the nearby case where a retained witnessed pair reaches the shared middle unchanged and is refused downstream; nonzero |curl| alone also does not trigger it."
  ,
  "kind": "counterexample",
  "next_attack": "What exact machine-readable tuple—x,y, typed certificate, d-value, witness=true, original_pair=true, and curl circuit—shows the same unchanged D,p,d pair passing upstream and being refused downstream, rather than merely recording |curl|=0 after the witness was dropped?",
  "statement": "On a fixed D,p,d, |curl|=0 at a shared middle port cannot certify two independent guards or demonstrated absence unless a retained witnessed original pair x,y with p(x)=p(y), d(x)!=d(y), unchanged demand, and a typed non-reducible certificate is shown to traverse the middle and be refused downstream; without that tuple, zero residual is observationally compatible with one guard plus an unrehearsed accident."
}