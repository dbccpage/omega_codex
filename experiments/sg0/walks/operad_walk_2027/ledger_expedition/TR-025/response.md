{
  "assumptions": [
    "Fix the stated comparison domain D with report p and demand d; a witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)≠d(y).",
    "Unavailability of a witness and demonstrated absence of obstruction are distinct statuses; removing a case, changing the demand, or weakening acceptance can erase a failure without solving the original task.",
    "Exhausted is admitted only as a certificate-bearing non-obstruction under fixed X,p,d; budget requires a monoidal carrier or refined/enriched colour grade with a rejection certificate; coherence requires a typed shared-middle receipt.",
    "A DEF-OP-01 refusal is invalid unless backed by a witnessed obstruction on a domain containing DEF-OP-01 and the nearby case to spare, or by an explicit p-refinement separating them."
  ],
  "check": {
    "kind": "compose",
    "payload": {
      "before": {"x": "R", "y": "R"},
      "middle": {"m": "R"},
      "after": {"z": "R"},
      "first": {"x": "m", "y": "m"},
      "second": {"m": "z"}
    }
  },
  "evidence": "Finite observation: the compose payload passes name-and-readout agreement for x,y→m→z when p(x)=p(y)='R', yet it contains no d, witness-status, or original-pair field. Mathematical inference: a checker that sees only strings cannot distinguish d(x)=d(y) from d(x)≠d(y); readout preservation is therefore not witness preservation, and a zero count or |curl|=0 is at most witness unavailability unless exhaustive coverage or a non-reducible certificate is recorded. Proposed action: refuse 'otherwise build structure' and any unification, budget, or associator action until one common (X,p,d) and the typed tuples are supplied. Workflow recheck: (1) enriched grades/cost-lifecycle remains an unverified obligation because no monoidal V or colour-grade typing is recorded; (2) the budget two-dispatch table rules out guard-only and ordinary-colour-only placement but supplies neither budget monoid nor rejection certificate; (3) the associator/coherence compose pass shows only string-preserving collapse of x,y into a shared middle, hence a lost witness rather than coherence. Decision log: retain only conditional admission rules—retain witness status, distinguish unavailable from certified absence, and require typed enriched/shared-middle receipts; classify every vanished failure caused by changed d, removed case, or weakened acceptance as invalid; refuse unqualified unification. Strongest rival account: these are one schema-extension obligation on fixed (D,p,d), not three independent primitive rules; without that extension the three workflows establish only finite observations about readout strings.",
  "kind": "repair",
  "next_attack": "For one fixed (D,p,d) and a retained pair x,y with p(x)=p(y) and d(x)≠d(y), what exact machine-readable shared-middle tuple—d-value, witness status, original-pair flag, and exhaustive/non-reducible or monoidal rejection certificate—is read at z, and which field of the current five-field compose/rewrite payload can carry that tuple without losing it?",
  "statement": "Repair: the only surviving synthesis is a conditional typed-admission spec, not a unification theorem: on one fixed (D,p,d), no readout-name pass, |curl|=0 observation, budget placement, or associator check may be promoted to demonstrated absence or to 'build structure' unless the same record retains x,y with d(x)≠d(y), witness status, original-pair flag, and an exhaustive/non-reducible or monoidal rejection certificate; any failure vanishing through removed cases, changed d, or weakened acceptance is invalid, and the three workflows remain unverified until a common (X,p,d) and those tuples are recorded."
}