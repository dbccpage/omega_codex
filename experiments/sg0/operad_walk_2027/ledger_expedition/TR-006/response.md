{
  "assumptions": [
    "D is the fixed comparison domain",
    "p is the report map on D",
    "d is the demand map on D",
    "a witnessed obstruction is a pair x,y with p(x)=p(y) and d(x)!=d(y)",
    "middle mismatch means failure of agreement/preservation at the shared middle port",
    "report refinement may both build and repair and may change p unless D,d and original-pair tracking are held fixed",
    "witness status records whether a specific original-D pair remains present",
    "original-pair flag records that x,y from the original D are still distinguished",
    "|curl| is only a scalar residual unless accompanied by a typed circuit witness",
    "demonstrated absence of obstruction differs from unavailability of a witness"
  ],
  "check": null,
  "evidence": "Finite observation: the earlier finite rewrite/compose checks establish only that a supplied table can pass shared-middle name agreement while erasing the original pair; no finite |curl| table shows species independence. Mathematical inference: non-reducibility of curl to middle mismatch requires on the original D a retained observed witness x,y with p(x)=p(y), d(x)!=d(y), a nonzero curl certificate, and preservation under every admissible refinement of p that preserves d. A norm |curl| cannot supply that: it can become zero by changing p, weakening d, deleting the pair, or losing witness status, hence it records unavailability rather than demonstrated absence. Proposed action: classify curl as a scalar residual/alert on middle-port compatibility unless the typed certificate exists. Strongest falsifier: exhibit an original-D witnessed pair whose nonzero |curl| persists under all admissible p-refinements preserving d and whose residue cannot be expressed as failure of shared-middle agreement; that would force a second species. If instead |curl| vanishes only after the pair or witness status is lost, the rival classification fails.",
  "kind": "repair",
  "next_attack": "For fixed original D,p,d, what exact recorded tuple at the shared middle port—d, witness status, original-pair flag, and curl circuit—must make |curl|=0 certify demonstrated absence rather than merely no surviving probe, and what recorded values on x,y would make nonzero |curl| a second species rather than a reset of middle mismatch?",
  "statement": "On a fixed comparison domain D with report p and demand d, |curl| is not a second obstruction species: it is a scalar residual attached to middle-port compatibility; absent a retained witnessed pair x,y on original D with p(x)=p(y), d(x)!=d(y) and a non-reducible typed certificate, nonzero |curl| is unresolved middle mismatch and zero |curl| is at most unavailability of a witness at the tested probes, not demonstrated absence."
}