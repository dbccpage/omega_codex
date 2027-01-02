{
  "assumptions": [
    "R1 consumes a Move M, immutable demand d, fixed finite X and B, report p, and a witnessed obstruction w=(x,y) with p(x)=p(y) and d(x)≠d(y); its advertised output is only a refinement p' separating w and a status removed_witness.",
    "R2 may build f:B→C only after status proved_absent for every pair in X under fixed B, together with an explicit σ:B\\range(p)→C.",
    "proved_absent means the global condition ∀x,y∈X (p(x)=p(y) ⇒ d(x)=d(y)) under the unchanged demand d and fixed B; it is not the absence of a currently recorded witness.",
    "removed_witness records an action on one pair, not a certificate of the global universal condition; unavailability of w and demonstrated absence of every obstruction are different statuses.",
    "The proposed check uses a 7-point untyped finite model to encode four X-points, three B-values, report fibers P, demand differences D, and one removed pair R."
  ],
  "check": {
    "kind": "fin",
    "payload": {
      "n": 7,
      "pred": {
        "X": [0, 1, 2, 3],
        "B": [4, 5, 6]
      },
      "rel": {
        "P": [[0, 4], [1, 4], [2, 5], [3, 5]],
        "D": [[0, 1], [2, 3]],
        "R": [[0, 1]]
      },
      "hold": [
        "ex x. ex y. ex b. R(x,y) and P(x,b) and P(y,b) and D(x,y)",
        "ex x. ex y. ex b. P(x,b) and P(y,b) and D(x,y) and not R(x,y)",
        "ex b. B(b) and not ex x. (X(x) and P(x,b))"
      ],
      "fail": [
        "all x. all y. all b. (P(x,b) and P(y,b) and D(x,y)) -> R(x,y)"
      ]
    }
  },
  "evidence": "Finite observation: on X={0,1,2,3} and B={4,5,6}, P gives fibers {0,1}→4 and {2,3}→5; D holds of (0,1) and (2,3); R records only w=(0,1) as removed. B-value 6 has no preimage, so range(P)≠B. Thus R1's visible result is exactly one removed_witness while a second witnessed obstruction (2,3) remains; the finite check's fail formula says 'every obstruction is in R' and is false. Mathematical inference: existence of one removed witness never entails the universal proved_absent condition over all pairs. In this model proved_absent is outright contradicted by (2,3), not merely unobserved. Action: invoking R2 on 'otherwise' after R1 would either build without proved_absent, silently reinterpret 'otherwise' as 'no witness currently on the table', or add an unstated exhaustion/checking rule. Even after absence were proved, 6∈B\\range(p) shows R2 still needs the extra datum σ; neither removed_witness nor p alone carries it. This is the strongest falsifier because no demand change or report-domain shrinkage is used: d and B stay fixed, one witness is removed, another witness survives, and a missing-image value remains. The second meaning of 'otherwise' therefore hides a third primitive: a global absence certificate (or exhaustive search) plus a typed σ. Calling R1/R2 a two-rule exhaustive basis loses witness (2,3), conflates statuses, and adds a hidden decision rule.",
  "kind": "counterexample",
  "next_attack": "Which primitive carries, as one typed object, both (a) the global certificate that no pair x,y∈X under the fixed B and d remains obstructed and (b) the map σ:B\\range(p)→C, while keeping removed_witness distinct from proved_absent, so that R2 cannot fire after a lone removed witness?",
  "statement": "R1 and R2 as stated are not an exhaustive two-primitive basis for 'remove obstruction; otherwise build': removed_witness is not equivalent to proved_absent, and a total factor under R2 additionally requires a σ carrying missing B-values; in a fixed-X/B profile one removal can leave a surviving obstruction, so firing R2 on the second 'otherwise' either changes the obligation or imports an unstated exhaustion/absence primitive."
}