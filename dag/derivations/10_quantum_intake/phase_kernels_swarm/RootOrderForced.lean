/-!
# Which root order is forced (scratch, core only)

Kernel `K(x,y) = z^(c(y-x))` on `Z/N`, `z` of exact order `M`, `c : Z/N -> Z/M`,
normalised `c 0 = 0` (a global phase removed).
Mass keeping `K K^dagger = N I` is: for every shift `d != 0`, the sum
`sum_x z^(c(x+d) - c(x))` is zero. Read this in the characteristic-zero cyclotomic
ring `Z[zeta_M]`, with `z = zeta_M` and conjugation `z* = z^(-1)`. An integer-count
sum `sum_j n_j z^j` is zero iff its count polynomial is divisible by `Phi_M`, the
minimal polynomial of `z`. Exact order alone in an arbitrary ring does not give
this converse (see the finite-field counterexample in `place_cost_p5.rs`).
Everything below is integer polynomial arithmetic; the cyclotomic interpretation
is stated here and is not formalised by these finite computation theorems.
Self-composition: `K K = lam K'` with `K'` again a shift-invariant phase kernel,
i.e. `S(0) != 0` and each `S(d) = z^j S(0)` for some `j`, where
`S(d) = sum_k z^(c k + c (d-k))`.
-/

namespace RootOrderForced

abbrev Poly := List Int

def padTo (n : Nat) (a : Poly) : Poly := a ++ List.replicate (n - a.length) 0

def sub (a b : Poly) : Poly :=
  let n := max a.length b.length
  List.zipWith (· - ·) (padTo n a) (padTo n b)

def shiftScale (k : Nat) (c : Int) (b : Poly) : Poly :=
  List.replicate k 0 ++ b.map (c * ·)

def trim (a : Poly) : Poly := (a.reverse.dropWhile (· == 0)).reverse

/-- Remainder and quotient of `a` by monic `b`, fuel `f`. -/
def divMono : Nat → Poly → Poly → Poly × Poly
  | 0, a, _ => ([], a)
  | f+1, a, b =>
    let a := trim a
    if a.length < b.length then ([], a) else
    let k := a.length - b.length
    let c := a.getLast?.getD 0
    let (q, r) := divMono f (sub a (shiftScale k c b)) b
    (sub q (shiftScale k (-c) [1]), r)

def quo (a b : Poly) : Poly := trim (divMono (a.length + 1) a b).1
def rem (a b : Poly) : Poly := trim (divMono (a.length + 1) a b).2

/-- `x^m - 1`. -/
def xm1 (m : Nat) : Poly := (-1) :: (List.replicate (m - 1) 0 ++ [1])

/-- Table of cyclotomic polynomials `Phi_1 .. Phi_n` (index `d-1`). -/
def phiTable : Nat → List Poly
  | 0 => []
  | n+1 =>
    let t := phiTable n
    let m := n + 1
    let p := (List.range n).foldl (fun acc i =>
      if m % (i+1) == 0 then quo acc (t.getD i [1]) else acc) (xm1 m)
    t ++ [p]

def phi (m : Nat) : Poly := (phiTable m).getD (m - 1) [1]

def vanishes (ph : Poly) (n : Poly) : Bool := (rem n ph).isEmpty

/-- Count vector of exponents mod `M`. -/
def counts (M : Nat) (es : List Nat) : Poly :=
  (List.range M).map (fun j => ((es.filter (· % M == j)).length : Int))

/-- The cost function with index `t`: `c 0 = 0`, digits of `t` base `M`. -/
def cost (N M t : Nat) : List Nat :=
  0 :: (List.range (N - 1)).map (fun i => t / M ^ i % M)

def at' (c : List Nat) (N x : Nat) : Nat := c.getD (x % N) 0

def massKeep (N M : Nat) (ph : Poly) (c : List Nat) : Bool :=
  (List.range (N - 1)).all fun d0 =>
    let d := d0 + 1
    vanishes ph (counts M ((List.range N).map fun x => at' c N (x + d) + M - at' c N x))

def rot (M j : Nat) (a : Poly) : Poly :=
  (List.range M).map fun e => a.getD ((e + M - j) % M) 0

def selfCompose (N M : Nat) (ph : Poly) (c : List Nat) : Bool :=
  let S := fun d => counts M ((List.range N).map fun k => at' c N k + at' c N (d + N - k))
  let s0 := S 0
  !(vanishes ph s0) &&
  (List.range (N - 1)).all fun d0 =>
    (List.range M).any fun j => vanishes ph (sub (S (d0 + 1)) (rot M j s0))

/-- All normalised phases lie in the order-`k` subgroup (`M/k` divides every cost). -/
def inOrder (k M : Nat) (c : List Nat) : Bool :=
  M % k == 0 && c.all (fun v => v % (M / k) == 0)

/-- One pass: (mass keeping, mass keeping and self-composing,
mass keeping with some phase outside the order-`k` subgroup). -/
def census (N M k : Nat) : Nat × Nat × Nat :=
  let ph := phi M
  (List.range (M ^ (N - 1))).foldl (fun acc t =>
    let c := cost N M t
    if massKeep N M ph c then
      (acc.1 + 1, (if selfCompose N M ph c then acc.2.1 + 1 else acc.2.1),
        (if inOrder k M c then acc.2.2 else acc.2.2 + 1))
    else acc) (0, 0, 0)

/-- Sanity: `Phi_12 = x^4 - x^2 + 1`, `Phi_8 = x^4 + 1`, `Phi_6 = x^2 - x + 1`. -/
theorem phi_checks :
    phi 12 = [1, 0, -1, 0, 1] ∧ phi 8 = [1, 0, 0, 0, 1] ∧ phi 6 = [1, -1, 1] := by
  decide +kernel

/-- Two sites, `M = 1..16`: a mass-keeping kernel exists iff `4 ∣ M`; there are two,
both inside the order-4 subgroup (so `c 1 = M/4` or `3M/4`: the phase `±i`), and
neither squares to a phase kernel (`K K` has zero diagonal). -/
theorem two_sites_force_quarter_turn :
    (List.range 16).all (fun i =>
      census 2 (i+1) 4 == (if (i+1) % 4 == 0 then (2, 0, 0) else (0, 0, 0))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Three sites, `M = 1..12`: mass keeping iff `3 ∣ M`; always 6 kernels, all
self-composing, none using a phase outside order 3. -/
theorem three_sites_force_order_three :
    (List.range 12).all (fun i =>
      census 3 (i+1) 3 == (if (i+1) % 3 == 0 then (6, 6, 0) else (0, 0, 0))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Five sites, `M = 1..6` (`M = 6` is the order where 5 roots CAN sum to zero,
`5 = 2 + 3`, and still no kernel survives): only `M = 5`, 20 kernels, all
self-composing, all inside order 5. -/
theorem five_sites_force_order_five :
    (List.range 6).all (fun i =>
      census 5 (i+1) 5 == (if i + 1 == 5 then (20, 20, 0) else (0, 0, 0))) = true := by
  decide +kernel

/-- `M = 6`: five sixth roots of unity can sum to zero (`1 + z^3` and
`1 + z^2 + z^4`), so the rival is not killed by counting alone. -/
theorem five_sixth_roots_can_vanish :
    vanishes (phi 6) (counts 6 [0, 3, 0, 2, 4]) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Four sites, `M = 1..8`: mass keeping exists at every even `M` (already `M = 2`,
the real kernel `circ(1,1,1,-1)`), but no mass-keeping kernel self-composes. -/
theorem four_sites_no_self_composition :
    (List.range 8).map (fun i => (census 4 (i+1) 8).1) = [0, 4, 0, 8, 0, 12, 0, 16] ∧
    (List.range 8).all (fun i => (census 4 (i+1) 8).2.1 == 0) = true := by
  decide +kernel

theorem four_sites_real_rival :
    massKeep 4 2 (phi 2) [0, 0, 0, 1] = true ∧ selfCompose 4 2 (phi 2) [0, 0, 0, 1] = false := by
  decide +kernel

end RootOrderForced

#print axioms RootOrderForced.phi_checks
#print axioms RootOrderForced.two_sites_force_quarter_turn
#print axioms RootOrderForced.three_sites_force_order_three
#print axioms RootOrderForced.five_sites_force_order_five
#print axioms RootOrderForced.five_sixth_roots_can_vanish
#print axioms RootOrderForced.four_sites_no_self_composition
#print axioms RootOrderForced.four_sites_real_rival
