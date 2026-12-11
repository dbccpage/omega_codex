/-!
# Aleph.«1.2.0.0.44.RulerTransport»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/RulerTransport.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.44.RulerTransport` is a filing address.
-/

/-!
# A ruler that varies, or only a coordinate change (Milestone 7.4)

PR #293 found at `p = 5` step costs that are not in the translation-invariant quadratic family
and still keep mass. Before reading anything there as curvature, the plan asks for transport
data, a readout invariant under the permitted presentation changes, and a proof of how it
behaves under them. This module gives the integer identities; the census over `Z/p` is in Rust.

## Terms

* A step cost `c x u` from site `x` to site `u` (integer valued; read mod `p` for a kernel
  `z^{c x u}`).
* **Permitted presentation changes** (`ruler_presentation_terms`, OWE-10707): relabelling the
  sites by one map `σ` on both ends of the step, onsite terms `f x` and `h u` added on each end,
  and a constant. That these, and only these, are the changes that leave the dynamics "the same"
  is the term.
* **Plaquette readout** `plaq c x y u v = c x u − c x v − c y u + c y v`: the mixed second
  difference of the cost over two sources and two targets. It is the loop readout here.

## Results

* `plaq_onsite`: the readout does not see onsite terms or a constant.
* `plaq_relabel`: under a relabelling by `σ` on both ends, the readout is carried along:
  the readout of the relabelled cost at `(x, y, u, v)` is the old readout at `(σx, σy, σu, σv)`.
* `plaq_bilinear`: for `c x u = k φ(x) ψ(u)` the readout is `k (φx − φy)(ψu − ψv)`. Here the
  source coordinate `φ` and target coordinate `ψ` may differ: the map `T = ψ ∘ φ⁻¹` between
  them is the transport data.
* `plaq_quadratic`: the translation-invariant quadratic `a (u − x)² + b (u − x) + e` has readout
  `−2a (x − y)(u − v)`: bilinear with `φ = ψ` (transport `T = 1`).
* `z3_all_affine`, `z5_witness_not_affine`: every permutation of `Z/3` is affine, and the
  PR #293 witness `s = (0, 2, 1, 3, 4)` on `Z/5` is not.

Rust (`code/rust/checks/checks_g02/src/ruler_transport.rs`) shows that the class of `T` in the
double cosets `Aff(p) \ Sym(p) / Aff(p)` is unchanged by every permitted change, recovers it from
the readout alone, and counts the classes: 1 for `p = 3`, 2 for `p = 5`, 7 for `p = 7`. The trivial
class holds the relabelled quadratics, so "only a coordinate change" is the trivial class and a
varying ruler is any other. At `p = 5` every one of the 144 dephased mass-keeping tables of PR #293
is bilinear, so its transport is defined: 24 lie in the trivial class and 120 in the other. The 480
self-composing representatives of PR #293's census all lie in the trivial class: on that census,
self-composition at `p = 5` admits only transported relabellings and onsite terms.

Layer: formal identities on integer tables; no physical reading. Not claimed: that a nontrivial
class is a gravitational field, a curvature, or a metric; readouts over several steps (OWE-10708).
Core Lean only; no imports.
-/

namespace WitnessedDifference.RulerTransport

/-- Mixed second difference of a step cost over sources `x, y` and targets `u, v`. -/
def plaq (c : Int → Int → Int) (x y u v : Int) : Int := c x u - c x v - c y u + c y v

theorem plaq_onsite (c : Int → Int → Int) (f h : Int → Int) (e x y u v : Int) :
    plaq (fun a b => c a b + f a + h b + e) x y u v = plaq c x y u v := by
  simp only [plaq]; omega

theorem plaq_relabel (c : Int → Int → Int) (σ : Int → Int) (x y u v : Int) :
    plaq (fun a b => c (σ a) (σ b)) x y u v = plaq c (σ x) (σ y) (σ u) (σ v) := rfl

theorem plaq_bilinear (k : Int) (φ ψ : Int → Int) (x y u v : Int) :
    plaq (fun a b => k * φ a * ψ b) x y u v = k * (φ x - φ y) * (ψ u - ψ v) := by
  unfold plaq
  simp only [Int.mul_sub, Int.sub_mul]
  omega

theorem plaq_quadratic (a b e x y u v : Int) :
    plaq (fun s t => a * ((t - s) * (t - s)) + b * (t - s) + e) x y u v
      = -2 * a * ((x - y) * (u - v)) := by
  unfold plaq
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm u x,
    Int.mul_comm v x, Int.mul_comm u y, Int.mul_comm v y]
  simp only [Int.mul_assoc]
  omega

/-- A permutation of `Z/p`, given by its table. -/
def isAffine (p : Nat) (s : List Nat) : Bool :=
  (List.range p).any fun a => (List.range p).any fun b =>
    a % p ≠ 0 && (List.range p).all fun x => s.getD x 0 == (a * x + b) % p

/-- All six permutations of `Z/3`. -/
def z3Perms : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem z3_all_affine : z3Perms.all (isAffine 3) = true := by decide

/-- The site permutation of the PR #293 witness `K = z^{x s(y)}` at `p = 5`. -/
def z5Witness : List Nat := [0, 2, 1, 3, 4]

theorem z5_witness_not_affine : isAffine 5 z5Witness = false := by decide

end WitnessedDifference.RulerTransport
