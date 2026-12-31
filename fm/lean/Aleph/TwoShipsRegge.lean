/-!
# The static response of linearized four-dimensional Regge gravity

Claim TS-C-08 of `atlas/ANA-200-SR-GR/paper.md`. Rust twin:
`atlas/ANA-200-SR-GR/code/rust/src/two_ships/regge.rs`.

Each unit hypercube is cut into 24 four-simplices, one for each order of the axes. The
corners of a simplex are `v₀ ⊂ v₁ ⊂ … ⊂ v₄`, written as bit masks with bit `0` for time.
An edge is a base corner and a direction, a nonzero mask. The unknowns are changes of
squared edge length about flat space. The second variation of `Σ A ε` is
`Σ_hinge ∂A ∂ε`, and every product `∂A ∂ε` here is a rational number with denominator
dividing `1536`. `coef` is that number times `1536`.

* `denominators_divide`: the scale `1536` clears every fraction.
* `vertex_moves_cost_nothing`: moving corners by any field changes no equation.
* `kernel_symmetric`: the coefficient of edge `c` in the equation of edge `r` equals the
  reverse one.
* `static_response_is_lattice_laplacian`: for any static field `φ`, the edge changes
  `(2|b|_space − 2 b_time) φ` give the lattice Laplacian of `−φ` in the time equation and
  `0` in the other fourteen.

The first and last hold for every field, so at every wave vector and with no small-spacing limit. The
triangulation, the Regge action and Schläfli's identity are supplied. Nothing here says
how gravity responds to a superposed source. AuthorityEffect: None.
-/

namespace Aleph.TwoShipsRegge

/-! ## Terms of a linear equation, collected by site -/

/-- Site code: `Σ (xᵢ + 1)·4ⁱ` for offsets `−1 ≤ xᵢ ≤ 2`. -/
abbrev Site := Nat
abbrev Terms := List (Site × Int)

def eval (f : Site → Int) : Terms → Int
  | [] => 0
  | t :: l => t.2 * f t.1 + eval f l
def insert (e : Site) (c : Int) : Terms → Terms
  | [] => [(e, c)]
  | t :: l => if t.1 = e then (e, t.2 + c) :: l else t :: insert e c l
def collect : Terms → Terms
  | [] => []
  | t :: l => insert t.1 t.2 (collect l)
def strip : Terms → Terms
  | [] => []
  | t :: l => if t.2 = 0 then strip l else t :: strip l

theorem eval_insert (f : Site → Int) (e : Site) (c : Int) (l : Terms) :
    eval f (insert e c l) = c * f e + eval f l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [insert]
    split
    · next h => simp only [eval, h, Int.add_mul]; omega
    · simp only [eval, ih]; omega
theorem eval_collect (f : Site → Int) (l : Terms) : eval f (collect l) = eval f l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [collect, eval_insert, eval, ih]
theorem eval_strip (f : Site → Int) (l : Terms) : eval f (strip l) = eval f l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [strip]
    split
    · next h => simp only [eval, h, ih, Int.zero_mul, Int.zero_add]
    · simp only [eval, ih]
theorem eval_of_collected (f : Site → Int) {l m : Terms} (h : strip (collect l) = m) :
    eval f l = eval f m := by rw [← h, eval_strip, eval_collect]

/-! ## One simplex

`s(vₐ, v_b) = b − a` for `a < b`, and `∇λᵢ·∇λⱼ` is tridiagonal, the same for every order
of the axes. -/

def gram (i j : Nat) : Int :=
  if i = j then (if i = 0 ∨ i = 4 then 1 else 2) else if i + 1 = j ∨ j + 1 = i then -1 else 0
/-- Twice the change of `∇λ_p·∇λ_q` per unit change of `s(v_k, v_l)`. -/
def dgram (k l p q : Nat) : Int := gram p k * gram q l + gram p l * gram q k
/-- Eight times the change of `∇λᵢ·∇λⱼ/(|∇λᵢ||∇λⱼ|)`, up to the common area factor. -/
def dangle (i j k l : Nat) : Int :=
  4 * dgram k l i j - gram i j * (dgram k l i i * (2 / gram i i) + dgram k l j j * (2 / gram j j))

/-- The hinge opposite `vᵢ, vⱼ`, in order. -/
def hinge (i j : Nat) : List Nat := [0, 1, 2, 3, 4].filter fun k => k != i && k != j
/-- Edges `(p, q)` of a hinge with sides `s₁, s₁ + s₂, s₂`: `16A² = 4 s₁ s₂`. With each edge
goes `∂(16A²)/∂s · 48/(16A²)`. -/
def hingeEdges (h : List Nat) : List (Nat × Nat × Int) :=
  match h with
  | [a, b, c] =>
    let s1 : Int := b - a
    let s2 : Int := c - b
    let u := 12 / (s1 * s2)
    [(a, b, 2 * (s2 + s2) * u), (a, c, 0), (b, c, 2 * (s1 + s1) * u)]
  | _ => []

def pairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- `(p, q, k, l, c)`: in the equation of edge `v_p v_q`, the change of `s(v_k, v_l)` has
coefficient `c/1536`. -/
def coef : List (Nat × Nat × Nat × Nat × Int) :=
  (pairs.flatMap fun ij => (hingeEdges (hinge ij.1 ij.2)).flatMap fun e =>
    pairs.map fun kl => (e.1, e.2.1, kl.1, kl.2, -(e.2.2 * dangle ij.1 ij.2 kl.1 kl.2))).filter
      fun t => decide (t.2.2.2.2 ≠ 0)

/-- The divisions in `dangle` and `hingeEdges` are exact. For the edge that spans a hinge
`∂(16A²)/∂s = 2(s₁ + s₂ − (s₁ + s₂)) = 0`. -/
theorem denominators_divide :
    (∀ i ∈ [0, 1, 2, 3, 4], 2 % gram i i = 0) ∧
    ∀ ij ∈ pairs, ∀ a b c, hinge ij.1 ij.2 = [a, b, c] →
      (12 : Int) % (((b : Int) - a) * ((c : Int) - b)) = 0 := by
  constructor
  · decide
  · intro ij h
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      intro a b c e <;> cases e <;> decide

/-! ## The lattice -/

/-- The 24 orders of the axes, as corner masks. -/
def simplices : List (List Nat) :=
  let ax := [1, 2, 4, 8]
  ax.flatMap fun a => (ax.filter (· != a)).flatMap fun b =>
    (ax.filter fun x => x != a && x != b).map fun c => [0, a, a + b, a + b + c, 15]
/-- Mask to site offset. -/
def spread (m : Nat) : Nat := m % 2 + 4 * (m / 2 % 2) + 16 * (m / 4 % 2) + 64 * (m / 8 % 2)
def origin : Site := 85

/-- Terms of the equation of direction `r` at the origin: `(direction, site, coefficient)`. -/
def equation (r : Nat) : List (Nat × Site × Int) :=
  simplices.flatMap fun v =>
    let at' := fun n => v.getD n 0
    (coef.filter fun t => at' t.2.1 - at' t.1 == r).map fun t =>
      (at' t.2.2.2.1 - at' t.2.2.1, origin + spread (at' t.2.2.1) - spread (at' t.1), t.2.2.2.2)

/-- Put edge changes `x b` (a list of shifted multiples of one field) into the equation. -/
def substitute (x : Nat → Terms) (r : Nat) : Terms :=
  (equation r).flatMap fun t => (x t.1).map fun y => (t.2.1 + y.1, t.2.2 * y.2)

def directions : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def bit (m i : Nat) : Nat := m / 2 ^ i % 2

/-- Moving corners by `ξ` along axis `i` changes `s_b` by `2 b_i (ξ(x+b) − ξ(x))`. -/
def vertexMove (i b : Nat) : Terms := if bit b i = 1 then [(spread b, 2), (0, -2)] else []
/-- `(2|b|_space − 2 b_time) φ(x)`. -/
def weakField (b : Nat) : Terms :=
  [(0, 2 * ((bit b 1 + bit b 2 + bit b 3 : Nat) : Int) - 2 * ((bit b 0 : Nat) : Int))]
/-- Forget the time coordinate of a site: the static sector. -/
def static (l : Terms) : Terms := l.map fun t => (t.1 - t.1 % 4 + 1, t.2)

theorem vertex_moves_collect :
    ∀ i ∈ [0, 1, 2, 3], ∀ r ∈ directions, strip (collect (substitute (vertexMove i) r)) = [] := by
  decide +kernel

theorem vertex_moves_cost_nothing (i r : Nat) (hi : i ∈ [0, 1, 2, 3]) (hr : r ∈ directions)
    (field : Site → Int) : eval field (substitute (vertexMove i) r) = 0 :=
  eval_of_collected field (vertex_moves_collect i hi r hr)

theorem static_response_collects : ∀ r ∈ directions,
    strip (collect (static (substitute weakField r))) =
      if r = 1 then [(85, 9216), (69, -1536), (81, -1536), (101, -1536), (21, -1536),
        (89, -1536), (149, -1536)] else [] := by decide +kernel

/-- `H δs = −Δφ` in the time equation (`r = 1`) and `0` elsewhere, times `1536`. Sites
`85 ± 4, 85 ± 16, 85 ± 64` are the six spatial neighbours of `85`. -/
theorem static_response_is_lattice_laplacian (r : Nat) (hr : r ∈ directions)
    (field : Site → Int) : eval field (static (substitute weakField r)) =
      if r = 1 then 1536 * (6 * field 85 - (field (85 + 4) + field (85 - 4) + field (85 + 16) +
        field (85 - 16) + field (85 + 64) + field (85 - 64))) else 0 := by
  rw [eval_of_collected field (static_response_collects r hr)]
  split
  · simp only [eval, Nat.reduceAdd, Nat.reduceSub]; omega
  · rfl

/-- Entry `(r, c)` of the kernel. -/
def entry (r c : Nat) : Terms := (equation r).filterMap fun t =>
  if t.1 = c then some (t.2.1, t.2.2) else none
/-- The kernel is symmetric: action and reaction between any two edges agree. -/
theorem kernel_symmetric : ∀ r ∈ directions, ∀ c ∈ directions,
    strip (collect (entry r c ++ (entry c r).map fun t => (170 - t.1, -t.2))) = [] := by
  decide +kernel

/-- Control: one changed coefficient breaks the static identity. -/
theorem changed_entry_is_caught :
    strip (collect ((85, 1) :: static (substitute weakField 2))) ≠ [] := by decide +kernel

end Aleph.TwoShipsRegge
