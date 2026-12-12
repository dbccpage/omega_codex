import Aleph.«0.6.0.0.0.IntegerInterval»

/-!
# Integer brackets on a supplied radial mesh

The inputs are host natural and integer parameters, a positive scale in the concrete
example, a mesh and a finite square-root iteration budget. The checked bracket is an
integer evaluation for the specified parameters and mesh. Physical interpretation assumes
the supplied velocity and time relations used here.
-/

namespace Aleph.RadialMesh

open Aleph.IntegerInterval (checkVacuumStep VacuumVerdict)

/-- Cleared-denominator exterior Schwarzschild rate (compare
`Reasoning.EncounterClocks.elapsedFits`): outside horizon `rs < r` and subluminal
`p < q` (`|v|/c = p/q`), `dtau² · r · q² = dt² · (r − rs) · (q² − p²)`. -/
def schwarzschildVelFits (rs r p q dt dtau : Nat) : Bool :=
  (0 < rs) && (rs < r) && (p < q) &&
    (dtau * dtau * r * (q * q) == dt * dt * (r - rs) * (q * q - p * p))

def stepSqrt (n half : Nat) : Nat :=
  let s := 2 * half
  cond (Nat.ble ((s + 1) * (s + 1)) n) (s + 1) s

/-- Constructive base-4 integer floor square root (`O(log n)` steps, zero
`Classical.choice`). -/
def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => cond (Nat.beq n 0) 0 (stepSqrt n (isqrtAux k (n / 4)))

/-- Intermediate radial mesh node `ρ_k` with certified unit-ULP lower and upper
integer rate numerators `(rateLo, rateHi)` at scale `M`. -/
structure MeshNode where
  rho : Nat
  rateLo : Nat
  rateHi : Nat
  deriving DecidableEq, Repr

def buildNode (fuel rs p q M r : Nat) : MeshNode :=
  let num := M * M * (r - rs) * (q * q - p * p)
  let den := r * (q * q)
  let a := isqrtAux fuel (num / den)
  let b := cond (Nat.beq (a * a * den) num) a (a + 1)
  ⟨r, a, b⟩

def ChainRhoLt : List MeshNode → Prop
  | u :: v :: rest => u.rho < v.rho ∧ ChainRhoLt (v :: rest)
  | _ => True

/-- Lower and upper piecewise-monotone radial quadrature sums scaled by `p · M`
(for radial transit rate `dr / dt = p / q`, so `p · dt_k = q · (ρ_{k+1} − ρ_k)`). -/
def meshScaledLo (q : Nat) : List MeshNode → Nat
  | u :: v :: rest => q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: rest)
  | _ => 0

def meshScaledHi (q : Nat) : List MeshNode → Nat
  | u :: v :: rest => q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: rest)
  | _ => 0

def meshTicksLo (p q M : Nat) (ns : List MeshNode) : Nat :=
  meshScaledLo q ns / (p * M)

def meshTicksHi (p q M : Nat) (ns : List MeshNode) : Nat :=
  (meshScaledHi q ns + p * M - 1) / (p * M)

def lastNode (u : MeshNode) : List MeshNode → MeshNode
  | [] => u
  | v :: rest => lastNode v rest

def buildArithmeticMesh (fuel rs p q M rhoStart dr : Nat) : Nat → List MeshNode
  | 0 => [buildNode fuel rs p q M rhoStart]
  | k + 1 =>
    buildNode fuel rs p q M rhoStart ::
      buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr k

theorem buildArithmeticMesh_nonempty (fuel rs p q M rhoStart dr : Nat) :
    ∀ (k : Nat), ∃ rest,
      buildArithmeticMesh fuel rs p q M rhoStart dr k =
        buildNode fuel rs p q M rhoStart :: rest ∧
      lastNode (buildNode fuel rs p q M rhoStart) rest =
        buildNode fuel rs p q M (rhoStart + k * dr)
  | 0 => ⟨[], rfl, by simp [lastNode]⟩
  | k + 1 => by
    obtain ⟨rest', heq, hlast⟩ :=
      buildArithmeticMesh_nonempty fuel rs p q M (rhoStart + dr) dr k
    refine ⟨buildNode fuel rs p q M (rhoStart + dr) :: rest', ?_, ?_⟩
    · simp only [buildArithmeticMesh, heq]
    · simp only [lastNode]
      rw [hlast]
      have hr : (rhoStart + dr) + k * dr = rhoStart + (k + 1) * dr := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hr]

def meshJoin : List MeshNode → List MeshNode → List MeshNode
  | [], ys => ys
  | u :: rest, ys =>
    match rest with
    | [] => ys
    | _ :: _ => u :: meshJoin rest ys

/-- Compositional additivity of the lower and upper radial quadrature sums when
joining two contiguous meshes at a shared boundary node. -/
theorem meshScaled_join (q : Nat) (u : MeshNode) (aRest : List MeshNode)
    (bHead : MeshNode) (bRest : List MeshNode) :
    lastNode u aRest = bHead →
      meshScaledLo q (meshJoin (u :: aRest) (bHead :: bRest)) =
        meshScaledLo q (u :: aRest) + meshScaledLo q (bHead :: bRest) ∧
      meshScaledHi q (meshJoin (u :: aRest) (bHead :: bRest)) =
        meshScaledHi q (u :: aRest) + meshScaledHi q (bHead :: bRest) := by
  induction aRest generalizing u with
  | nil =>
    intro hlast
    change u = bHead at hlast
    subst hlast
    exact ⟨(Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
  | cons v tail ih =>
    intro hlast
    cases tail with
    | nil =>
      change v = bHead at hlast
      subst hlast
      show q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: bRest) =
          (q * (v.rho - u.rho) * u.rateLo + 0) + meshScaledLo q (v :: bRest) ∧
        q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: bRest) =
          (q * (v.rho - u.rho) * v.rateHi + 0) + meshScaledHi q (v :: bRest)
      rw [Nat.add_zero, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    | cons w tail' =>
      obtain ⟨ih_lo, ih_hi⟩ := ih v hlast
      show q * (v.rho - u.rho) * u.rateLo +
            meshScaledLo q (meshJoin (v :: w :: tail') (bHead :: bRest)) =
          (q * (v.rho - u.rho) * u.rateLo + meshScaledLo q (v :: w :: tail')) +
            meshScaledLo q (bHead :: bRest) ∧
        q * (v.rho - u.rho) * v.rateHi +
            meshScaledHi q (meshJoin (v :: w :: tail') (bHead :: bRest)) =
          (q * (v.rho - u.rho) * v.rateHi + meshScaledHi q (v :: w :: tail')) +
            meshScaledHi q (bHead :: bRest)
      exact ⟨by rw [ih_lo, Nat.add_assoc], by rw [ih_hi, Nat.add_assoc]⟩

theorem buildArithmeticMesh_split (fuel rs p q M : Nat) (dr : Nat) (a b : Nat) :
    ∀ (rhoStart : Nat),
      meshJoin (buildArithmeticMesh fuel rs p q M rhoStart dr a)
        (buildArithmeticMesh fuel rs p q M (rhoStart + a * dr) dr b) =
        buildArithmeticMesh fuel rs p q M rhoStart dr (a + b) := by
  induction a with
  | zero =>
    intro rhoStart
    simp [buildArithmeticMesh, meshJoin]
  | succ a' ih =>
    intro rhoStart
    cases a' with
    | zero =>
      have h1 : (0 + 1) * dr = dr := by rw [Nat.zero_add, Nat.one_mul]
      have h2 : 0 + 1 + b = b + 1 := by omega
      rw [h1, h2]
      rfl
    | succ a'' =>
      have ih' := ih (rhoStart + dr)
      have hr : (rhoStart + dr) + (a'' + 1) * dr = rhoStart + (a'' + 2) * dr := by
        rw [Nat.add_mul a'' 1 dr, Nat.add_mul a'' 2 dr, Nat.one_mul]
        omega
      rw [hr] at ih'
      have hsum : a'' + 2 + b = (a'' + 1 + b) + 1 := by omega
      rw [hsum]
      change buildNode fuel rs p q M rhoStart ::
          meshJoin (buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr (a'' + 1))
            (buildArithmeticMesh fuel rs p q M (rhoStart + (a'' + 2) * dr) dr b) =
        buildNode fuel rs p q M rhoStart ::
          buildArithmeticMesh fuel rs p q M (rhoStart + dr) dr (a'' + 1 + b)
      rw [ih']

def rendezvousExactBracket (N M : Nat) : Nat × Nat :=
  let ns := buildArithmeticMesh 18 5040 3 5 M 5043 (5043 / N) N
  (meshTicksLo 3 5 M ns, meshTicksHi 3 5 M ns)

def block41Lo (rhoStart : Nat) : Nat :=
  meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 rhoStart 41 41)

def block41Hi (rhoStart : Nat) : Nat :=
  meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 rhoStart 41 41)

theorem rendezvous_123_exact_enclosure :
    rendezvousExactBracket 123 205000 = (3567, 3605) := by
  unfold rendezvousExactBracket
  have hdiv : 5043 / 123 = 41 := by decide
  rw [hdiv]
  have hsplit1 : buildArithmeticMesh 18 5040 3 5 205000 5043 41 123 =
      meshJoin (buildArithmeticMesh 18 5040 3 5 205000 5043 41 41)
        (buildArithmeticMesh 18 5040 3 5 205000 (5043 + 41 * 41) 41 82) :=
    (buildArithmeticMesh_split 18 5040 3 5 205000 41 41 82 5043).symm
  have hsplit2 : buildArithmeticMesh 18 5040 3 5 205000 6724 41 82 =
      meshJoin (buildArithmeticMesh 18 5040 3 5 205000 6724 41 41)
        (buildArithmeticMesh 18 5040 3 5 205000 (6724 + 41 * 41) 41 41) :=
    (buildArithmeticMesh_split 18 5040 3 5 205000 41 41 41 6724).symm
  obtain ⟨r1, e1, l1⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 5043 41 41
  obtain ⟨r2, e2, l2⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 6724 41 41
  obtain ⟨r3, e3, _⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 8405 41 41
  obtain ⟨r23, e23, _⟩ := buildArithmeticMesh_nonempty 18 5040 3 5 205000 6724 41 82
  have j1 : meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 5043 41 123) =
      block41Lo 5043 + meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) ∧
      meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 5043 41 123) =
      block41Hi 5043 + meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) := by
    rw [hsplit1]; unfold block41Lo block41Hi
    change meshScaledLo 5 (meshJoin (buildArithmeticMesh 18 5040 3 5 205000 5043 41 41)
      (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82)) = _ ∧ _
    rw [e1, e23]
    exact meshScaled_join 5 _ r1 _ r23 l1
  have j2 : meshScaledLo 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) =
      block41Lo 6724 + block41Lo 8405 ∧
      meshScaledHi 5 (buildArithmeticMesh 18 5040 3 5 205000 6724 41 82) =
      block41Hi 6724 + block41Hi 8405 := by
    rw [hsplit2]; unfold block41Lo block41Hi
    change meshScaledLo 5 (meshJoin (buildArithmeticMesh 18 5040 3 5 205000 6724 41 41)
      (buildArithmeticMesh 18 5040 3 5 205000 8405 41 41)) = _ ∧ _
    rw [e2, e3]
    exact meshScaled_join 5 _ r2 _ r3 l2
  dsimp only
  unfold meshTicksLo meshTicksHi
  rw [j1.1, j2.1, j1.2, j2.2]
  have b1 : (block41Lo 5043, block41Hi 5043) = (478287550, 494300920) := by decide
  have b2 : (block41Lo 6724, block41Hi 6724) = (789049920, 793505800) := by decide
  have b3 : (block41Lo 8405, block41Hi 8405) = (926387210, 928902970) := by decide
  have b1l : block41Lo 5043 = 478287550 := congrArg Prod.fst b1
  have b1h : block41Hi 5043 = 494300920 := congrArg Prod.snd b1
  have b2l : block41Lo 6724 = 789049920 := congrArg Prod.fst b2
  have b2h : block41Hi 6724 = 793505800 := congrArg Prod.snd b2
  have b3l : block41Lo 8405 = 926387210 := congrArg Prod.fst b3
  have b3h : block41Hi 8405 = 928902970 := congrArg Prod.snd b3
  rw [b1l, b2l, b3l, b1h, b2h, b3h]

/-- Exact integer parameters with `N`-step piecewise-monotone radial quadrature:
* Black hole `'G'` Schwarzschild scale: `rs = 5040`.
* `state_1`: `ship_1` is at distance `d₁ = 5043` from `'G'` (`(5043 - 5040)/5043 = (1/41)²`),
  and `ship_0` is at distance `d₀ = 5043` farther out (`r₀ = 10086`,
  `(10086 - 5040)/10086 = (29/41)²`).
* Dwell window `dt_hold = 41000` (`v = 0`): `ship_0` ticks `29000`, `ship_1` ticks `1000`.
* Transit `state_1 → state_2`: `ship_1` travels distance `dx = d₁ = 5043` in
  `dt_move = 8405` at subluminal relative speed `v/c = 3/5` (`3 < 5`, `v !> c`),
  arriving co-located with `ship_0` at `r₀ = 10086`.
* Partitioning the climb `5043 = ρ₀ < ρ₁ < ⋯ < ρ_{123} = 10086` into `N = 123`
  steps of `Δρ = 41` tightens the `N = 1` bracket `[164, 4756]` to `[3567, 3605]`,
  so total `t_ship_1 ∈ [4567, 4605]` while `t_ship_0 = 29000 + 5945 = 34945`
  (`7 * t_ship_1 < t_ship_0` across the entire quadrature bracket). -/
theorem spaceship_rendezvous_dilation :
    -- Hold phase (`state_1`)
    schwarzschildVelFits 5040 10086 0 1 41000 29000 = true ∧
    schwarzschildVelFits 5040 5043 0 1 41000 1000 = true ∧
    -- Transit phase (`state_1 → state_2`, travel `dx = 5043`, speed `3/5 ≤ 1`)
    checkVacuumStep 1 5043 8405 = .subluminal ∧
    5043 + 5043 = 10086 ∧
    schwarzschildVelFits 5040 10086 0 1 8405 5945 = true ∧
    -- N = 1 coarse bracket refined by N = 123 piecewise-monotone radial quadrature
    rendezvousExactBracket 1 205 = (164, 4756) ∧
    rendezvousExactBracket 123 205000 = (3567, 3605) ∧
    -- At `state_2` reunion: `t_ship_0 = 34945 >> t_ship_1` across `[4567, 4605]`
    7 * (1000 + 3605) < 29000 + 5945 ∧
    7 * (1000 + 3567) < 29000 + 5945 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    rendezvous_123_exact_enclosure, by decide, by decide⟩

#print axioms rendezvous_123_exact_enclosure
#print axioms spaceship_rendezvous_dilation

end Aleph.RadialMesh
