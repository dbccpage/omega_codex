import Init

/-!
# Aleph.MinusOne.CoupledEdgeKernels — two-edge coboundary coupling on `Int × Int`

AuthorityEffect: None.

Moved out of `Aleph.«0.0.0.0.0.MinusOne»` to the R5 cochain rung and repaired:
- Edge coboundaries `edgeDefect1 s = s.atU1 - s.atX` and
  `edgeDefect2 s = s.atU2 - s.atX` actually read `atU1` and `atU2` (the
  retired `MinusOne` version ignored both boundary fields).
- With arbitrary boundaries, vanishing of `coupledJ1` and `coupledJ2` pins
  `s.atX = (s.atU2.1, s.atU1.2)` (`coupled_two_edge_pins_atX`).
- Zero-defect soundness `coupled_two_edge_nontrivial_kernels_sound` states the
  boundary-pinning hypotheses `s.atU1 = (0, 0)` and `s.atU2 = (0, 0)` explicitly.
- Nontriviality is per-edge (`ker coupledQ1 ∋ (1, 0)`, `ker coupledQ2 ∋ (0, 1)`),
  while the *joint* kernel `ker coupledQ1 ∩ ker coupledQ2` is trivial.

Terms: Lean core `Init` (`Int`, `Nat`, `Prod`).
-/

set_option autoImplicit false

namespace Aleph.MinusOne

theorem int_eq_zero_of_neg_natAbs_eq_zero (x : Int) (h : (-x).natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ =>
    cases h

structure CoupledSection where
  atX  : Int × Int
  atU1 : Int × Int
  atU2 : Int × Int

/-- Edge-1 coboundary `atU1 - atX`. -/
def edgeDefect1 (s : CoupledSection) : Int × Int :=
  (s.atU1.1 - s.atX.1, s.atU1.2 - s.atX.2)

/-- Edge-2 coboundary `atU2 - atX`. -/
def edgeDefect2 (s : CoupledSection) : Int × Int :=
  (s.atU2.1 - s.atX.1, s.atU2.2 - s.atX.2)

def coupledQ1 (v : Int × Int) : Int := v.2
def coupledQ2 (v : Int × Int) : Int := v.1

def coupledJ1 (s : CoupledSection) : Nat := (coupledQ1 (edgeDefect1 s)).natAbs
def coupledJ2 (s : CoupledSection) : Nat := (coupledQ2 (edgeDefect2 s)).natAbs

def coupledI (s : CoupledSection) : Nat :=
  (edgeDefect1 s).1.natAbs + (edgeDefect1 s).2.natAbs +
  ((edgeDefect2 s).1.natAbs + (edgeDefect2 s).2.natAbs)

/-- With arbitrary boundary values `atU1`, `atU2`, vanishing of the two per-edge
watchers pins `atX` to `(atU2.1, atU1.2)`. -/
theorem coupled_two_edge_pins_atX (s : CoupledSection)
    (h1 : coupledJ1 s = 0) (h2 : coupledJ2 s = 0) :
    s.atX = (s.atU2.1, s.atU1.2) := by
  have hd1 : s.atU1.2 - s.atX.2 = 0 := Int.natAbs_eq_zero.mp h1
  have hd2 : s.atU2.1 - s.atX.1 = 0 := Int.natAbs_eq_zero.mp h2
  have hx : s.atX.1 = s.atU2.1 := (Int.sub_eq_zero.mp hd2).symm
  have hy : s.atX.2 = s.atU1.2 := (Int.sub_eq_zero.mp hd1).symm
  exact Prod.ext hx hy

/-- Joint kernel `ker coupledQ1 ∩ ker coupledQ2` is trivial. -/
theorem coupled_joint_kernel_trivial (v : Int × Int)
    (h1 : coupledQ1 v = 0) (h2 : coupledQ2 v = 0) : v = (0, 0) :=
  Prod.ext h2 h1

/-- Nontrivial *per-edge* watcher kernels (`ker Q₁ ∋ (1, 0)`, `ker Q₂ ∋ (0, 1)`)
with trivial joint kernel: when both boundary values are explicitly pinned to
`(0, 0)`, vanishing of both edge watchers forces `coupledI s = 0` and
`s.atX = (0, 0)`. -/
theorem coupled_two_edge_nontrivial_kernels_sound :
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ1 v = 0) ∧
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ2 v = 0) ∧
    (∀ s : CoupledSection,
      s.atU1 = (0, 0) → s.atU2 = (0, 0) →
      coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  refine ⟨⟨(1, 0), (fun h => by cases h), rfl⟩,
          ⟨(0, 1), (fun h => by cases h), rfl⟩, ?_⟩
  intro s hu1 hu2 h1 h2
  have hx : s.atX = (0, 0) := by
    have hp := coupled_two_edge_pins_atX s h1 h2
    rw [hu1, hu2] at hp
    exact hp
  refine ⟨?_, hx⟩
  simp [coupledI, edgeDefect1, edgeDefect2, hu1, hu2, hx]

#print axioms int_eq_zero_of_neg_natAbs_eq_zero
#print axioms coupled_two_edge_pins_atX
#print axioms coupled_joint_kernel_trivial
#print axioms coupled_two_edge_nontrivial_kernels_sound

end Aleph.MinusOne

