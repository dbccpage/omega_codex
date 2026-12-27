import Aleph.«0.2.5.0.0.BypassContact»

/-!
# Aleph.«1.2.0.0.15.TriangleSpineChecks»

AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/CosmosSpineChecks.lean`.
Declarations keep their source statements and source names.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.

Receipt parity, Čech class, and `#eval` lines in the source call `WitnessedDifference`. They are not imported into Aleph. The integer triangle and the U1 bypass pair are the Init core.
-/


namespace AnomalonCosmos.CosmosSpineChecks

/-- Concrete `C^0` -> `C^1` coboundary `d0` matching Rust `triangle_d0_matrix`
(`(v0,v1), (v1,v2), (v2,v0)` on `[v0, v1, v2]`). -/
def d0Triangle (v : Int × Int × Int) : Int × Int × Int :=
  (v.2.1 - v.1, v.2.2 - v.2.1, v.1 - v.2.2)

/-- Concrete `C^1` -> `C^2` coboundary `d1 = [1, 1, 1]`. -/
def d1Triangle (e : Int × Int × Int) : Int :=
  e.1 + e.2.1 + e.2.2

/-- Exact dual pairing `<w, e>` for `DualWitnessCertificate`. -/
def dualDot (w e : Int × Int × Int) : Int :=
  w.1 * e.1 + w.2.1 * e.2.1 + w.2.2 * e.2.2

/-- Universal composite witness: `d1 ∘ d0 = 0` on every `C^0` cochain over the triangle. -/
theorem d1_comp_d0_eq_zero (v : Int × Int × Int) : d1Triangle (d0Triangle v) = 0 := by
  rcases v with ⟨v0, v1, v2⟩
  unfold d1Triangle d0Triangle
  dsimp only
  omega

def cochainX : Int × Int × Int := (0, 0, 0)
def cochainY : Int × Int × Int := (1, 1, 1)
def nonClosedEdge : Int × Int × Int := (0, 0, 1)
def dualWitnessOnes : Int × Int × Int := (1, 1, 1)

def valueAtZero (v : Int × Int × Int) : Int := v.1

/-- Integer reading of `wdp_running_pair_and_lift_refusal`.
Unanchored descent is refused by exhibiting that no function of `d0Triangle` recovers `valueAtZero`.
The source conjunct that names `WitnessedDifference.Descent.FactorsThrough` is not restated here. -/
theorem triangle_running_pair_refuses_unanchored_descent :
    d0Triangle cochainX = (0, 0, 0) ∧
    d0Triangle cochainY = (0, 0, 0) ∧
    d0Triangle cochainX = d0Triangle cochainY ∧
    d1Triangle (d0Triangle cochainX) = 0 ∧
    valueAtZero cochainX ≠ valueAtZero cochainY ∧
    ¬ (∃ F : (Int × Int × Int) → Int, ∀ v, valueAtZero v = F (d0Triangle v)) ∧
    d1Triangle nonClosedEdge = 1 ∧
    dualDot dualWitnessOnes nonClosedEdge = 1 ∧
    (∀ v : Int × Int × Int, dualDot dualWitnessOnes (d0Triangle v) = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, rfl, rfl, ?_⟩
  · rintro ⟨F, hF⟩
    have hx := hF cochainX
    have hy := hF cochainY
    have hxy : d0Triangle cochainX = d0Triangle cochainY := rfl
    rw [hxy] at hx
    have heq : valueAtZero cochainX = valueAtZero cochainY := hx.trans hy.symm
    exact absurd heq (by decide)
  · intro v
    rcases v with ⟨v0, v1, v2⟩
    unfold dualDot dualWitnessOnes d0Triangle
    dsimp only
    omega

/-- `U0 -> U1` running discriminating example (`BypassContact.live` vs `BypassContact.servo`). -/
theorem u1_bypass_running_pair (q : OmegaCodex.Genesis.BypassContact.Query) :
    (OmegaCodex.Genesis.BypassContact.servo q).original = (OmegaCodex.Genesis.BypassContact.live q).original ∧
    OmegaCodex.Genesis.BypassContact.Answered q (OmegaCodex.Genesis.BypassContact.live q) ∧
    ¬ OmegaCodex.Genesis.BypassContact.Answered q (OmegaCodex.Genesis.BypassContact.servo q) ∧
    OmegaCodex.Genesis.BypassContact.flag (OmegaCodex.Genesis.BypassContact.live q) = false ∧
    OmegaCodex.Genesis.BypassContact.flag (OmegaCodex.Genesis.BypassContact.servo q) = true := by
  refine ⟨?_, Or.inl rfl, ?_, rfl, rfl⟩
  · rcases q with ⟨p, t, c⟩
    cases p <;> cases t <;> cases c <;> rfl
  · simp [OmegaCodex.Genesis.BypassContact.Answered, OmegaCodex.Genesis.BypassContact.servo,
      OmegaCodex.Genesis.BypassContact.motor, OmegaCodex.Genesis.BypassContact.requested]

#print axioms d1_comp_d0_eq_zero
#print axioms triangle_running_pair_refuses_unanchored_descent
#print axioms u1_bypass_running_pair

end AnomalonCosmos.CosmosSpineChecks
