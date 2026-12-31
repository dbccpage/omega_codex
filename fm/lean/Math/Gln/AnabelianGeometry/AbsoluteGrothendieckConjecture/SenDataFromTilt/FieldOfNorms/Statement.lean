import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Tilt.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable (p : ℕ) [Fact p.Prime]

def isCyclicQuotientBy (H H' : Subgroup (baseGaloisGroup p)) (σ : baseGaloisGroup p) (m : ℕ) : Prop :=
  H' ≤ H ∧ σ ∈ H ∧ σ ^ m ∈ H' ∧ (∀ g ∈ H, ∀ h ∈ H', g * h * g⁻¹ ∈ H') ∧
    ∀ τ ∈ H, ∃ j < m, (σ ^ j)⁻¹ * τ ∈ H'

def existsPrimeIndexChain : Prop :=
  ∀ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) →
    ∃ (k : ℕ) (H : ℕ → Subgroup (baseGaloisGroup p)) (σ : ℕ → baseGaloisGroup p) (m : ℕ → ℕ),
      H 0 = cyclotomicCharKer p ∧ H k ≤ H1 ∧
      ∀ i < k, (m i).Prime ∧ isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i) ∧
        ∃ y : ℂ_[p], isFixedBySubgroup p (H (i + 1)) y ∧ σ i • y ≠ y

section Tilt

variable {p}
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def hasSharpApproxModP (TP : PreTiltData p Cb) (H : Subgroup (baseGaloisGroup p)) : Prop :=
  ∀ y : ℂ_[p], isFixedBySubgroup p H y → ‖y‖ ≤ 1 →
    ∃ x : Cb, isFixedBySubgroup p H x ∧ ‖x‖ ≤ 1 ∧ ‖y - TP.sharp x‖ ≤ (p : ℝ)⁻¹

def faithfulAndSharpApprox (TP : PreTiltData p Cb) (H H' : Subgroup (baseGaloisGroup p)) : Prop :=
  (∃ W : Cb, isFixedBySubgroup p H' W ∧ ∀ τ ∈ H, τ ∉ H' → τ • W ≠ W) ∧ hasSharpApproxModP TP H'

def kummerIndexApprox (TP : PreTiltData p Cb) : Prop :=
  ∀ (H H' : Subgroup (baseGaloisGroup p)) (σ : baseGaloisGroup p) (m : ℕ), m.Prime → m ≠ p →
    H ≤ cyclotomicCharKer p → isCyclicQuotientBy p H H' σ m →
    (∃ y : ℂ_[p], isFixedBySubgroup p H' y ∧ σ • y ≠ y) → hasSharpApproxModP TP H → faithfulAndSharpApprox TP H H'

def artinSchreierIndexApprox (TP : PreTiltData p Cb) : Prop :=
  p ≠ 2 → ∀ (H H' : Subgroup (baseGaloisGroup p)) (σ : baseGaloisGroup p),
    H ≤ cyclotomicCharKer p → isCyclicQuotientBy p H H' σ p →
    (∃ y : ℂ_[p], isFixedBySubgroup p H' y ∧ σ • y ≠ y) → hasSharpApproxModP TP H → faithfulAndSharpApprox TP H H'

def isFaithfulTiltAction (_TP : PreTiltData p Cb) : Prop :=
  ∀ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) →
    ∀ σ ∈ cyclotomicCharKer p, σ ∉ H1 → ∃ x : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x ∧ σ • x ≠ x

def faithfulOfCyclicChain (TP : PreTiltData p Cb) : Prop :=
  p ≠ 2 → existsPrimeIndexChain p → kummerIndexApprox TP → artinSchreierIndexApprox TP →
    hasSharpApproxModP TP (cyclotomicCharKer p) → isFaithfulTiltAction TP

def tiltDataOfFaithful (TP : PreTiltData p Cb) (hF : isFaithfulTiltAction TP) : CyclotomicTiltData p Cb where
  isom := TP.isom
  orbit_cont := TP.orbit_cont
  sharp := TP.sharp
  sharp_norm := TP.sharp_norm
  sharp_add := TP.sharp_add
  sharp_equiv := TP.sharp_equiv
  sharp_lift := TP.sharp_lift
  eps := TP.eps
  eps_pow := TP.eps_pow
  eps_sharp := TP.eps_sharp
  eps_act := TP.eps_act
  norm_eps_sub_one := TP.norm_eps_sub_one
  faithful := hF

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
