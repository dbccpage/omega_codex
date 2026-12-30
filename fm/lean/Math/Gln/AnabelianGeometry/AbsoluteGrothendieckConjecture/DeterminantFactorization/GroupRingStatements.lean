import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GroupElementLinearTermRules : Prop := ∀ h : ℕ, grp p (0 : Fin h → ℤ_[p]) = 1 ∧
  (∀ z z' : Fin h → ℤ_[p], grp p (z + z') = grp p z * grp p z') ∧
  (∀ z : Fin h → ℤ_[p], constantCoeff (grp p z) = 1 ∧ lin p (grp p z) = z) ∧
  (∀ i : Fin h, grp p (Pi.single i 1) = 1 + X i) ∧
  (∀ f g : padicIntMvPowerSeries p h, lin p (f * g) = constantCoeff f • lin p g + constantCoeff g • lin p f) ∧
  ∀ f : padicIntMvPowerSeries p h, 2 ≤ f.order ↔ constantCoeff f = 0 ∧ lin p f = 0
def GroupRingSubstitutionRules : Prop := (∀ (h : ℕ) (f : padicIntMvPowerSeries p h), push p (1 : Matrix (Fin h) (Fin h) ℤ_[p]) f = f) ∧
  ∀ (j h : ℕ) (y : Matrix (Fin j) (Fin h) ℤ_[p]),
    (∃ R : padicIntMvPowerSeries p j →ₐ[ℤ_[p]] padicIntMvPowerSeries p h, ∀ f, R f = push p y f) ∧
    (∀ z : Fin j → ℤ_[p], push p y (grp p z) = grp p (z ᵥ* y)) ∧
    (∀ (i : ℕ) (y' : Matrix (Fin i) (Fin j) ℤ_[p]) (f : padicIntMvPowerSeries p i), push p y (push p y' f) = push p (y' * y) f) ∧
    ∀ f : padicIntMvPowerSeries p j, constantCoeff (push p y f) = constantCoeff f ∧ lin p (push p y f) = lin p f ᵥ* y
def SubstitutionJointContinuity : Prop := ∀ (T : Type) [TopologicalSpace T] (S : Set T) (j h : ℕ),
  (∀ (y : T → Matrix (Fin j) (Fin h) ℤ_[p]) (f : T → padicIntMvPowerSeries p j), (∀ a b, ContinuousOn (fun t => y t a b) S) →
    (∀ I, ContinuousOn (fun t => coeff I (f t)) S) → ∀ I, ContinuousOn (fun t => coeff I (push p (y t) (f t))) S) ∧
  ∀ f g : T → padicIntMvPowerSeries p h, (∀ I, ContinuousOn (fun t => coeff I (f t)) S) →
    (∀ I, ContinuousOn (fun t => coeff I (g t)) S) → ∀ I, ContinuousOn (fun t => coeff I (f t * g t)) S
def GroupRingEvaluationRules : Prop := ∀ h : ℕ, (∀ f : padicIntMvPowerSeries p h, ev p 1 f = padicIntToComplexPadic p (constantCoeff f)) ∧
  (p ≠ 2 → ∀ f : padicIntMvPowerSeries p h, (∀ ξ : Fin h → ℂ_[p], Tor p ξ → ev p ξ f = 0) → f = 0) ∧
  ∀ (n : ℕ) (ξ : Fin h → ℂ_[p]), (∀ i, ξ i ^ p ^ n = 1) →
    (∃ E : padicIntMvPowerSeries p h →+* ℂ_[p], (∀ f, E f = ev p ξ f) ∧ (∀ r : ℤ_[p], E (C r) = padicIntToComplexPadic p r) ∧
      ∀ i, E (X i) = ξ i - 1) ∧
    (∀ z : Fin h → ℤ_[p], ev p ξ (grp p z) = ∏ i, ξ i ^ (PadicInt.toZModPow n (z i)).val) ∧
    (∀ (j : ℕ) (y : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j),
      ev p ξ (push p y f) = ev p (fun i => ev p ξ (grp p (y i))) f) ∧
    (∀ f : padicIntMvPowerSeries p h, ‖ev p ξ f - padicIntToComplexPadic p (constantCoeff f)‖ < 1) ∧
    (∀ (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h), σ • ev p ξ f = ev p (fun i => σ • ξ i) f) ∧
    ∀ (T : Type) [TopologicalSpace T] (S : Set T) (f : T → padicIntMvPowerSeries p h),
      (∀ I, ContinuousOn (fun t => coeff I (f t)) S) → ContinuousOn (fun t => ev p ξ (f t)) S
def SenWeightRules : Prop := p ≠ 2 →
  (∀ (f : padicInertiaSubgroup p → ℂ_[p]) (γ γ' : ℂ_[p]), HasSenWeight p f γ → HasSenWeight p f γ' → γ = γ') ∧
  HasSenWeight p (fun _ => 0) 0 ∧
  (∀ (f g : padicInertiaSubgroup p → ℂ_[p]) (γ : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, f σ = g σ) → HasSenWeight p f γ → HasSenWeight p g γ) ∧
  (∀ (f g : padicInertiaSubgroup p → ℂ_[p]) (γ δ : ℂ_[p]), HasSenWeight p f γ → HasSenWeight p g δ →
    HasSenWeight p (fun σ => f σ + g σ) (γ + δ) ∧ HasSenWeight p (fun σ => f σ - g σ) (γ - δ)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → padicInertiaSubgroup p → ℂ_[p]) (γ : ι → ℂ_[p]), (∀ i ∈ s, HasSenWeight p (f i) (γ i)) →
    HasSenWeight p (fun σ => ∑ i ∈ s, f i σ) (∑ i ∈ s, γ i)) ∧
  (∀ (f : padicInertiaSubgroup p → ℂ_[p]) (γ r : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, σ • r = r) → HasSenWeight p f γ → HasSenWeight p (fun σ => r * f σ) (r * γ)) ∧
  (∀ (n : ℕ) (a : ℤ_[p]), ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H,
    (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p σ - 1 ∧ σ • padicIntToComplexPadic p a = padicIntToComplexPadic p a ∧ ∀ ζ : ℂ_[p], ζ ^ p ^ n = 1 → σ • ζ = ζ) ∧
  ∀ (c : padicInertiaSubgroup p → ℂ_[p]) (k : ℤ) (l : ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) → l ≠ 0 →
    (∀ σ ∈ H, c σ * l = cyclotomicCharPow p σ k * σ • l) → HasSenWeight p (fun σ => padicLogSeries p (c σ)) k
def IntegralLogarithmRules : Prop := p ≠ 2 → ∀ h : ℕ,
  (∀ c : padicIntMvPowerSeries p h, constantCoeff c = 1 → ∃ ν, IsIntegralLogarithm p c ν ∧ 2 ≤ ν.order) ∧
  (∀ c ν ν' : padicIntMvPowerSeries p h, IsIntegralLogarithm p c ν → IsIntegralLogarithm p c ν' → ν = ν') ∧
  (∀ c c' ν ν' : padicIntMvPowerSeries p h, constantCoeff c = 1 → constantCoeff c' = 1 → IsIntegralLogarithm p c ν → IsIntegralLogarithm p c' ν' →
    IsIntegralLogarithm p (c * c') (ν + ν')) ∧
  (∀ z : Fin h → ℤ_[p], IsIntegralLogarithm p (grp p z) 0) ∧
  (∀ (j : ℕ) (y : Matrix (Fin j) (Fin h) ℤ_[p]) (c ν : padicIntMvPowerSeries p j), constantCoeff c = 1 → IsIntegralLogarithm p c ν →
    IsIntegralLogarithm p (push p y c) (push p y ν)) ∧
  (∀ ν : padicIntMvPowerSeries p h, 2 ≤ ν.order → ∃ c, 2 ≤ (c - 1).order ∧ IsIntegralLogarithm p c ν) ∧
  (∀ c c' ν : padicIntMvPowerSeries p h, constantCoeff c = 1 → constantCoeff c' = 1 → lin p c = lin p c' → IsIntegralLogarithm p c ν →
    IsIntegralLogarithm p c' ν → c = c') ∧
  (∀ (c ν : padicIntMvPowerSeries p h) (ξ : Fin h → ℂ_[p]), constantCoeff c = 1 → IsIntegralLogarithm p c ν → Tor p ξ →
    ev p ξ ν = padicLogSeries p (ev p ξ c) - padicLogSeries p (ev p (ξ ^ p) c) / p) ∧
  ∀ (T : Type) [TopologicalSpace T] (S : Set T) (c ν : T → padicIntMvPowerSeries p h), (∀ t ∈ S, constantCoeff (c t) = 1) →
    (∀ t ∈ S, IsIntegralLogarithm p (c t) (ν t)) →
    ((∀ I, ContinuousOn (fun t => coeff I (c t)) S) → ∀ I, ContinuousOn (fun t => coeff I (ν t)) S) ∧
    ((∀ t ∈ S, lin p (c t) = 0) → (∀ I, ContinuousOn (fun t => coeff I (ν t)) S) →
      ∀ I, ContinuousOn (fun t => coeff I (c t)) S)
def TraceFunctionalCongruence : Prop := ∀ (n : ℕ) (m : padicIntMvPowerSeries p 1), 0 < n → constantCoeff m = 0 → ∃ z : ℤ_[p],
  (p : ℤ_[p]) ^ n ∣ z + lin p m 0 ∧ padicIntToComplexPadic p z = ∑ ζ ∈ primitiveRoots (p ^ n) ℂ_[p],
    ζ * (ζ - 1)⁻¹ * ∑ i ∈ Finset.range n, ((p : ℂ_[p]) ^ i)⁻¹ * ev p ![ζ ^ p ^ i] m
end
end AbsoluteGrothendieck.DeterminantFactorization
