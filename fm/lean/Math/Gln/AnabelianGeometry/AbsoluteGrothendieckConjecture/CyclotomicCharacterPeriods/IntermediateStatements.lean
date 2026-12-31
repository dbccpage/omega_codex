import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Defs

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.Stmt Polynomial IntermediateField
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

structure cyclotomicWittMapValues : Prop where
  phi_z : cyclotomicWittFrobenius p k (cyclotomicWittRoot p k) = cyclotomicWittRoot p k
  frobenius_teichmuller₈ : ∀ x : TiltIntegers p, cyclotomicWittFrobenius p k (cyclotomicWittTeichmuller p k x) = cyclotomicWittTeichmuller p k (x ^ p)
  act_z : ∀ σ : padicInertiaSubgroup p, cyclotomicWittAction p k σ (cyclotomicWittRoot p k) = cyclotomicWittRoot p k
  act_of : ∀ (σ : padicInertiaSubgroup p) (x : wittTiltIntegers p),
    cyclotomicWittAction p k σ (cyclotomicWittOf p k x) = cyclotomicWittOf p k (WittVector.map (galoisHomTiltIntegers p σ) x)
  actTeichmuller : ∀ (σ : padicInertiaSubgroup p) (x : TiltIntegers p), cyclotomicWittAction p k σ (cyclotomicWittTeichmuller p k x) = cyclotomicWittTeichmuller p k (σ • x)
  act_phi : ∀ (σ : padicInertiaSubgroup p) (a : cyclotomicWittRing p k),
    cyclotomicWittAction p k σ (cyclotomicWittFrobenius p k a) = cyclotomicWittFrobenius p k (cyclotomicWittAction p k σ a)
  red_z : cyclotomicWittReduction p k (cyclotomicWittRoot p k) = 1
  reduction_teichmuller₃ : ∀ x : TiltIntegers p, cyclotomicWittReduction p k (cyclotomicWittTeichmuller p k x) = x
  red_phi : ∀ a : cyclotomicWittRing p k, cyclotomicWittReduction p k (cyclotomicWittFrobenius p k a) = cyclotomicWittReduction p k a ^ p
  th_z : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))), cyclotomicWittTheta k η hη (cyclotomicWittRoot p k) = η
  th_of : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (x : wittTiltIntegers p),
    cyclotomicWittTheta k η hη (cyclotomicWittOf p k x) = fontaineThetaComplexPadic p x
  theta_teichmuller₂ : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (x : TiltIntegers p),
    cyclotomicWittTheta k η hη (cyclotomicWittTeichmuller p k x) = untiltHom p x
  th_le : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (a : cyclotomicWittRing p k),
    ‖cyclotomicWittTheta k η hη a‖ ≤ 1
  th_act : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (σ : padicInertiaSubgroup p) (a : cyclotomicWittRing p k),
    σ • η = η → cyclotomicWittTheta k η hη (cyclotomicWittAction p k σ a) = σ • cyclotomicWittTheta k η hη a
  pi_norm : ∀ η η' : ℂ_[p], IsPrimitiveRoot η (p ^ (k + 1)) → IsPrimitiveRoot η' (p ^ (k + 1)) →
    η - 1 ≠ 0 ∧ ‖η - 1‖ < 1 ∧ ‖η' - 1‖ = ‖η - 1‖

structure cyclotomicWittAdicComplete : Prop where
  ker : ∀ a : cyclotomicWittRing p k, cyclotomicWittReduction p k a = 0 → ∃ b : cyclotomicWittRing p k, a = cyclotomicWittRootSubOne p k * b
  nzd : ∀ a : cyclotomicWittRing p k, cyclotomicWittRootSubOne p k * a = 0 → a = 0
  sep : ∀ a : cyclotomicWittRing p k, (∀ N : ℕ, ∃ b : cyclotomicWittRing p k, a = cyclotomicWittRootSubOne p k ^ N * b) → a = 0
  sum : ∀ f : ℕ → cyclotomicWittRing p k, ∃ s : cyclotomicWittRing p k, ∀ N : ℕ, ∃ r : cyclotomicWittRing p k,
    s = ∑ i ∈ Finset.range N, cyclotomicWittRootSubOne p k ^ i * f i + cyclotomicWittRootSubOne p k ^ N * r

structure artinSchreierTiltEquations : Prop where
  small : ∀ u a : TiltIntegers p, ‖untiltHom p u‖ < 1 → ∃ b : TiltIntegers p, b - u * b ^ p = a
  surj : ∀ α b : TiltIntegers p, α ≠ 0 → ∃ x : TiltIntegers p, x ^ p - α ^ (p - 1) * x = b
  ker : ∀ α x : TiltIntegers p, x ^ p = α ^ (p - 1) * x → ∃ m : ℕ, x = (m : TiltIntegers p) * α
  root : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → ∃ α : TiltIntegers p, untiltHom p α ^ (p - 1) = y

structure frobeniusEquationSolutions : Prop where
  ex : ∀ α : TiltIntegers p, α ≠ 0 → ∃ y : cyclotomicWittRing p k,
    cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y ∧ cyclotomicWittReduction p k y = α
  rank : ∀ (α : TiltIntegers p) (y y' : cyclotomicWittRing p k), cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y →
    cyclotomicWittReduction p k y = α → cyclotomicWittFrobenius p k y' = cyclotomicWittXi k α * y' →
    ∀ N : ℕ, ∃ (P : ℤ[X]) (r : cyclotomicWittRing p k), y' = aeval (cyclotomicWittRoot p k) P * y + cyclotomicWittRootSubOne p k ^ N * r
  prod : ∀ (ϖ : TiltIntegers p) (a : cyclotomicWittRing p k), ‖untiltHom p ϖ‖ < 1 → ∃ b : cyclotomicWittRing p k,
    1 + cyclotomicWittTeichmuller p k ϖ * b = (1 + cyclotomicWittTeichmuller p k ϖ * a) * cyclotomicWittFrobenius p k (1 + cyclotomicWittTeichmuller p k ϖ * b)
  bij : Function.Bijective (cyclotomicWittFrobenius p k)

structure thetaKernelPrincipal : Prop where
  nzd : ∀ (α : TiltIntegers p) (a : cyclotomicWittRing p k), α ≠ 0 → cyclotomicWittXi k α * a = 0 → a = 0
  ker : ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p),
    untiltHom p α ^ (p - 1) = η - 1 →
    ∀ a : cyclotomicWittRing p k, cyclotomicWittTheta k η hη a = 0 → ∃ b : cyclotomicWittRing p k, a = cyclotomicWittXi k α * b
  act : ∀ (η : ℂ_[p]) (_ : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p),
    untiltHom p α ^ (p - 1) = η - 1 → ∀ σ : padicInertiaSubgroup p, σ • η = η → ∃ a : cyclotomicWittRing p k,
    cyclotomicWittAction p k σ (cyclotomicWittXi k α) = cyclotomicWittXi k α * (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * a)

def thetaConormalCyclotomicCharacter : Prop :=
  ∀ (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p),
    untiltHom p α ^ (p - 1) = η - 1 → ∃ Q : ℂ_[p], Q ≠ 0 ∧
    ∀ (σ : padicInertiaSubgroup p) (v : cyclotomicWittRing p k), σ • η = η →
      cyclotomicWittAction p k σ (cyclotomicWittXi k α) = cyclotomicWittXi k α * v →
      cyclotomicWittTheta k η hη v * σ • Q = AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) * Q

structure thetaValuesOfSolutions : Prop where
  ne : ∀ (η₀ η : ℂ_[p]) (_ : IsPrimitiveRoot η₀ (p ^ (k + 1))) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (y : cyclotomicWittRing p k), untiltHom p α ^ (p - 1) = η₀ - 1 →
    cyclotomicWittFrobenius p k y = cyclotomicWittXi k α * y → cyclotomicWittReduction p k y = α → cyclotomicWittTheta k η hη y ≠ 0
  w : ∀ (η₀ η : ℂ_[p]) (_ : IsPrimitiveRoot η₀ (p ^ (k + 1))) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (σ : padicInertiaSubgroup p) (v b : cyclotomicWittRing p k), untiltHom p α ^ (p - 1) = η₀ - 1 →
    σ • η₀ = η₀ → cyclotomicWittAction p k σ (cyclotomicWittXi k α) = cyclotomicWittXi k α * v →
    1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b = v * cyclotomicWittFrobenius p k (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b) →
    cyclotomicWittTheta k η hη (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b) = cyclotomicWittTheta k η hη v ∧
      (η ≠ η₀ → cyclotomicWittTheta k η hη v = 1)

def conjugateLimitFamily : Prop :=
  ∀ (ζ : PadicAlgCl p) (Y Y' : padicAbsGaloisGroup p → ℂ_[p]) (ρ : ℝ), ρ < 1 → Y 1 ≠ 0 →
    (∀ N : ℕ, ∃ P : ℤ[X], ∀ g : padicAbsGaloisGroup p,
      ‖Y' g - algebraMap (PadicAlgCl p) ℂ_[p] (aeval (g ζ) P) * Y g‖ ≤ ρ ^ N) →
    ∃ c : PadicAlgCl p, c ∈ ℚ_[p]⟮ζ⟯ ∧
      ∀ g : padicAbsGaloisGroup p, Y' g = algebraMap (PadicAlgCl p) ℂ_[p] (g c) * Y g

open Classical in
def periodsPointwise : Prop :=
  ∀ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ (k + 1)) →
    ∃ Ω : padicAbsGaloisGroup p → ℂ_[p], (∀ g : padicAbsGaloisGroup p, Ω g ≠ 0) ∧
      ∀ σ : padicInertiaSubgroup p, (σ : padicAbsGaloisGroup p) ζ = ζ → ∃ c : PadicAlgCl p, c ∈ ℚ_[p]⟮ζ⟯ ∧
        ∀ g : padicAbsGaloisGroup p, σ • Ω g = algebraMap (PadicAlgCl p) ℂ_[p] (g c) *
          (if g ζ = ζ then AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) else 1) * Ω g

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
