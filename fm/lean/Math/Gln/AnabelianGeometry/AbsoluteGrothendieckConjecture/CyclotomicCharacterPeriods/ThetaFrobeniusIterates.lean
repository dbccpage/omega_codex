import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.ThetaSolutionNonvanishing

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

def frobeniusIterate (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ → (cyclotomicWittRing p k →+* cyclotomicWittRing p k)
  | 0 => RingHom.id _
  | j + 1 => (frobeniusIterate p k j).comp (cyclotomicWittFrobenius p k)

theorem frobeniusIterate_succ (j : ℕ) (a : cyclotomicWittRing p k) :
    frobeniusIterate p k (j + 1) a = frobeniusIterate p k j (cyclotomicWittFrobenius p k a) := rfl

theorem frobeniusIterate_zero₂ (a : cyclotomicWittRing p k) : frobeniusIterate p k 0 a = a := rfl

theorem frobeniusIterate_teichmullerLift (hB : cyclotomicWittMapValues p k) (j : ℕ) (x : TiltIntegers p) :
    frobeniusIterate p k j (cyclotomicWittTeichmuller p k x) = cyclotomicWittTeichmuller p k (x ^ p ^ j) := by
  induction j generalizing x with
  | zero => rw [frobeniusIterate_zero₂, pow_zero, pow_one]
  | succ j ih => rw [frobeniusIterate_succ, hB.frobenius_teichmuller₈, ih, ← pow_mul, ← pow_succ']

theorem frobeniusIterate_pi (hB : cyclotomicWittMapValues p k) (j : ℕ) : frobeniusIterate p k j (cyclotomicWittRootSubOne p k) = cyclotomicWittRootSubOne p k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [frobeniusIterate_succ, frobenius_fixes_cyclotomicWittRootSubOne hB, ih]

theorem frobeniusIterate_act (hB : cyclotomicWittMapValues p k) (j : ℕ) (σ : padicInertiaSubgroup p) (a : cyclotomicWittRing p k) :
    frobeniusIterate p k j (cyclotomicWittAction p k σ a) = cyclotomicWittAction p k σ (frobeniusIterate p k j a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [frobeniusIterate_succ, ← hB.act_phi, ih, frobeniusIterate_succ]

theorem th_Fxi (hB : cyclotomicWittMapValues p k) (η₀ η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η₀ - 1) (j : ℕ) :
    cyclotomicWittTheta k η hη (frobeniusIterate p k j (cyclotomicWittXi k α)) = (η₀ - 1) ^ p ^ j - (η - 1) := by
  rw [cyclotomicWittXi, map_sub, frobeniusIterate_teichmullerLift hB, frobeniusIterate_pi hB, map_sub, hB.theta_teichmuller₂, theta_rootSubOne_eq_sub_one hB, map_pow,
    map_pow, hα]

theorem th_Fact (hB : cyclotomicWittMapValues p k) (η₀ η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1)))
    (α : TiltIntegers p) (hα : untiltHom p α ^ (p - 1) = η₀ - 1) (σ : padicInertiaSubgroup p) (hσ : σ • η₀ = η₀)
    (j : ℕ) : cyclotomicWittTheta k η hη (frobeniusIterate p k j (cyclotomicWittAction p k σ (cyclotomicWittXi k α))) =
      (η₀ - 1) ^ p ^ j - (η - 1) := by
  rw [frobeniusIterate_act hB, cyclotomicWittXi, map_sub, frobeniusIterate_teichmullerLift hB, frobeniusIterate_pi hB, map_sub, hB.actTeichmuller,
    cyclotomicWittAction_rootSubOne hB, map_sub, hB.theta_teichmuller₂, theta_rootSubOne_eq_sub_one hB, untiltHom_smul, map_pow, map_pow, hα,
    ← galoisRingEquivCp_apply, map_pow, map_sub, map_one, galoisRingEquivCp_apply, hσ]

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
