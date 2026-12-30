import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

namespace AbsoluteGrothendieck.SenOperatorRankOne.A
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def chiCongruenceSubgroupAtEveryPrime (m : ℕ) : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) where
  carrier := {σ | isOneModPow p m (cyclotomicCharPadicInt p σ)}
  one_mem' := by simp [isOneModPow, cyclotomicCharPadicInt]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, cyclotomicCharPadicInt_mul] at *
    have : cyclotomicCharPadicInt p a * cyclotomicCharPadicInt p b - 1 =
        cyclotomicCharPadicInt p a * (cyclotomicCharPadicInt p b - 1) + (cyclotomicCharPadicInt p a - 1) := by ring
    rw [isOneModPow, this]
    exact dvd_add (Dvd.dvd.mul_left hb _) ha
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have hu : cyclotomicCharPadicInt p a⁻¹ * cyclotomicCharPadicInt p a = 1 := by
      rw [← cyclotomicCharPadicInt_mul, inv_mul_cancel]; simp [cyclotomicCharPadicInt]
    have : cyclotomicCharPadicInt p a⁻¹ - 1 = -(cyclotomicCharPadicInt p a⁻¹ * (cyclotomicCharPadicInt p a - 1)) := by
      rw [mul_sub, hu]; ring
    rw [isOneModPow, this]
    exact (Dvd.dvd.mul_left ha _).neg_right

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
