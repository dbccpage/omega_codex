import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem hasSubst_padicInt_binomial_sub_one (a : ℤ_[p]) :
    MvPowerSeries.HasSubst (fun _ : Fin 1 => (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1 : padicIntSeries p)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by
    rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]
    simp

theorem cocycleVectorAction_map (hp3 : 3 ≤ p) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (f : padicIntSeries p) :
    (multFormalGroupFunctions p hp3).act σ (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι (binomialSubstPadicInt p (cyclotomicCharPadicInt p σ) f) := by
  show formalActionOnSeries (padicComplexGaloisData p) σ (MvPowerSeries.map (rankOneBaseCp p).ι f) = _
  rw [formalActionOnSeries_apply]
  have hfix : MvPowerSeries.map (MulSemiringAction.toRingHom _ ℂ_[p] σ)
      (MvPowerSeries.map (rankOneBaseCp p).ι f) = MvPowerSeries.map (rankOneBaseCp p).ι f := by
    ext I
    simp only [coeff_map, MulSemiringAction.toRingHom_apply]
    exact ι_fix _ σ _
  rw [hfix]
  show MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharPadicInt p σ) - 1)
      (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p]) =
    (MvPowerSeries.map (rankOneBaseCp p).ι
      (MvPowerSeries.subst (fun _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (cyclotomicCharPadicInt p σ) - 1) f) :
        MvPowerSeries (Fin 1) ℂ_[p])
  refine Eq.trans ?_ (map_subst (hasSubst_padicInt_binomial_sub_one p (cyclotomicCharPadicInt p σ))
    (h := (rankOneBaseCp p).ι) f).symm
  congr 1
  funext i
  rw [map_sub, map_one]
  congr 1

theorem cyclotomicCharPadicInt_mul (σ τ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) :
    cyclotomicCharPadicInt p (σ * τ) = cyclotomicCharPadicInt p σ * cyclotomicCharPadicInt p τ := by
  simp [cyclotomicCharPadicInt]

theorem cocycleBaseChangeCp_mul (hp3 : 3 ≤ p) {R m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) (σ τ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)
    (hσ : isOneModPow p m0 (cyclotomicCharPadicInt p σ)) (hτ : isOneModPow p m0 (cyclotomicCharPadicInt p τ)) :
    cocycleBaseChangeCp p U (cyclotomicCharPadicInt p (σ * τ)) =
      cocycleBaseChangeCp p U (cyclotomicCharPadicInt p σ) * (cocycleBaseChangeCp p U (cyclotomicCharPadicInt p τ)).map ((multFormalGroupFunctions p hp3).act σ) := by
  rw [cyclotomicCharPadicInt_mul, cocycleBaseChangeCp, hG.2.2.1 _ _ hσ hτ]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, cocycleBaseChangeCp]
  show (MvPowerSeries.map (rankOneBaseCp p).ι (∑ k, U (cyclotomicCharPadicInt p σ) i k *
      binomialSubstPadicInt p (cyclotomicCharPadicInt p σ) (U (cyclotomicCharPadicInt p τ) k j)) : MvPowerSeries (Fin 1) ℂ_[p]) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) rfl (cocycleVectorAction_map p hp3 σ _).symm

theorem isOneModPow_iff_mem_closedBall (m : ℕ) (a : ℤ_[p]) :
    isOneModPow p m a ↔ a ∈ Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]
  rfl

theorem gam_open (m : ℕ) : IsOpen {σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p | isOneModPow p m (cyclotomicCharPadicInt p σ)} := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
    (zpow_pos hp (-(m : ℤ))).ne').preimage (rankOneBaseCp p).chi_cont
  convert h using 1
  ext σ
  exact isOneModPow_iff_mem_closedBall p m _

def chiCongruenceSubgroup (m : ℕ) : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) where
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
