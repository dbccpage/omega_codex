import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.SharpReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.ExponentDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem coeff_mul_subst_eq_sum {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    (A G g : MvPowerSeries (Fin 1) K) (hg : constantCoeff g = 0) (l : ℕ) :
    coeff (Finsupp.single 0 l) (A * subst (fun _ : Fin 1 => g) G) =
      ∑ q ∈ range (l + 1), coeff (Finsupp.single 0 q) G *
        coeff (Finsupp.single 0 l) (A * g ^ q) := by
  rw [coeff_single_mul_eq_sum_antidiagonal]
  simp_rw [AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_subst_eq_sum_range hg, coeff_single_mul_eq_sum_antidiagonal]
  have hext : ∀ ij ∈ antidiagonal l,
      coeff (Finsupp.single 0 ij.1) A * ∑ q ∈ range (ij.2 + 1),
          coeff (Finsupp.single 0 q) G * coeff (Finsupp.single 0 ij.2) (g ^ q) =
        ∑ q ∈ range (l + 1), coeff (Finsupp.single 0 q) G *
          (coeff (Finsupp.single 0 ij.1) A * coeff (Finsupp.single 0 ij.2) (g ^ q)) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Finset.mul_sum]
    have hsub : range (ij.2 + 1) ⊆ range (l + 1) := by
      intro q hq
      rw [mem_range] at hq ⊢
      omega
    refine (Finset.sum_subset hsub ?_).trans ?_
    · intro q hq hq'
      simp only [mem_range, not_lt] at hq hq'
      rw [AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.coeff_single_pow_eq_zero_of_lt hg q ij.2 (by omega), mul_zero, mul_zero]
    · refine Finset.sum_congr rfl fun q _ => ?_
      ring
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

abbrev padicIntCoeHom (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem padicIntCoeHom_inj : Function.Injective (padicIntCoeHom p) := fun _ _ h => Subtype.ext h

theorem map_binomial_sub_one (a : ℤ_[p]) :
    MvPowerSeries.map (padicIntCoeHom p) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1) =
      padicBinomialSeries₂ (padicIntCoeHom p) a - 1 := by
  rw [map_sub, map_one]
  congr 1

theorem padicIntCoeHom_a (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p)
    (i j : Fin R) (l k : ℕ) :
    padicIntCoeHom p (cocycleMatrixPadicCoeff U σ i j l k) =
      coeff (Finsupp.single 0 l) (MvPowerSeries.map (padicIntCoeHom p) (U σ i j) *
        (padicBinomialSeries₂ (padicIntCoeHom p) (cyclotomicCharValue p σ) - 1) ^ k) := by
  unfold cocycleMatrixPadicCoeff
  rw [← coeff_map, map_mul, map_pow, cc_bin_map]

theorem map_binomialSubstPadicInt (a : ℤ_[p]) (G : padicIntSeries p) :
    MvPowerSeries.map (padicIntCoeHom p) (binomialSubstPadicInt p a G) =
      subst (fun _ : Fin 1 => padicBinomialSeries₂ (padicIntCoeHom p) a - 1)
        (MvPowerSeries.map (padicIntCoeHom p) G) := by
  unfold binomialSubstPadicInt
  rw [MvPowerSeries.map_subst (AbsoluteGrothendieck.SenOperatorRankOne.A.hasSubst_padicInt_binomial_sub_one p a)]
  simp only [map_binomial_sub_one]

theorem cocycleMatrixPadicCoeff_mul (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (H0 : Subgroup (padicInertiaSubgroup p))
    (hc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)))
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H0) (hτ : τ ∈ H0) (i j : Fin R) (l k : ℕ) :
    cocycleMatrixPadicCoeff U (σ * τ) i j l k =
      ∑ m, ∑ q ∈ range (l + 1), cocycleMatrixPadicCoeff U σ i m l q * cocycleMatrixPadicCoeff U τ m j q k := by
  apply padicIntCoeHom_inj
  set φ := padicIntCoeHom p
  set g : MvPowerSeries (Fin 1) ℚ_[p] := padicBinomialSeries₂ φ (cyclotomicCharValue p σ) - 1 with hg
  have hg0 : constantCoeff g = 0 := by
    rw [hg, map_sub, map_one, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.constantCoeff_padicBinomialSeries_eq_one, sub_self]
  have hS := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.hasSubst_padicBinomialSeries_sub_one φ (cyclotomicCharValue p σ)
  have hχ : cyclotomicCharValue p (σ * τ) = cyclotomicCharValue p τ * cyclotomicCharValue p σ := by
    simp [cyclotomicCharValue, mul_comm]
  have hP : padicBinomialSeries₂ φ (cyclotomicCharValue p (σ * τ)) - 1 =
      subst (fun _ : Fin 1 => g) (padicBinomialSeries₂ φ (cyclotomicCharValue p τ) - 1) := by
    rw [hχ, ← AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp.subst_padicBinomialSeries φ (cyclotomicCharValue p τ) (cyclotomicCharValue p σ), ← hg,
      ← MvPowerSeries.coe_substAlgHom hS, map_sub, map_one]
  rw [padicIntCoeHom_a, hc σ hσ τ hτ, hP, map_sum]
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RingHom.map_mul (MvPowerSeries.map φ), map_binomialSubstPadicInt]
  have e : MvPowerSeries.map φ (U σ i m) *
        subst (fun _ : Fin 1 => g) (MvPowerSeries.map φ (U τ m j)) *
        subst (fun _ : Fin 1 => g) (padicBinomialSeries₂ φ (cyclotomicCharValue p τ) - 1) ^ k =
      MvPowerSeries.map φ (U σ i m) * subst (fun _ : Fin 1 => g)
        (MvPowerSeries.map φ (U τ m j) * (padicBinomialSeries₂ φ (cyclotomicCharValue p τ) - 1) ^ k) := by
    rw [← MvPowerSeries.coe_substAlgHom hS, map_mul, map_pow, mul_assoc]
  rw [e, coeff_mul_subst_eq_sum _ _ g hg0 l, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [RingHom.map_mul φ, padicIntCoeHom_a, padicIntCoeHom_a, mul_comm]

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
