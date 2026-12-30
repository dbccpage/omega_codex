import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.PureWeightSpan

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem u_const (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (l : Fin e) :
    constantCoeff (u l) = 0 := by
  have := constantCoeff_append_coordinates hHT hL (Fin.natAdd (d + 1) l)
  rwa [Fin.append_right] at this

theorem constantCoeff_sum_C_mul_eq_zero {n h : ℕ} (a : Fin n → ℂ_[p]) {f : Fin n → padicComplexPowerSeries p h} (hf : ∀ j, constantCoeff (f j) = 0) :
    constantCoeff (∑ j, C (a j) * f j) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_mul, hf, mul_zero]

theorem sum_C_mul_log_eq_sum_coordinates (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (y : Fin (d + 1 + e) → ℤ_[p]) :
    ∑ i, C ((rankOneBaseCp p).ι (y i)) * logOneAddX₂ p i =
      ∑ j, C (c j (toV p y)) * t j + ∑ l, C (up l (toV p y)) * u l := by
  have h1 : ∀ j, c j (toV p y) = ∑ i, (rankOneBaseCp p).ι (y i) * c j (Pi.single i 1) :=
    fun j => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hHT.2.2.1 j) (toV p y)
  have h2 : ∀ l, up l (toV p y) = ∑ i, (rankOneBaseCp p).ι (y i) * up l (Pi.single i 1) :=
    fun l => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (up l) (hHT.2.2.2.1 l) (toV p y)
  have h3 : ∀ i, logOneAddX₂ p i = ∑ j, C (c j (Pi.single i 1)) * t j + ∑ l, C (up l (Pi.single i 1)) * u l := hL
  simp only [h1, h2, h3, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  congr 1 <;> exact Finset.sum_comm

theorem exp_factor_mul_map_th_eq (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (y : Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p])
    (hy : ∀ j, c j (toV p y) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • a j - a j) :
    semilinearSeriesAction₂ p act σ (formalSeriesExp (∑ j, C (-a j) * t j)) * MvPowerSeries.map (rankOneBaseCp p).ι (th p y) =
      formalSeriesExp (∑ j, C (-a j) * t j) * formalSeriesExp (∑ l, C (up l (toV p y)) * u l) := by
  have ht := constantCoeff_th_coordinate hHT hL
  have hA : semilinearSeriesAction₂ p act σ (∑ j, C (-a j) * t j) =
      ∑ j, C (-((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • a j)) * t j := by
    rw [actA_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : σ • (-a j) = -(σ • a j) := smul_neg (σ : padicInertiaSubgroup p) (a j)
    rw [seriesAction_mul, seriesAction_C₂, (action_logarithmSolution_eq_cyclotomic hHT hL σ hσ).1 j, hn, map_neg, map_neg, map_mul]
    ring
  rw [seriesAction_formalSeriesExp act σ (constantCoeff_sum_C_mul_eq_zero _ ht), hA, map_th_eq_formalSeriesExp_sum_log,
    ← formalSeriesExp_add (constantCoeff_sum_C_mul_eq_zero _ ht) (constantCoeff_sum_C_mul_eq_zero _ constantCoeff_log_coordinate),
    ← formalSeriesExp_add (constantCoeff_sum_C_mul_eq_zero _ ht) (constantCoeff_sum_C_mul_eq_zero _ (u_const hHT hL)), sum_C_mul_log_eq_sum_coordinates hHT hL, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hy, map_sub, map_neg, map_neg]
  ring

theorem E_lin_t (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (a : Fin (d + 1) → ℂ_[p]) :
    senDerivation₂ p d e c t (∑ j, C (a j) * t j) = ∑ j, C (a j) * t j := by
  rw [senDerivation_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [senDerivation_mul, senDerivation_C, (derivation_E_logarithmSolution hHT hL).1 j, zero_mul, zero_add]

theorem E_lin_u (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (a : Fin e → ℂ_[p]) :
    senDerivation₂ p d e c t (∑ l, C (a l) * u l) = 0 := by
  rw [senDerivation_sum]
  exact Finset.sum_eq_zero fun l _ => by
    rw [senDerivation_mul, senDerivation_C, (derivation_E_logarithmSolution hHT hL).2 l, zero_mul, mul_zero, add_zero]

theorem monomial_invariant_and_length_le_order (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u) (L : List (Fin e)) :
    senDerivation₂ p d e c t (L.map u).prod = 0 ∧ (∀ σ ∈ act.G, semilinearSeriesAction₂ p act σ (L.map u).prod = (L.map u).prod) ∧
      ((L.length : ℕ) : ℕ∞) ≤ (L.map u).prod.order := by
  induction L with
  | nil =>
    refine ⟨?_, fun σ _ => ?_, by simp⟩
    · simpa using senDerivation_C c t 1
    · rw [← seriesInertiaActionRingHom_apply]; simp
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, fun σ hσ => ?_, ?_⟩
    · rw [senDerivation_mul, ih.1, (derivation_E_logarithmSolution hHT hL).2 l, zero_mul, mul_zero, add_zero]
    · rw [seriesAction_mul, ih.2.1 σ hσ, (action_logarithmSolution_eq_cyclotomic hHT hL σ hσ).2 l]
    · refine le_trans ?_ le_order_mul
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add (one_le_order_of_constantCoeff_eq_zero₃ (u_const hHT hL l)) ih.2.2

end
end AbsoluteGrothendieck.W71.Sn
