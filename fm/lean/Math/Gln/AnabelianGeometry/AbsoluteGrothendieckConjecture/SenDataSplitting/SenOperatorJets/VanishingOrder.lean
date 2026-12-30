import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.Eigenvectors

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup
  MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def mvSeriesVanishesToOrder (k : ℕ) (f : padicComplexPowerSeries p h) : Prop := ∀ I, multiIndexTotalDegree I ≤ k → coeff I f = 0

theorem multiIndexTotalDegree_eq_degree₅ (I : Fin h →₀ ℕ) : multiIndexTotalDegree I = I.degree := by
  unfold multiIndexTotalDegree
  rfl

theorem mvSeriesVanishesToOrder_iff_le_order (k : ℕ) (f : padicComplexPowerSeries p h) : mvSeriesVanishesToOrder k f ↔ ((k + 1 : ℕ) : ℕ∞) ≤ f.order := by
  constructor
  · intro hf
    refine nat_le_order fun d hd => hf d ?_
    rw [multiIndexTotalDegree_eq_degree₅]; omega
  · intro hf I hI
    refine coeff_of_lt_order (lt_of_lt_of_le ?_ hf)
    rw [← multiIndexTotalDegree_eq_degree₅]
    exact_mod_cast Nat.lt_succ_of_le hI

theorem mvSeriesVanishesToOrder_mul_left (k : ℕ) (g f : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) : mvSeriesVanishesToOrder k (g * f) := by
  rw [mvSeriesVanishesToOrder_iff_le_order] at hf ⊢
  exact le_trans hf (le_trans le_add_self le_order_mul)

theorem mvSeriesVanishesToOrder_add (k : ℕ) (f g : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) (hg : mvSeriesVanishesToOrder k g) : mvSeriesVanishesToOrder k (f + g) := by
  intro I hI
  rw [map_add, hf I hI, hg I hI, add_zero]

theorem mvSeriesVanishesToOrder_sub (k : ℕ) (f g : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) (hg : mvSeriesVanishesToOrder k g) : mvSeriesVanishesToOrder k (f - g) := by
  intro I hI
  rw [map_sub, hf I hI, hg I hI, sub_zero]

theorem mvSeriesVanishesToOrder_sum (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → padicComplexPowerSeries p h) (hf : ∀ i, mvSeriesVanishesToOrder k (f i)) :
    mvSeriesVanishesToOrder k (∑ i ∈ s, f i) := by
  intro I hI
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => hf i I hI

theorem one_le_order_of_constantCoeff_eq_zero₃ {f : padicComplexPowerSeries p h} (hf : constantCoeff f = 0) : (1 : ℕ∞) ≤ f.order :=
  one_le_order_iff_constCoeff_eq_zero.mpr hf

theorem mvSeriesVanishesToOrder_subst (k : ℕ) {a : Fin h → padicComplexPowerSeries p h} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (f : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) : mvSeriesVanishesToOrder k (subst a f) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [mvSeriesVanishesToOrder_iff_le_order] at hf ⊢
  refine le_trans hf (le_trans ?_ (le_order_subst ha f))
  exact le_mul_of_one_le_left zero_le (le_iInf fun i => one_le_order_of_constantCoeff_eq_zero₃ (ha0 i))

theorem Z_actA (k : ℕ) (act : OpenInertiaAction p h) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) :
    mvSeriesVanishesToOrder k (semilinearSeriesAction₂ p act σ f) := by
  unfold semilinearSeriesAction₂
  refine mvSeriesVanishesToOrder_subst k (fun i => ?_) _ (fun I hI => ?_)
  · rw [constantCoeff_map, map_sub, map_one, map_prod,
      Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _, sub_self, map_zero]
  · change σ • coeff I f = 0
    rw [hf I hI]
    exact smul_zero (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)

theorem Z_pderiv (k : ℕ) (i : Fin h) (f : padicComplexPowerSeries p h) (hf : mvSeriesVanishesToOrder k f) :
    ((k : ℕ) : ℕ∞) ≤ (pderiv (R := ℂ_[p]) i f).order := by
  refine nat_le_order fun d hd => ?_
  rw [coeff_pderiv, hf _ ?_, zero_mul]
  rw [multiIndexTotalDegree_eq_degree₅, map_add, Finsupp.degree_single]
  omega

theorem constantCoeff_th_coordinate {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th u) (j : Fin (d + 1)) : constantCoeff (th j) = 0 := by
  rw [th_eq_logCoordinate_castAdd₂ hHT hL j, invMatrixLogCoordinate, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : constantCoeff (logOneAddX₂ p i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change logOneAddX₂ p i 0 = 0
    simp [logOneAddX₂]
  rw [map_mul, h0, mul_zero]

theorem mvSeriesVanishesToOrder_senDerivation {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up th u) (k : ℕ) (f : padicComplexPowerSeries p (d + 1 + e)) (hf : mvSeriesVanishesToOrder k f) :
    mvSeriesVanishesToOrder k (senDerivation₂ p d e c th f) := by
  unfold senDerivation₂
  refine mvSeriesVanishesToOrder_sum k _ _ fun i => ?_
  rw [mvSeriesVanishesToOrder_iff_le_order]
  have h1 : (1 : ℕ∞) ≤ ((1 + X i) * ∑ j, C (c j (Pi.single i 1)) * th j : padicComplexPowerSeries p (d + 1 + e)).order := by
    refine one_le_order_of_constantCoeff_eq_zero₃ ?_
    rw [map_mul, map_sum]
    rw [Finset.sum_eq_zero fun j _ => by rw [map_mul, constantCoeff_th_coordinate hHT hL j, mul_zero], mul_zero]
  refine le_trans ?_ le_order_mul
  have h2 := Z_pderiv k i f hf
  calc ((k + 1 : ℕ) : ℕ∞) = 1 + (k : ℕ∞) := by push_cast; ring
    _ ≤ _ := add_le_add h1 h2

theorem Z_mulVec {R : ℕ} (k : ℕ) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (v : Fin R → padicComplexPowerSeries p h)
    (hv : ∀ r, mvSeriesVanishesToOrder k (v r)) (r : Fin R) : mvSeriesVanishesToOrder k (T.mulVec v r) := by
  simp only [Matrix.mulVec, dotProduct]
  exact mvSeriesVanishesToOrder_sum k _ _ fun l => mvSeriesVanishesToOrder_mul_left k _ _ (hv l)

theorem Z_actV {R : ℕ} (k : ℕ) (act : OpenInertiaAction p h) (U : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) (v : Fin R → padicComplexPowerSeries p h) (hv : ∀ r, mvSeriesVanishesToOrder k (v r)) (r : Fin R) :
    mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ v r) :=
  Z_mulVec k _ _ (fun l => Z_actA k act σ _ (hv l)) r

theorem taylorCoeffAt_zero_eq_coeff (f : padicComplexPowerSeries p h) (I : Fin h →₀ ℕ) : taylorCoeffAt (0 : Fin h → ℂ_[p]) f I = coeff I f := by
  unfold taylorCoeffAt
  rw [tsum_eq_single I]
  · simp
  · intro J hJ
    obtain ⟨i, hi⟩ : ∃ i, J i ≠ I i := by
      by_contra hc
      push Not at hc
      exact hJ (Finsupp.ext hc)
    by_cases hle : I i ≤ J i
    · have hpos : 0 < J i - I i := by omega
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hpos.ne']), mul_zero]
    · have : (J i).choose (I i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [this]), mul_zero]

theorem mvSeriesVanishesToOrder_sub_jetPolynomial {R : ℕ} (k m : ℕ) (v : Fin R → padicComplexPowerSeries p h) :
    (∀ r, jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k v) r ∈ tateAlgebraEqualRadius ℂ_[p] h (AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p m)) ∧
    ∀ r, mvSeriesVanishesToOrder k (v r - jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k v) r) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  refine ⟨fun r => a_poly_mem _ _ _ r, fun r I hI => ?_⟩
  have h1 := congrFun (a_jet_poly (p := p) hr0 hr1 (z := (0 : Fin h → ℂ_[p]))
    (fun i => by simp [hr0.le]) (jetCoeffsAt 0 k v)) (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
  simp only [jetCoeffsAt, taylorCoeffAt_zero_eq_coeff] at h1
  rw [map_sub, h1, sub_self]

end
end AbsoluteGrothendieck.W71.Sn
