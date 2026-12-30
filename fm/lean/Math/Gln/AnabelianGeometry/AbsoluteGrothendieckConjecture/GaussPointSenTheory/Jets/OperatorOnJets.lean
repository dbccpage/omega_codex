import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficients

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}

theorem a_E_eq (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th f = ∑ i, ((1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j)) *
      pderiv (R := ℂ_[p]) i f := rfl

theorem a_mulVec_eq {R : ℕ} (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (l : Fin R) : (T0 *ᵥ v) l = ∑ j, T0 l j * v j := by
  rw [Matrix.mulVec, dotProduct]

theorem a_mulVec_mem {R : ℕ} {r : ℝ} {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) {v : Fin R → padicComplexPowerSeries p (d + 1 + e)}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) (l : Fin R) :
    (T0 *ᵥ v) l ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := by
  rw [a_mulVec_eq]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hT0 l j) (hv j)

theorem a_op_van (hHT : isHodgeTateDatum p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up th u)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {Hz : Subgroup (padicInertiaSubgroup p)}
    (hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p))) {n : ℕ} (hn : 1 ≤ n) {z : Fin (d + 1 + e) → ℂ_[p]}
    (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (hHz : ∀ σ ∈ Hz, σ ∈ congruenceLevelSet p act n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) {R k : ℕ}
    {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) {D : Fin R → padicComplexPowerSeries p (d + 1 + e)}
    (hD : ∀ i, D i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r)
    (hDk : ∀ l I, multiIndexTotalDegree I ≤ k → taylorCoeffAt z (D l) I = 0) (l : Fin R) (K : Fin (d + 1 + e) →₀ ℕ)
    (hK : multiIndexTotalDegree K ≤ k) :
    taylorCoeffAt z (senDerivation₂ p d e c th (D l) + (T0 *ᵥ D) l) K = 0 := by
  classical
  have hEd := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_senOperatorE_bounded_derivation hHT hL hr0 hr1
  have hth := (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.logCoordinates_mem_tateAlgebra hHT hL hr0 hr1).1
  set a : Fin (d + 1 + e) → padicComplexPowerSeries p (d + 1 + e) :=
    fun i => (1 + X i) * (∑ j, C (c j (Pi.single i 1)) * th j) with ha
  have hs : ∀ i, (∑ j, C (c j (Pi.single i 1)) * th j) ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
    fun i => Subring.sum_mem _ fun j _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (hth j)
  have h1X : ∀ i, (1 + X i : padicComplexPowerSeries p (d + 1 + e)) ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
    fun i => Subring.add_mem _ (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i)
  have ham : ∀ i, a i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun i => Subring.mul_mem _ (h1X i) (hs i)
  have ha0 : ∀ i, taylorCoeffAt z (a i) 0 = 0 := by
    intro i
    rw [ha, taylorCoeffAt_mul hr0 hzr (h1X i) (hs i), Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton,
      taylorCoeffAt_sum hr0 hzr _ _ (fun j _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (hth j))]
    simp only [taylorCoeffAt_C_mul]
    rw [Finset.sum_eq_zero fun j _ => by
      rw [a_th_z hHT hL hD0 hHzo hn hz hHz hr0 hr1 hzr j, mul_zero], mul_zero]
  have hdD : ∀ i, pderiv (R := ℂ_[p]) i (D l) ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
    fun i => a_pderiv_mem hr0 (hD l) i
  rw [taylorCoeffAt_add hr0 hzr (hEd.1 _ (hD l)) (a_mulVec_mem hT0 hD l)]
  have hE0 : taylorCoeffAt z (senDerivation₂ p d e c th (D l)) K = 0 := by
    rw [a_E_eq, taylorCoeffAt_sum hr0 hzr _ _ (fun i _ => Subring.mul_mem _ (ham i) (hdD i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [taylorCoeffAt_mul hr0 hzr (ham i) (hdD i)]
    refine Finset.sum_eq_zero fun q hq => ?_
    by_cases hq1 : q.1 = 0
    · rw [hq1, ha0, zero_mul]
    · have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have hdeg := multiIndexTotalDegree_add_eq q.1 q.2
      rw [hsum] at hdeg
      have hpos : multiIndexTotalDegree q.1 ≠ 0 := fun h0 => hq1 (eq_zero_of_multiIndexTotalDegree_eq_zero h0)
      have hdeg2 : multiIndexTotalDegree (q.2 + Finsupp.single i 1) ≤ k := by
        rw [multiIndexTotalDegree_add_eq, multiIndexTotalDegree_single]
        omega
      rw [taylorCoeffAt_pderiv hr0 hr1 hzr (hD l) i q.2, hDk l _ hdeg2, mul_zero, mul_zero]
  have hT : taylorCoeffAt z ((T0 *ᵥ D) l) K = 0 := by
    rw [a_mulVec_eq, taylorCoeffAt_sum hr0 hzr _ _
      (fun j _ => Subring.mul_mem _ (hT0 l j) (hD j))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [taylorCoeffAt_mul hr0 hzr (hT0 l j) (hD j)]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have hdeg := multiIndexTotalDegree_add_eq q.1 q.2
    rw [hsum] at hdeg
    rw [hDk j q.2 (by omega), mul_zero]
  rw [hE0, hT, add_zero]

theorem a_op_jet (hHT : isHodgeTateDatum p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up th u)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {Hz : Subgroup (padicInertiaSubgroup p)}
    (hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p))) {n : ℕ} (hn : 1 ≤ n) {z : Fin (d + 1 + e) → ℂ_[p]}
    (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (hHz : ∀ σ ∈ Hz, σ ∈ congruenceLevelSet p act n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) {R k : ℕ}
    {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) {v : Fin R → padicComplexPowerSeries p (d + 1 + e)}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) :
    jetCoeffsAt z k (fun l => senDerivation₂ p d e c th (v l) + (T0 *ᵥ v) l) =
      jetOperator c th z k T0 (jetCoeffsAt z k v) := by
  have hEd := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_senOperatorE_bounded_derivation hHT hL hr0 hr1
  set w : Fin R → padicComplexPowerSeries p (d + 1 + e) := jetPolynomial z (jetCoeffsAt z k v) with hwdef
  have hw : ∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun i => a_poly_mem r z _ i
  have hjw : jetCoeffsAt z k w = jetCoeffsAt z k v := a_jet_poly hr0 hr1 hzr _
  set D : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun i => v i - w i with hDdef
  have hD : ∀ i, D i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun i => Subring.sub_mem _ (hv i) (hw i)
  have hDk : ∀ l I, multiIndexTotalDegree I ≤ k → taylorCoeffAt z (D l) I = 0 := by
    intro l I hI
    have := congrFun hjw (l, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
    simp only [jetCoeffsAt] at this
    rw [hDdef, taylorCoeffAt_sub hr0 hzr (hv l) (hw l), this, sub_self]
  have hvw : ∀ i, v i = w i + D i := fun i => by rw [hDdef]; ring
  show _ = jetCoeffsAt z k (fun l => senDerivation₂ p d e c th (w l) + (T0 *ᵥ w) l)
  funext jK
  show taylorCoeffAt z (senDerivation₂ p d e c th (v jK.1) + (T0 *ᵥ v) jK.1) jK.2.1 =
    taylorCoeffAt z (senDerivation₂ p d e c th (w jK.1) + (T0 *ᵥ w) jK.1) jK.2.1
  have hsplit : senDerivation₂ p d e c th (v jK.1) + (T0 *ᵥ v) jK.1 =
      (senDerivation₂ p d e c th (w jK.1) + (T0 *ᵥ w) jK.1) +
        (senDerivation₂ p d e c th (D jK.1) + (T0 *ᵥ D) jK.1) := by
    have hv' : v = w + D := funext hvw
    rw [hv', Matrix.mulVec_add]
    simp only [Pi.add_apply]
    rw [hEd.2.1 _ (hw _) _ (hD _)]
    ring
  rw [hsplit, taylorCoeffAt_add hr0 hzr (Subring.add_mem _ (hEd.1 _ (hw _)) (a_mulVec_mem hT0 hw _))
    (Subring.add_mem _ (hEd.1 _ (hD _)) (a_mulVec_mem hT0 hD _)),
    a_op_van hHT hL hD0 hHzo hn hz hHz hr0 hr1 hzr hT0 hD hDk jK.1 jK.2.1
      (mem_multiIndicesDegreeLe_iff.1 jK.2.2), add_zero]

theorem a_ThA_add (hHT : isHodgeTateDatum p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {z : Fin (d + 1 + e) → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r) {R k : ℕ}
    {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (hT0 : ∀ i j, T0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r)
    (y y' : Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :
    jetOperator c th z k T0 (y + y') = jetOperator c th z k T0 y + jetOperator c th z k T0 y' := by
  have hEd := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_senOperatorE_bounded_derivation hHT hL hr0 hr1
  have hP : jetPolynomial z (y + y') = jetPolynomial z y + jetPolynomial z y' := by
    funext l
    simp only [jetPolynomial, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hm := a_poly_mem (R := R) (k := k) r z y
  have hm' := a_poly_mem (R := R) (k := k) r z y'
  funext jK
  show taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z (y + y') jK.1) +
      (T0 *ᵥ jetPolynomial z (y + y')) jK.1) jK.2.1 =
    taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z y jK.1) + (T0 *ᵥ jetPolynomial z y) jK.1) jK.2.1 +
    taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z y' jK.1) + (T0 *ᵥ jetPolynomial z y') jK.1) jK.2.1
  rw [← taylorCoeffAt_add hr0 hzr (Subring.add_mem _ (hEd.1 _ (hm _)) (a_mulVec_mem hT0 hm _))
    (Subring.add_mem _ (hEd.1 _ (hm' _)) (a_mulVec_mem hT0 hm' _))]
  congr 1
  rw [hP, Matrix.mulVec_add]
  simp only [Pi.add_apply]
  rw [hEd.2.1 _ (hm _) _ (hm' _)]
  ring

theorem a_ThA_smul (hHT : isHodgeTateDatum p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {z : Fin (d + 1 + e) → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r) {R k : ℕ}
    {T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}
    (a : ℂ_[p]) (y : Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) :
    jetOperator c th z k T0 (a • y) = a • jetOperator c th z k T0 y := by
  have hEd := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.log_senOperatorE_bounded_derivation hHT hL hr0 hr1
  have hP : jetPolynomial z (a • y) = fun l => C a * jetPolynomial z y l := by
    funext l
    simp only [jetPolynomial, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hm := a_poly_mem (R := R) (k := k) r z y
  have hT : T0 *ᵥ (fun l => C a * jetPolynomial z y l) = fun l => C a * (T0 *ᵥ jetPolynomial z y) l := by
    funext l
    rw [a_mulVec_eq, a_mulVec_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  funext jK
  show taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z (a • y) jK.1) +
      (T0 *ᵥ jetPolynomial z (a • y)) jK.1) jK.2.1 =
    a * taylorCoeffAt z (senDerivation₂ p d e c th (jetPolynomial z y jK.1) + (T0 *ᵥ jetPolynomial z y) jK.1) jK.2.1
  rw [hP, hT]
  simp only
  rw [hEd.2.2.1 a _ (hm _), ← mul_add, taylorCoeffAt_C_mul]

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
