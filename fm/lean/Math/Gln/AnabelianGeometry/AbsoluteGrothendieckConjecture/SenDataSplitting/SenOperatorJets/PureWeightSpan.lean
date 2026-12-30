import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.EquivariantMapCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.WeightExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FormalExponential

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pure_weight_jet_family (hp3 : 3 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ) :
    ∃ (Hz : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (M : Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : Fin N → ℕ),
      IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ Hz, ∀ l r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ (M l) r - C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * M l r)) ∧
      (∀ l r, mvSeriesVanishesToOrder k ((senDerivation₂ p d e c t (M l r) + T.mulVec (M l) r) - C ((w l : ℕ) : ℂ_[p]) * M l r)) ∧
      ∀ x : Fin R → padicComplexPowerSeries p (d + 1 + e), ∃ a : Fin N → ℂ_[p], ∀ r, mvSeriesVanishesToOrder k (x r - ∑ l, C (a l) * M l r) := by
  classical
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨Hz, hHzo, -, -, Nk, Kk, cc, mm, w, -, heigJ, hspanJ⟩ :=
    hGal.2.2.2.2 (0 + 1) (0 : Fin (d + 1 + e) → ℂ_[p]) (fun i => by simp) k
  set M : Fin Nk → Fin R → padicComplexPowerSeries p (d + 1 + e) :=
    fun l r => ∑ q, C (cc l q) * MvPowerSeries.map (rankOneBaseCp p).ι (mm l q r) with hMdef
  have hMσ : ∀ σ ∈ Hz, ∀ l r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ (M l) r -
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * M l r) := by
    intro σ hσ l r' J hJ
    have hE := congrFun (congrFun (heigJ σ hσ l) r') J
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hJ, integral_taylor_zero_eq_iota_coeff] at hE
    rw [map_sub, coeff_C_mul, sub_eq_zero, hMdef, vectorAction_sum_C_mul]
    simp only [semilinearVectorAction_map_iota, map_sum, coeff_C_mul, coeff_map]
    exact hE
  refine ⟨Hz, Nk, M, w, hHzo, hMσ, fun l r' J hJ => ?_, fun x => ?_⟩
  · have hyp : ∀ σ ∈ Hz, ∀ r I, multiIndexTotalDegree I ≤ k → coeff I (semilinearVectorAction₂ p act U σ (M l) r) =
        chi p (σ : padicAbsGaloisGroup p) ^ ((w l : ℕ) : ℤ) * coeff I (M l r) := by
      intro σ hσ r I hI
      rw [Z_coeff_eq k (hMσ σ hσ l r) hI, coeff_C_mul, zpow_natCast, chi_inertia_eq_iota_chi]
    have := thetaEigenvalueOnJets_at_one hp3 d e R act c up U T ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ Hz (M l) (w l) k hHzo
      hyp t u hL r' J hJ
    rw [map_sub, coeff_C_mul, this]
    push_cast
    ring
  · set J0 : Fin R → (Fin (d + 1 + e) →₀ ℕ) → ℂ_[p] := fun r' I' =>
      if multiIndexTotalDegree I' ≤ k then coeff I' (x r') else 0 with hJ0
    have hsupp : ∀ r' I', k < multiIndexTotalDegree I' → J0 r' I' = 0 := fun r' I' hI' => by
      simp [hJ0, not_le.2 hI']
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspanJ J0 hsupp)
    refine ⟨a, fun r' I' hI' => ?_⟩
    have := congrFun (congrFun ha r') I'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hI', integral_taylor_zero_eq_iota_coeff, hJ0] at this
    rw [map_sub, sub_eq_zero, ← this, hMdef]
    simp only [map_sum, coeff_C_mul, coeff_map]

def vectorsVanishingToOrder (h R k : ℕ) : Submodule ℂ_[p] (Fin R → padicComplexPowerSeries p h) where
  carrier := {x | ∀ r, mvSeriesVanishesToOrder k (x r)}
  add_mem' := fun hx hy r => mvSeriesVanishesToOrder_add k _ _ (hx r) (hy r)
  zero_mem' := fun _ _ _ => map_zero _
  smul_mem' := fun a x hx r => by
    rw [Pi.smul_apply, smul_eq_C_mul]
    exact mvSeriesVanishesToOrder_mul_left k _ _ (hx r)

def senThetaOperator {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) :
    (Fin R → padicComplexPowerSeries p (d + 1 + e)) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p (d + 1 + e)) where
  toFun x := fun r => senDerivation₂ p d e c t (x r) + T.mulVec x r
  map_add' x y := by
    funext r
    simp only [Pi.add_apply, Matrix.mulVec_add, senDerivation₂, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    funext r
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, senDerivation_mul, senDerivation_C, Matrix.mulVec, dotProduct,
      mul_add, Finset.mul_sum, zero_mul, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

theorem senThetaOperator_smul {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (F : padicComplexPowerSeries p (d + 1 + e)) (x : Fin R → padicComplexPowerSeries p (d + 1 + e)) (r : Fin R) :
    senThetaOperator c t T (F • x) r = senDerivation₂ p d e c t F * x r + F * senThetaOperator c t T x r := by
  show senDerivation₂ p d e c t (F * x r) + T.mulVec (F • x) r = _ + F * (senDerivation₂ p d e c t (x r) + T.mulVec x r)
  rw [senDerivation_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem vectorAction_smul {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (F : padicComplexPowerSeries p h) (x : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act U σ (F • x) = semilinearSeriesAction₂ p act σ F • semilinearVectorAction₂ p act U σ x := by
  unfold semilinearVectorAction₂
  rw [← Matrix.mulVec_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, seriesAction_mul]

theorem smul_eq_C_smul_vector {h R : ℕ} (a : ℂ_[p]) (x : Fin R → padicComplexPowerSeries p h) : a • x = (C a : padicComplexPowerSeries p h) • x := by
  funext r
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_C_mul, smul_eq_mul]

theorem senThetaOperator_sub_smul_mem_vanishing (hp3 : 3 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (w : ℤ) (x : Fin R → padicComplexPowerSeries p (d + 1 + e))
    (hx : ∀ σ ∈ H, senThetaOperator c t T (semilinearVectorAction₂ p act U σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) -
      (w : ℂ_[p]) • (semilinearVectorAction₂ p act U σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) ∈ vectorsVanishingToOrder (d + 1 + e) R k) :
    senThetaOperator c t T x - (w : ℂ_[p]) • x ∈ vectorsVanishingToOrder (d + 1 + e) R k := by
  obtain ⟨Hz, N, M, wt, hHz, h1, h2, h3⟩ := exists_pure_weight_jet_family hp3 hB hL k
  have hH' : IsOpen ((H ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHz
  refine weight_of_weight_modulo_weight_vectors (by omega) (vectorsVanishingToOrder (d + 1 + e) R k) hH'
    (fun σ => AddMonoidHom.ofMapSub (semilinearVectorAction₂ p act U σ) fun a b => (actV_sub act U σ a b).symm)
    (fun σ _ a y => ?_) (fun σ _ y hy r => Z_actV k act U σ y hy r) (senThetaOperator c t T)
    (fun y hy r => mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hy r)) (Z_mulVec k T y hy r)) M wt
    (fun σ hσ l r => ?_) (fun l r => ?_) (fun y => ?_) w x (fun σ hσ => hx σ hσ.1)
  · show semilinearVectorAction₂ p act U σ (a • y) = (σ • a) • semilinearVectorAction₂ p act U σ y
    rw [smul_eq_C_smul_vector, vectorAction_smul, seriesAction_C₂, ← smul_eq_C_smul_vector]
  · rw [smul_eq_C_smul_vector]
    exact h1 σ hσ.2 l r
  · rw [smul_eq_C_smul_vector]
    exact h2 l r
  · obtain ⟨a, ha⟩ := h3 y
    refine ⟨a, fun r => ?_⟩
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]
    exact ha r

end
end AbsoluteGrothendieck.W71.Sn
