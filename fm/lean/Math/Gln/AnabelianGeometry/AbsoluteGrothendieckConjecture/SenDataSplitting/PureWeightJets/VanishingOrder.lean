import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.VanishingOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SemilinearMaps

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

def seriesVanishesToOrder (k : ℕ) (f : PowerSeries CC) : Prop := ∀ i ≤ k, PowerSeries.coeff i f = 0

theorem vanishingCoeffs_add {k : ℕ} {f g : PowerSeries CC} (hf : seriesVanishesToOrder k f) (hg : seriesVanishesToOrder k g) : seriesVanishesToOrder k (f + g) :=
  fun i hi => by rw [map_add, hf i hi, hg i hi, add_zero]

theorem vanishingCoeffs_sub {k : ℕ} {f g : PowerSeries CC} (hf : seriesVanishesToOrder k f) (hg : seriesVanishesToOrder k g) : seriesVanishesToOrder k (f - g) :=
  fun i hi => by rw [map_sub, hf i hi, hg i hi, sub_zero]

theorem vanishingCoeffs_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → PowerSeries CC) (hf : ∀ i, seriesVanishesToOrder k (f i)) :
    seriesVanishesToOrder k (∑ i ∈ s, f i) := fun i hi => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => hf j i hi

theorem vanishingCoeffs_mul_left {k : ℕ} (g : PowerSeries CC) {f : PowerSeries CC} (hf : seriesVanishesToOrder k f) : seriesVanishesToOrder k (g * f) := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hf x.2 (by omega), mul_zero]

theorem vanishingCoeffs_semilinearMap {k : ℕ} (σ : CC →+* CC) (χ : CC) {f : PowerSeries CC} (hf : seriesVanishesToOrder k f) :
    seriesVanishesToOrder k (rescaleMapHom σ χ f) :=
  fun i hi => by rw [A_coeff, hf i hi, map_zero, mul_zero]

theorem vanishingCoeffs_X_mul_derivative {k : ℕ} {f : PowerSeries CC} (hf : seriesVanishesToOrder k f) :
    seriesVanishesToOrder k (PowerSeries.X * PowerSeries.derivative (R := CC) f) := by
  intro i hi
  cases i with
  | zero => exact PowerSeries.coeff_zero_X_mul _
  | succ j => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, hf (j + 1) hi, zero_mul]

theorem onS_Z {h k : ℕ} (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {f : padicComplexPowerSeries p h} (hf : mvSeriesVanishesToOrder k f) :
    seriesVanishesToOrder k (onS io β f) := by
  have ho : ((k + 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.map io f).order := by
    refine MvPowerSeries.nat_le_order fun d hd => ?_
    rw [MvPowerSeries.coeff_map, hf d (by rw [multiIndexTotalDegree_eq_degree₅]; omega), map_zero]
  have hs : ((k + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (σ := Unit) (onS io β f) := by
    refine le_trans ho (le_trans ?_ (MvPowerSeries.le_order_subst (hasSubst_es_single_sub_one β) _))
    refine le_mul_of_one_le_left zero_le (le_iInf fun i => ?_)
    exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_es_sub_one _)
  intro i hi
  change MvPowerSeries.coeff (Finsupp.single () i) (onS io β f) = 0
  refine MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le ?_ hs)
  rw [Finsupp.degree_single]
  exact_mod_cast Nat.lt_succ_of_le hi

def vectorJetTruncation (k : ℕ) {R : ℕ} : (Fin R → PowerSeries CC) →ₗ[CC] (Fin R × Fin (k + 1) → CC) where
  toFun f ri := PowerSeries.coeff (ri.2 : ℕ) (f ri.1)
  map_add' f g := by funext ri; simp
  map_smul' a f := by funext ri; simp

theorem vectorJetTruncation_eq_of_seriesVanishesToOrder {k R : ℕ} {f g : Fin R → PowerSeries CC} (hfg : ∀ r, seriesVanishesToOrder k (f r - g r)) :
    vectorJetTruncation k f = vectorJetTruncation k g := by
  funext ri
  have h1 := hfg ri.1 ri.2 (Nat.lt_succ_iff.mp ri.2.2)
  rw [map_sub, sub_eq_zero] at h1
  exact h1

theorem vanishingCoeffs_sub_of_truncation_eq {k R : ℕ} {f g : Fin R → PowerSeries CC} (hfg : vectorJetTruncation k f = vectorJetTruncation k g) (r : Fin R) :
    seriesVanishesToOrder k (f r - g r) := by
  intro i hi
  have h1 := congrFun hfg (r, ⟨i, Nat.lt_succ_of_le hi⟩)
  rw [map_sub, sub_eq_zero]
  exact h1

theorem Th_Z {k R : ℕ} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {f : Fin R → PowerSeries CC}
    (hf : ∀ r, seriesVanishesToOrder k (f r)) (r : Fin R) : seriesVanishesToOrder k (ThetaConnection T f r) := by
  show seriesVanishesToOrder k (PowerSeries.X * PowerSeries.derivative (R := CC) (f r) + T.mulVec f r)
  refine vanishingCoeffs_add (vanishingCoeffs_X_mul_derivative (hf r)) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact vanishingCoeffs_sum k _ _ fun l => vanishingCoeffs_mul_left _ (hf l)

theorem Th_apply_sub_Th_apply {R : ℕ} (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (f g : Fin R → PowerSeries CC)
    (r : Fin R) : ThetaConnection T f r - ThetaConnection T g r = ThetaConnection T (f - g) r := by
  simp only [ThetaConnection, Pi.sub_apply, map_sub, Matrix.mulVec_sub]
  ring

def semilinearMatrixAction₃ {R : ℕ} (W : Matrix (Fin R) (Fin R) (PowerSeries CC)) (σ : CC →+* CC) (χ : CC)
    (f : Fin R → PowerSeries CC) : Fin R → PowerSeries CC := fun r => ∑ l, W r l * rescaleMapHom σ χ (f l)

theorem seriesVanishesToOrder_semilinearMatrixAction {k R : ℕ} (W : Matrix (Fin R) (Fin R) (PowerSeries CC)) (σ : CC →+* CC) (χ : CC)
    {f : Fin R → PowerSeries CC} (hf : ∀ r, seriesVanishesToOrder k (f r)) (r : Fin R) : seriesVanishesToOrder k (semilinearMatrixAction₃ W σ χ f r) :=
  vanishingCoeffs_sum k _ _ fun l => vanishingCoeffs_mul_left _ (vanishingCoeffs_semilinearMap σ χ (hf l))

theorem semilinearMatrixAction_sub {R : ℕ} (W : Matrix (Fin R) (Fin R) (PowerSeries CC)) (σ : CC →+* CC) (χ : CC)
    (f g : Fin R → PowerSeries CC) (r : Fin R) :
    semilinearMatrixAction₃ W σ χ f r - semilinearMatrixAction₃ W σ χ g r = semilinearMatrixAction₃ W σ χ (f - g) r := by
  simp only [semilinearMatrixAction₃, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem semilinearMatrixAction_sum_C_mul {R : ℕ} {ι : Type} [Fintype ι] (W : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (σ : CC →+* CC) (χ : CC) (lam : ι → CC) (X : ι → Fin R → PowerSeries CC) (r : Fin R) :
    semilinearMatrixAction₃ W σ χ (fun r => ∑ t, PowerSeries.C (lam t) * X t r) r =
      ∑ t, PowerSeries.C (σ (lam t)) * semilinearMatrixAction₃ W σ χ (X t) r := by
  simp only [semilinearMatrixAction₃, map_sum, map_mul, rescaleMapHom_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring

end
end AbsoluteGrothendieck.W71.Js
