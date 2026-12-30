import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.BinomialQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.VectorNorms

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem lb_restr {r : ℝ} {f : MvPowerSeries (Fin 1) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    MvPowerSeries.IsRestricted (fun _ : Fin 1 => r) f := hf

theorem polyradiusGaussNorm_C_mul {r : ℝ} (hr0 : 0 < r) (c : ℂ_[p]) {f : MvPowerSeries (Fin 1) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (C c * f) = ‖c‖ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (fun _ => hr0) (MvPowerSeries.isRestricted_C _ c) hf,
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C]

theorem lb_gauss_add3 {r : ℝ} (hr0 : 0 < r) {a b d : MvPowerSeries (Fin 1) ℂ_[p]}
    (ha : a ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hb : b ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hd : d ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (a + b + d) ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) a +
      polyradiusGaussNorm (fun _ : Fin 1 => r) b + polyradiusGaussNorm (fun _ : Fin 1 => r) d := by
  have hrh : ∀ _ : Fin 1, (0 : ℝ) < r := fun _ => hr0
  have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrh (Subring.add_mem _ ha hb) hd
  have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrh ha hb
  have n1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) a
  have n2 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) b
  have n3 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) d
  refine h1.trans (max_le ?_ (by linarith))
  exact h2.trans (max_le (by linarith) (by linarith))

theorem lb_core {r : ℝ} (hr0 : 0 < r) (c : ℂ_[p]) (hc : c ≠ 0)
    (A S v w ρ : MvPowerSeries (Fin 1) ℂ_[p]) (hA : A ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hS : S ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hv : v ∈ tateAlgebraEqualRadius ℂ_[p] 1 r)
    (hw : w ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hρ : ρ ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (E W V : ℝ)
    (hE : polyradiusGaussNorm (fun _ : Fin 1 => r) (C c⁻¹ * (ρ - v) - w) ≤ E)
    (hW : polyradiusGaussNorm (fun _ : Fin 1 => r) w ≤ W) (hV : polyradiusGaussNorm (fun _ : Fin 1 => r) v ≤ V) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (C c⁻¹ * (A * ρ - X 0 * v) - (S * v + X 0 * w)) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (C c⁻¹ * (A - X 0) - S) * (V + ‖c‖ * (E + W)) +
        polyradiusGaussNorm (fun _ : Fin 1 => r) S * (‖c‖ * (E + W)) + r * E := by
  have hrh : ∀ _ : Fin 1, (0 : ℝ) < r := fun _ => hr0
  have hX : (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := lb_X_mem r
  have hCi : (C c⁻¹ : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    MvPowerSeries.isRestricted_C _ _
  have he : C c⁻¹ * (ρ - v) - w ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    Subring.sub_mem _ (Subring.mul_mem _ hCi (Subring.sub_mem _ hρ hv)) hw
  have hrv0 : ρ - v ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := Subring.sub_mem _ hρ hv
  have hCC : (C c : MvPowerSeries (Fin 1) ℂ_[p]) * C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hrv : ρ - v = C c * ((C c⁻¹ * (ρ - v) - w) + w) := by
    linear_combination (-(ρ - v)) * hCC
  have hB : C c⁻¹ * (A - X 0) - S ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    Subring.sub_mem _ (Subring.mul_mem _ hCi (Subring.sub_mem _ hA hX)) hS
  have hN : C c⁻¹ * (A * ρ - X 0 * v) - (S * v + X 0 * w) =
      (C c⁻¹ * (A - X 0) - S) * ρ + S * (ρ - v) + X 0 * (C c⁻¹ * (ρ - v) - w) := by ring
  rw [hN]
  have hG := lb_gauss_add3 hr0 (Subring.mul_mem _ hB hρ) (Subring.mul_mem _ hS hrv0)
    (Subring.mul_mem _ hX he)
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrh hB hρ, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrh hS hrv0,
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul hrh hX he, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X hrh] at hG
  have hew : polyradiusGaussNorm (fun _ : Fin 1 => r) ((C c⁻¹ * (ρ - v) - w) + w) ≤ E + W := by
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrh he hw
    have n1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) (C c⁻¹ * (ρ - v) - w)
    have n2 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) w
    exact this.trans (max_le (by linarith) (by linarith))
  have hgrv : polyradiusGaussNorm (fun _ : Fin 1 => r) (ρ - v) ≤ ‖c‖ * (E + W) := by
    rw [hrv, polyradiusGaussNorm_C_mul hr0 c (Subring.add_mem _ he hw)]
    exact mul_le_mul_of_nonneg_left hew (norm_nonneg _)
  have hgρ : polyradiusGaussNorm (fun _ : Fin 1 => r) ρ ≤ V + ‖c‖ * (E + W) := by
    have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_add_le_max hrh hv hrv0
    rw [add_sub_cancel] at h
    have n1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) v
    have n2 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) (ρ - v)
    exact h.trans (max_le (by linarith) (by linarith))
  have n0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) (C c⁻¹ * (A - X 0) - S)
  have nS := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r) S
  refine hG.trans ?_
  gcongr

theorem lb_act_mul (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) (f g : (rankOneBaseCp p).PS) :
    (multFormalGroupFunctions p hp3).act σ (f * g) = (multFormalGroupFunctions p hp3).act σ f * (multFormalGroupFunctions p hp3).act σ g :=
  map_mul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ) f g

theorem lb_act_X (hp3 : 3 ≤ p) (σ : padicInertiaSubgroup p) :
    (multFormalGroupFunctions p hp3).act σ (multFormalGroupCoord p) =
      (padicBinomialSeries₂ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 : MvPowerSeries (Fin 1) ℂ_[p]) := by
  show AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ (X 0) = _
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries_apply, map_X]
  exact subst_X (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.hasSubst_complexPadic_binomial_sub_one p _) _

theorem act_multFormalGroupCoord_mul (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) (v : Fin R → (rankOneBaseCp p).PS) :
    senSemilinearAction p hp3 U σ (fun i => multFormalGroupCoord p * v i) =
      fun i => (multFormalGroupFunctions p hp3).act σ (multFormalGroupCoord p) * senSemilinearAction p hp3 U σ v i := by
  funext i
  simp only [senSemilinearAction, Matrix.mulVec, dotProduct, lb_act_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
