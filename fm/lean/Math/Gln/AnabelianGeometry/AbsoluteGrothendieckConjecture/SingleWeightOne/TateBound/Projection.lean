import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.Frames
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.DerivativeFromBasis

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

abbrev monomialIndexType (h : ℕ) : Type := Fin 1 × (Fin h →₀ ℕ)

def scaledAugmentationCoeff {h : ℕ} (ν : ℕ) (c : ℂ_[p]) (x : monomialIndexType h) (b : LatticeModPrimePow p h ν) : ℂ_[p] :=
  (c ^ x.2.degree)⁻¹ * (rankOneBaseCp p).ι (augmentationMonomialCoeff p ν x.2 b)

def projToFiniteQuotientFun {h : ℕ} (ν : ℕ) (c : ℂ_[p]) (v : monomialIndexType h → ℂ_[p]) (b : LatticeModPrimePow p h ν) : ℂ_[p] :=
  ∑' x, v x * scaledAugmentationCoeff ν c x b

theorem scaledAugmentationCoeff_le (hKB : augmentationCoeffBound p) {h ν : ℕ} {c : ℂ_[p]} (hc0 : c ≠ 0)
    (hc : (p : ℝ) ^ (-(1 / (p : ℝ) ^ ν)) ≤ ‖c‖) (x : monomialIndexType h) (b : LatticeModPrimePow p h ν) :
    ‖scaledAugmentationCoeff ν c x b‖ ≤ (p : ℝ) ^ h := by
  unfold scaledAugmentationCoeff
  rw [norm_mul, norm_inv, norm_pow, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have h1 := hKB h ν x.2 b
  set ρ' := (p : ℝ) ^ (-(1 / (p : ℝ) ^ ν)) with hρ'
  have hρ0 : 0 ≤ ρ' := by positivity
  have hpow : ρ' ^ x.2.degree ≤ ‖c‖ ^ x.2.degree := pow_le_pow_left₀ hρ0 hc _
  have hcd : 0 < ‖c‖ ^ x.2.degree := pow_pos hcpos _
  calc (‖c‖ ^ x.2.degree)⁻¹ * ‖augmentationMonomialCoeff p ν x.2 b‖
      ≤ (‖c‖ ^ x.2.degree)⁻¹ * ((p : ℝ) ^ h * ρ' ^ x.2.degree) := by gcongr
    _ = (p : ℝ) ^ h * (ρ' ^ x.2.degree / ‖c‖ ^ x.2.degree) := by ring
    _ ≤ (p : ℝ) ^ h * 1 := by
        gcongr
        exact (div_le_one hcd).mpr hpow
    _ = (p : ℝ) ^ h := mul_one _

theorem projToFiniteQuotientFun_summable {h ν : ℕ} {c : ℂ_[p]} {CK : ℝ} (hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν c x b‖ ≤ CK)
    {v : monomialIndexType h → ℂ_[p]} (hv : Tendsto v cofinite (𝓝 0)) (b : LatticeModPrimePow p h ν) :
    Summable (fun x => v x * scaledAugmentationCoeff ν c x b) :=
  summable_mul_of_tendsto_zero_of_bounded hv (fun x => hK x b)

theorem projToFiniteQuotientFun_le {h ν : ℕ} {c : ℂ_[p]} {CK : ℝ} (hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν c x b‖ ≤ CK)
    (hCK : 0 ≤ CK) {v : monomialIndexType h → ℂ_[p]} {B : ℝ} (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B)
    (b : LatticeModPrimePow p h ν) : ‖projToFiniteQuotientFun ν c v b‖ ≤ B * CK := by
  unfold projToFiniteQuotientFun
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (hv x) (hK x b) (norm_nonneg _) hB

theorem projToFiniteQuotientFun_sub {h ν : ℕ} {c : ℂ_[p]} {CK : ℝ} (hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν c x b‖ ≤ CK)
    {v w : monomialIndexType h → ℂ_[p]} (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0))
    (b : LatticeModPrimePow p h ν) :
    projToFiniteQuotientFun ν c (fun x => v x - w x) b = projToFiniteQuotientFun ν c v b - projToFiniteQuotientFun ν c w b := by
  unfold projToFiniteQuotientFun
  rw [← (projToFiniteQuotientFun_summable hK hv b).tsum_sub (projToFiniteQuotientFun_summable hK hw b)]
  exact tsum_congr (fun x => by ring)

theorem projToFiniteQuotientFun_smul {h ν : ℕ} {c : ℂ_[p]} (a : ℂ_[p]) (v : monomialIndexType h → ℂ_[p])
    (b : LatticeModPrimePow p h ν) : projToFiniteQuotientFun ν c (fun x => a * v x) b = a * projToFiniteQuotientFun ν c v b := by
  unfold projToFiniteQuotientFun
  rw [← tsum_mul_left]
  exact tsum_congr (fun x => by ring)

theorem projToFiniteQuotientFun_comb {h ν : ℕ} {c : ℂ_[p]} {CK : ℝ} (hK : ∀ x b, ‖scaledAugmentationCoeff (p := p) (h := h) ν c x b‖ ≤ CK)
    (hCK : 0 ≤ CK) {J : Type} {lamb : J → ℂ_[p]} (hl : Tendsto lamb cofinite (𝓝 0))
    {w : J → monomialIndexType h → ℂ_[p]} (hw1 : ∀ j x, ‖w j x‖ ≤ 1) (hwc : ∀ j, Tendsto (w j) cofinite (𝓝 0))
    (b : LatticeModPrimePow p h ν) :
    projToFiniteQuotientFun ν c (fun x => ∑' j, lamb j * w j x) b = ∑' j, lamb j * projToFiniteQuotientFun ν c (w j) b := by
  unfold projToFiniteQuotientFun
  have ht : Tendsto (fun z : monomialIndexType h × J => scaledAugmentationCoeff ν c z.1 b * (lamb z.2 * w z.2 z.1))
      cofinite (𝓝 0) :=
    prod_tendsto (K := fun x => scaledAugmentationCoeff ν c x b) hCK (fun x => hK x b) hl zero_le_one
      hw1 hwc
  have e1 : ∀ x, (∑' j, lamb j * w j x) * scaledAugmentationCoeff ν c x b =
      ∑' j, scaledAugmentationCoeff ν c x b * (lamb j * w j x) := by
    intro x
    rw [← tsum_mul_right]
    exact tsum_congr (fun j => by ring)
  have e2 : ∀ j, lamb j * ∑' x, w j x * scaledAugmentationCoeff ν c x b =
      ∑' x, scaledAugmentationCoeff ν c x b * (lamb j * w j x) := by
    intro j
    rw [← tsum_mul_left]
    exact tsum_congr (fun x => by ring)
  rw [tsum_congr e1, tsum_congr e2]
  exact (tsum_comm_of_tendsto_cofinite_zero (fun x j => scaledAugmentationCoeff ν c x b * (lamb j * w j x)) ht).symm

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
