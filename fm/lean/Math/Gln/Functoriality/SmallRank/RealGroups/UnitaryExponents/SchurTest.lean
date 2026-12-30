import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.RealPlaceEstimates
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ArchimedeanPlace
section
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.H
variable {X H : Type} [Group X] [MeasurableSpace X] [Group H] {j : H →* X} {K : Subgroup H} [MeasurableSpace K]
  {ν : Measure X} [SFinite ν] {mK : Measure K} [IsProbabilityMeasure mK] {Z : Set X}
def IsLeftInvariantUnder₂ (Z : Set X) (f : X → ℝ≥0∞) : Prop := ∀ z ∈ Z, ∀ x, f (z * x) = f x
def IsRightInvariantUnder₄ (j : H →* X) (K : Subgroup H) (f : X → ℝ≥0∞) : Prop := ∀ k ∈ K, ∀ x, f (x * j k) = f x
theorem IsLeftInvariantUnder₂.rt {f : X → ℝ≥0∞} (h : IsLeftInvariantUnder₂ Z f) (y : X) : IsLeftInvariantUnder₂ Z fun x => f (x * y) := fun z hz x => by
  simp only [mul_assoc]; exact h z hz _
theorem IsLeftInvariantUnder₂.mul {f g : X → ℝ≥0∞} (hf : IsLeftInvariantUnder₂ Z f) (hg : IsLeftInvariantUnder₂ Z g) : IsLeftInvariantUnder₂ Z (fun x => f x * g x) := fun z hz x => by
  simp only [hf z hz, hg z hz]
theorem IsLeftInvariantUnder₂.div {f g : X → ℝ≥0∞} (hf : IsLeftInvariantUnder₂ Z f) (hg : IsLeftInvariantUnder₂ Z g) : IsLeftInvariantUnder₂ Z (fun x => f x / g x) := fun z hz x => by
  simp only [hf z hz, hg z hz]
theorem IsLeftInvariantUnder₂.pow {f : X → ℝ≥0∞} (hf : IsLeftInvariantUnder₂ Z f) (r : ℝ) : IsLeftInvariantUnder₂ Z (fun x => f x ^ r) := fun z hz x => by simp only [hf z hz]
theorem IsLeftInvariantUnder₂.leftInvariant_pow {f : X → ℝ≥0∞} (hf : IsLeftInvariantUnder₂ Z f) (r : ℕ) : IsLeftInvariantUnder₂ Z (fun x => f x ^ r) := fun z hz x => by simp only [hf z hz]
variable (hinv : ∀ f : X → ℝ≥0∞, Measurable f → IsLeftInvariantUnder₂ Z f → ∀ y, ∫⁻ x, f (x * j y) ∂ν = ∫⁻ x, f x ∂ν)
  (hmR : ∀ y : H, Measurable fun x : X => x * j y)
  (hmP : ∀ y : H, Measurable fun p : X × K => p.1 * j (p.2.1 * y))
include hinv hmR hmP in
theorem lintegral_mul_eq_lintegral_compactAverage_mul {f : X → ℝ≥0∞} (hf : Measurable f) (hl : IsLeftInvariantUnder₂ Z f) {e : X → ℝ≥0∞} (he : Measurable e) (el : IsLeftInvariantUnder₂ Z e)
    (ek : IsRightInvariantUnder₄ j K e) (y : H) :
    ∫⁻ x, f (x * j y) * e x ∂ν = ∫⁻ x, (∫⁻ k, f (x * j (k.1 * y)) ∂mK) * e x ∂ν := by
  have hm : Measurable fun p : X × K => f (p.1 * j (p.2.1 * y)) * e p.1 := (hf.comp (hmP y)).mul (he.comp measurable_fst)
  have c : ∀ k : K, ∫⁻ x, f (x * j (k.1 * y)) * e x ∂ν = ∫⁻ x, f (x * j y) * e x ∂ν := fun k => by
    rw [← hinv (fun x => f (x * j y) * e x) ((hf.comp (hmR y)).mul he) ((hl.rt _).mul el) k.1]
    refine lintegral_congr fun x => ?_
    simp only [map_mul, ← mul_assoc, ek k.1 k.2]
  calc ∫⁻ x, f (x * j y) * e x ∂ν = ∫⁻ k : K, ∫⁻ x, f (x * j (k.1 * y)) * e x ∂ν ∂mK := by
        simp only [c, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ k, f (x * j (k.1 * y)) * e x ∂mK ∂ν :=
        lintegral_lintegral_swap ((hm.comp measurable_swap).aemeasurable)
    _ = _ := lintegral_congr fun x => lintegral_mul_const _ (hf.comp ((hmP y).comp (measurable_const.prodMk measurable_id)))
theorem sq_half (c : ℝ≥0∞) : (c ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = c := by
  rw [← ENNReal.rpow_mul]; norm_num
theorem le_half {w c : ℝ≥0∞} (h : w ^ 2 ≤ c) : w ≤ c ^ (1 / 2 : ℝ) := by
  calc w = (w ^ 2) ^ (1 / 2 : ℝ) := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)
include hinv hmR hmP in
theorem schur {F G H1 H2 q W : X → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G) (mH1 : Measurable H1)
    (mH2 : Measurable H2) (mq : Measurable q) (mW : Measurable W) (lF : IsLeftInvariantUnder₂ Z F) (lG : IsLeftInvariantUnder₂ Z G) (lH1 : IsLeftInvariantUnder₂ Z H1)
    (lq : IsLeftInvariantUnder₂ Z q) (lW : IsLeftInvariantUnder₂ Z W) (kF : IsRightInvariantUnder₄ j K F) (kG : IsRightInvariantUnder₄ j K G) (kH1 : IsRightInvariantUnder₄ j K H1) (kq : IsRightInvariantUnder₄ j K q) (kW : IsRightInvariantUnder₄ j K W)
    (q0 : ∀ x, q x ≠ 0) (qt : ∀ x, q x ≠ ⊤) (hW : ∀ x, W x ^ 2 ≤ H1 x * H2 x) (a : H) {S1 S2 : ℝ≥0∞}
    (hS1 : ∀ x, ∫⁻ k, q (x * j (k.1 * a)) ∂mK = q x * S1)
    (hS2 : ∀ x, ∫⁻ k, H1 (x * j (k.1 * a⁻¹)) * q (x * j (k.1 * a⁻¹)) ∂mK = H1 x * q x * S2) :
    ∫⁻ x, F (x * j a) * (G x * W x) ∂ν ≤
      (S1 * S2) ^ (1 / 2 : ℝ) * ((∫⁻ x, F x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)) := by
  set y' : X × K → X := fun p => p.1 * j (p.2.1 * a)
  have my : Measurable y' := hmP a
  let A : X × K → ℝ≥0∞ := fun p => F (y' p) * (H1 p.1 * q p.1 / q (y' p)) ^ (1 / 2 : ℝ)
  let B : X × K → ℝ≥0∞ := fun p => G p.1 * (H2 p.1 * q (y' p) / q p.1) ^ (1 / 2 : ℝ)
  have mA : Measurable A := (mF.comp my).mul ((((mH1.comp measurable_fst).mul (mq.comp measurable_fst)).div (mq.comp my)).pow_const (1 / 2 : ℝ))
  have mB : Measurable B := (mG.comp measurable_fst).mul ((((mH2.comp measurable_fst).mul (mq.comp my)).div (mq.comp measurable_fst)).pow_const (1 / 2 : ℝ))
  have sA : ∫⁻ x, F (x * j a) * (G x * W x) ∂ν = ∫⁻ p, F (y' p) * (G p.1 * W p.1) ∂ν.prod mK := by
    rw [lintegral_mul_eq_lintegral_compactAverage_mul hinv hmR hmP (mK := mK) (e := fun x => G x * W x) mF lF (mG.mul mW) (lG.mul lW) (fun k hk x => by simp only [kG k hk, kW k hk]) a,
      lintegral_prod (fun p : X × K => F (y' p) * (G p.1 * W p.1)) (((mF.comp my).mul ((mG.mul mW).comp measurable_fst)).aemeasurable)]
    exact lintegral_congr fun x => (lintegral_mul_const _ (mF.comp ((hmP a).comp (measurable_const.prodMk measurable_id)))).symm
  have sB : ∀ p, F (y' p) * (G p.1 * W p.1) ≤ A p * B p := fun p => by
    have e : (H1 p.1 * q p.1 / q (y' p)) ^ (1 / 2 : ℝ) * (H2 p.1 * q (y' p) / q p.1) ^ (1 / 2 : ℝ) =
        (H1 p.1 * H2 p.1) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc H1 p.1 * q p.1 * (q (y' p))⁻¹ * (H2 p.1 * q (y' p) * (q p.1)⁻¹)
          = H1 p.1 * H2 p.1 * (q p.1 * (q p.1)⁻¹) * (q (y' p) * (q (y' p))⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (q0 _) (qt _), ENNReal.mul_inv_cancel (q0 _) (qt _), mul_one, mul_one]
    calc F (y' p) * (G p.1 * W p.1) ≤ F (y' p) * (G p.1 * (H1 p.1 * H2 p.1) ^ (1 / 2 : ℝ)) := by
          gcongr; exact le_half (hW _)
      _ = A p * B p := by simp only [A, B, ← e]; ring
  have sC := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.prod mK) Real.HolderConjugate.two_two mA.aemeasurable mB.aemeasurable
  have sD : ∫⁻ p, B p ^ (2 : ℝ) ∂ν.prod mK = S1 * ∫⁻ x, G x ^ 2 * H2 x ∂ν := by
    rw [lintegral_prod (fun p => B p ^ (2 : ℝ)) (mB.pow_const _).aemeasurable, ← lintegral_const_mul (f := fun x => G x ^ 2 * H2 x) _ ((mG.pow_const 2).mul mH2)]
    refine lintegral_congr fun x => ?_
    have : ∀ k : K, B (x, k) ^ (2 : ℝ) = G x ^ 2 * H2 x / q x * q (y' (x, k)) := fun k => by
      simp only [B]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, ← ENNReal.rpow_natCast]
      simp only [Nat.cast_ofNat, div_eq_mul_inv]; ring
    simp only [this]
    rw [lintegral_const_mul _ (show Measurable fun k : K => q (y' (x, k)) from mq.comp (my.comp (measurable_const.prodMk measurable_id))), hS1]
    rw [div_eq_mul_inv]
    calc G x ^ 2 * H2 x * (q x)⁻¹ * (q x * S1) = S1 * (G x ^ 2 * H2 x) * ((q x)⁻¹ * q x) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel (q0 _) (qt _), mul_one]
  have mFq : Measurable fun x => F x ^ 2 / q x := (mF.pow_const 2).div mq
  have sE : ∫⁻ p, A p ^ (2 : ℝ) ∂ν.prod mK = S2 * ∫⁻ x, F x ^ 2 * H1 x ∂ν := by
    have hk : ∀ k : K, ∫⁻ x, A (x, k) ^ (2 : ℝ) ∂ν = ∫⁻ x, H1 (x * j a⁻¹) * q (x * j a⁻¹) * (F x ^ 2 / q x) ∂ν := fun k => by
      have := hinv (fun x => H1 (x * j (k.1 * a)⁻¹) * q (x * j (k.1 * a)⁻¹) * (F x ^ 2 / q x))
        (((mH1.comp (hmR _)).mul (mq.comp (hmR _))).mul mFq) (((lH1.rt _).mul (lq.rt _)).mul ((lF.leftInvariant_pow 2).div lq)) (k.1 * a)
      have e1 : ∀ x, x * j (k.1 * a)⁻¹ = x * j a⁻¹ * j k.1⁻¹ := fun x => by rw [mul_inv_rev, map_mul, mul_assoc]
      simp only [e1, kH1 _ (K.inv_mem k.2), kq _ (K.inv_mem k.2)] at this
      rw [← this]
      refine lintegral_congr fun x => ?_
      have e2 : x * j (k.1 * a) * j a⁻¹ = x * j k.1 := by
        simp only [mul_assoc, ← map_mul, mul_inv_cancel, mul_one]
      simp only [e2, kH1 k.1 k.2, kq k.1 k.2, A]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_half, ← ENNReal.rpow_natCast]
      simp only [Nat.cast_ofNat, div_eq_mul_inv]; ring
    rw [lintegral_prod_symm (fun p => A p ^ (2 : ℝ)) (mA.pow_const _).aemeasurable]
    simp only [hk, lintegral_const, measure_univ, mul_one]
    rw [lintegral_mul_eq_lintegral_compactAverage_mul hinv hmR hmP (mK := mK) (f := fun x => H1 x * q x) (e := fun x => F x ^ 2 / q x) (mH1.mul mq) (lH1.mul lq) mFq
      ((lF.leftInvariant_pow 2).div lq) (fun k hk x => by simp only [kF k hk, kq k hk]) a⁻¹, ← lintegral_const_mul (f := fun x => F x ^ 2 * H1 x) _ ((mF.pow_const 2).mul mH1)]
    refine lintegral_congr fun x => ?_
    rw [hS2, div_eq_mul_inv]
    calc H1 x * q x * S2 * (F x ^ 2 * (q x)⁻¹) = S2 * (F x ^ 2 * H1 x) * (q x * (q x)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (q0 _) (qt _), mul_one]
  calc ∫⁻ x, F (x * j a) * (G x * W x) ∂ν = ∫⁻ p, F (y' p) * (G p.1 * W p.1) ∂ν.prod mK := sA
    _ ≤ ∫⁻ p, (A * B) p ∂ν.prod mK := lintegral_mono fun p => sB p
    _ ≤ (∫⁻ p, A p ^ (2 : ℝ) ∂ν.prod mK) ^ (1 / (2 : ℝ)) * (∫⁻ p, B p ^ (2 : ℝ) ∂ν.prod mK) ^ (1 / (2 : ℝ)) := sC
    _ = _ := by
      rw [sD, sE, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      ring
end RankinSelbergTheory.H
end
end
section
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.H
variable {X : Type} [Group X] [MeasurableSpace X] {μ0 : Measure X} [SFinite μ0] {Γ : Set X} {z : ℝ → X}
  (hinv : ∀ h : X → ℝ≥0∞, Measurable h → IsLeftInvariantUnder₂ Γ h → ∀ y : X, ∫⁻ x, h (x * y) ∂μ0 = ∫⁻ x, h x ∂μ0)
  (hzc : ∀ τ x, z τ * x = x * z τ) (hzn : ∀ τ, z (-τ) = (z τ)⁻¹)
  (hzm : Measurable fun p : X × ℝ => z p.2 * p.1) (hmr : ∀ y : X, Measurable fun x : X => x * y)
def CentralOrbitIntegral (z : ℝ → X) (ρ : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ τ, ρ (z τ * x)
theorem IsLeftInvariantUnder₂.zl {ρ : X → ℝ≥0∞} (h : IsLeftInvariantUnder₂ Γ ρ) (hzc : ∀ τ x, z τ * x = x * z τ) (τ : ℝ) : IsLeftInvariantUnder₂ Γ fun x => ρ (z τ * x) :=
  fun g hg x => by show ρ (z τ * (g * x)) = ρ (z τ * x); rw [← mul_assoc, hzc τ g, mul_assoc, h g hg]
include hinv hzc hzn hzm in
theorem cen {F ρ1 ρ2 : X → ℝ≥0∞} (mF : Measurable F) (m1 : Measurable ρ1) (m2 : Measurable ρ2) (lF : IsLeftInvariantUnder₂ Γ F)
    (zF : ∀ τ x, F (z τ * x) = F x) (l1 : IsLeftInvariantUnder₂ Γ ρ1) (l2 : IsLeftInvariantUnder₂ Γ ρ2) :
    ∫⁻ x, F x * ρ1 x * CentralOrbitIntegral z ρ2 x ∂μ0 = ∫⁻ x, F x * ρ2 x * CentralOrbitIntegral z ρ1 x ∂μ0 := by
  have j2 : Measurable fun p : X × ℝ => ρ2 (z p.2 * p.1) := m2.comp hzm
  have j1 : Measurable fun p : X × ℝ => ρ1 (z (-p.2) * p.1) :=
    m1.comp (hzm.comp (measurable_fst.prodMk measurable_snd.neg))
  have step : ∀ τ : ℝ, ∫⁻ x, F x * ρ1 x * ρ2 (z τ * x) ∂μ0 = ∫⁻ x, F x * ρ2 x * ρ1 (z (-τ) * x) ∂μ0 := fun τ => by
    have := hinv (fun x => F x * ρ1 x * ρ2 (z τ * x)) ((mF.mul m1).mul (m2.comp (hzm.comp (measurable_id.prodMk measurable_const))))
      ((lF.mul l1).mul (l2.zl hzc τ)) (z (-τ))
    rw [← this]
    refine lintegral_congr fun x => ?_
    have e1 : z τ * (x * z (-τ)) = x := by rw [hzn, ← mul_assoc, hzc, mul_assoc, mul_inv_cancel, mul_one]
    have e2 : x * z (-τ) = z (-τ) * x := (hzc _ x).symm
    show F (x * z (-τ)) * ρ1 (x * z (-τ)) * ρ2 (z τ * (x * z (-τ))) = _
    rw [e1, e2, zF]; ring
  calc ∫⁻ x, F x * ρ1 x * CentralOrbitIntegral z ρ2 x ∂μ0 = ∫⁻ x, (∫⁻ τ, F x * ρ1 x * ρ2 (z τ * x)) ∂μ0 := by
        refine lintegral_congr fun x => ?_
        rw [CentralOrbitIntegral, ← lintegral_const_mul _ (show Measurable fun τ : ℝ => ρ2 (z τ * x) from m2.comp (hzm.comp (measurable_const.prodMk measurable_id)))]
    _ = ∫⁻ τ, ∫⁻ x, F x * ρ1 x * ρ2 (z τ * x) ∂μ0 := lintegral_lintegral_swap
        (((mF.comp measurable_fst).mul (m1.comp measurable_fst)).mul j2).aemeasurable
    _ = ∫⁻ τ, ∫⁻ x, F x * ρ2 x * ρ1 (z (-τ) * x) ∂μ0 := by simp only [step]
    _ = ∫⁻ x, (∫⁻ τ, F x * ρ2 x * ρ1 (z (-τ) * x)) ∂μ0 := lintegral_lintegral_swap
        ((((mF.comp measurable_fst).mul (m2.comp measurable_fst)).mul j1).comp measurable_swap).aemeasurable
    _ = _ := by
        refine lintegral_congr fun x => ?_
        rw [CentralOrbitIntegral, lintegral_const_mul _ (show Measurable fun τ : ℝ => ρ1 (z (-τ) * x) from j1.comp (measurable_const.prodMk measurable_id))]
        congr 1
        exact lintegral_neg_eq_self (fun τ => ρ1 (z τ * x))
include hinv hzc hzn hzm hmr in
theorem cen_inv {β : X → ℝ≥0∞} (mβ : Measurable β) (lβ : IsLeftInvariantUnder₂ Γ β) (hβ : ∀ x, CentralOrbitIntegral z β x = 1) {F : X → ℝ≥0∞}
    (mF : Measurable F) (lF : IsLeftInvariantUnder₂ Γ F) (zF : ∀ τ x, F (z τ * x) = F x) (y : X) :
    ∫⁻ x, F (x * y) * β x ∂μ0 = ∫⁻ x, F x * β x ∂μ0 := by
  have h1 := hinv (fun x => F (x * y) * β x) ((mF.comp (hmr y)).mul mβ) ((lF.rt y).mul lβ) y⁻¹
  simp only [inv_mul_cancel_right] at h1
  rw [← h1]
  have c := cen hinv hzc hzn hzm mF (mβ.comp (hmr y⁻¹)) mβ lF zF (lβ.rt y⁻¹) lβ
  have q1 : ∀ x, CentralOrbitIntegral z (fun x => β (x * y⁻¹)) x = 1 := fun x => by
    simp only [CentralOrbitIntegral, mul_assoc]; exact hβ _
  simp only [Function.comp_def] at c
  simp only [hβ, q1, mul_one] at c
  exact c
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K)
theorem jR_apply₂ (y : GL (Fin n) ℝ) : jR w y = ((Pi.mulSingle w y, 1), 1) := rfl
theorem w_mul (g : G K n) (y : GL (Fin n) ℝ) : (g * jR w y).1.1 w = g.1.1 w * y := by
  simp [jR_apply₂]
theorem v_mul (g : G K n) (y : GL (Fin n) ℝ) {v : AutomorphicRepresentationsGL.RP K} (h : v ≠ w) : (g * jR w y).1.1 v = g.1.1 v := by
  simp [jR_apply₂, Pi.mulSingle_eq_of_ne h]
theorem r_mul (g : G K n) (y : GL (Fin n) ℝ) : (g * jR w y).1.2 = g.1.2 := by simp [jR_apply₂]
theorem f_mul (g : G K n) (y : GL (Fin n) ℝ) : (g * jR w y).2 = g.2 := by simp [jR_apply₂]
variable {w} in
theorem lr_ap (hn : 0 < n) (g : G K n) (i : Fin n) : lr g i = adelicMatrixHom₂ g ⟨n - 1, by omega⟩ i := by
  simp only [lr, act, rv, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp [eA, show n - 1 + 1 = n by omega]
  · intro b _ hb
    have : (b : ℕ) + 1 ≠ n := fun e => hb (Fin.ext (by simp; omega))
    simp [eA, this]
  · simp
theorem lr_w (hn : 0 < n) (g : G K n) (i : Fin n) : (lr g i).1.1 w = (g.1.1 w).val ⟨n - 1, by omega⟩ i := by
  rw [lr_ap hn]; rfl
theorem off_mul (hn : 0 < n) (g : G K n) (y : GL (Fin n) ℝ) : Off w (lr (g * jR w y)) (lr g) := fun i => by
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [lr_ap hn, lr_ap hn]; show (fun u => ((g * jR w y).1.2 u).val _ i) = fun u => (g.1.2 u).val _ i; rw [r_mul]
  · rw [lr_ap hn, lr_ap hn]; show ((g * jR w y).1.1 v).val _ i = (g.1.1 v).val _ i; rw [v_mul w g y hv]
  · rw [lr_ap hn, lr_ap hn]; show (g * jR w y).2.val _ i = g.2.val _ i; rw [f_mul]
theorem nw_lr_eq_sqrt_sum_norm_sq_lastRow (hn : 0 < n) (g : G K n) : nw w (lr g) = √(∑ i, ‖(g.1.1 w).val ⟨n - 1, by omega⟩ i‖ ^ 2) := by
  simp only [nw, lr_w w hn]
theorem ad_jR_eq_norm_det (y : GL (Fin n) ℝ) : ad (jR w y : G K n) = ‖(y.val).det‖ := by
  simp only [ad, adelicDet, abI, jR_apply₂]
  rw [Finset.prod_eq_single w (fun u _ e => by simp [e]) (by simp)]
  simp
theorem ad_mul_jR_eq_mul_norm_det (g : G K n) (y : GL (Fin n) ℝ) : ad (g * jR w y) = ad g * ‖(y.val).det‖ := by
  rw [ad_mul, ad_jR_eq_norm_det]
theorem adI_mul_jR_eq_mul_norm_det (g : G K n) (y : GL (Fin n) ℝ) : adI (g * jR w y).1 = adI g.1 * ‖(y.val).det‖ := by
  have : ((g * jR w y).1, (1 : GF K n)) = ((g.1, 1) : G K n) * jR w y := by simp [jR_apply₂]
  rw [adI, this, ad_mul_jR_eq_mul_norm_det]; rfl
def scal (n : ℕ) (u : ℝ) : GL (Fin n) ℝ :=
  GeneralLinearGroup.scalar (Fin n) (Units.mk0 (Real.exp (2 * u)) (Real.exp_pos _).ne')
def zw (u : ℝ) : G K n := jR w (scal n u)
theorem scal_comm (u : ℝ) (y : GL (Fin n) ℝ) : scal n u * y = y * scal n u := Units.ext (by
  simp only [scal, GeneralLinearGroup.scalar, Units.val_mul]
  simp [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul])
theorem zw_mul_comm_realPlace (u : ℝ) (x : G K n) : zw w u * x = x * zw w u := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_
  · by_cases h : v = w
    · rw [h]; simp [zw, jR_apply₂, scal_comm]
    · simp [zw, jR_apply₂, Pi.mulSingle_eq_of_ne h]
  · simp [zw, jR_apply₂]
  · simp [zw, jR_apply₂]
theorem zw_neg_eq_inv_realPlace (u : ℝ) : (zw w (-u) : G K n) = (zw w u)⁻¹ := by
  rw [zw, zw, ← map_inv]; congr 1
  refine Units.ext ?_
  simp [scal, GeneralLinearGroup.scalar, Real.exp_neg]
theorem det_scal (u : ℝ) : ‖((scal n u).val).det‖ = Real.exp (2 * n * u) := by
  simp [scal, GeneralLinearGroup.scalar, ← Real.exp_nat_mul]
  ring_nf
section iw
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem norm_det_eq_prod_dI_real (h : GL (Fin n) ℝ) : ‖h.val.det‖ = ∏ a, dI h a := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  have e := (ext (𝕜 := ℝ) n).2.1 b k hb hk
  simp only [e]
  rw [Units.val_mul, det_mul, norm_mul, det_of_upperTriangular hb, norm_prod]
  have : ‖(k.val).det‖ = 1 := by
    have := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := ℝ) (n := n) ⟨k, hk⟩
    simpa [← coe_nnnorm] using congrArg (fun x : NNReal => (x : ℝ)) this
  rw [this, mul_one]
theorem sum_norm_sq_lastRow_eq_dI_sq_real (hn : 0 < n) (h : GL (Fin n) ℝ) :
    ∑ i, ‖h.val ⟨n - 1, by omega⟩ i‖ ^ 2 = dI h ⟨n - 1, by omega⟩ ^ 2 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  set l : Fin n := ⟨n - 1, by omega⟩
  rw [(ext (𝕜 := ℝ) n).2.1 b k hb hk l]
  have e : ∀ i, (b * k).val l i = b.val l l * k.val l i := fun i => by
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single l]
    · intro c _ hc
      have : c < l := lt_of_le_of_ne (Fin.le_def.2 (by simp [l]; omega)) hc
      rw [hb this, zero_mul]
    · simp
  simp only [e, norm_mul, mul_pow, ← Finset.mul_sum]
  have k1 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  have : ∑ i, ‖k.val l i‖ ^ 2 = 1 := by
    have := congrFun (congrFun k1 l) l
    rw [mul_apply, one_apply_eq] at this
    have e2 : ∀ i, k.val l i * k.valᴴ i l = ‖k.val l i‖ ^ 2 := fun i => by simp [sq]
    simp only [e2] at this
    exact_mod_cast this
  rw [this, mul_one]
theorem sqrt_sum_norm_sq_lastRow_eq_dI (hn : 0 < n) (h : GL (Fin n) ℝ) :
    √(∑ i, ‖h.val ⟨n - 1, by omega⟩ i‖ ^ 2) = dI h ⟨n - 1, by omega⟩ := by
  rw [sum_norm_sq_lastRow_eq_dI_sq_real hn, Real.sqrt_sq (L.iwasawaDiag_pos _ _).le]
end iw
def vv (n : ℕ) (a : Fin n) : ℝ := if (a : ℕ) + 1 = n then 1 - n else 1
theorem rat_struct {γ : G K n} (h : γ ∈ ΓR K n 0) : ∃ γ0 : GL (Fin n) K, CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 (γ0 : Matrix (Fin n) (Fin n) K) ∧
    γ = rationalToAdelicGL₄ K _ γ0 := by
  obtain ⟨γ0, h0, rfl⟩ := h; exact ⟨γ0, h0, rfl⟩
theorem rows_tri {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : M.BlockTriangular id :=
  fun i j (hj : j < i) => by rw [h i j (Nat.zero_le _) hj.le, if_neg hj.ne]
theorem rows_diag {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) (a) : M a a = 1 := by
  rw [h a a (Nat.zero_le _) le_rfl, if_pos rfl]
theorem rows_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {M : Matrix (Fin n) (Fin n) A}
    (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 (M.map f) := fun i j hi hj => by
  rw [Matrix.map_apply, h i j hi hj]; split_ifs <;> simp
theorem rows_det {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : M.det = 1 := by
  rw [det_of_upperTriangular (rows_tri h)]; simp [rows_diag h]
theorem rat_w (γ0 : GL (Fin n) K) : ((rationalToAdelicGL₄ K _ γ0 : G K n).1.1 w).val = γ0.val.map (reE w) := rfl
theorem ph_rational_mul_realPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (ν : Fin n → ℝ) (g : G K n) :
    LocalHarmonicAnalysis.Lr.ph ν ((γ * g).1.1 w) = LocalHarmonicAnalysis.Lr.ph ν (g.1.1 w) := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  have hr := rows_map (reE w) h0
  show LocalHarmonicAnalysis.Lr.ph ν ((rationalToAdelicGL₄ K _ γ0).1.1 w * g.1.1 w) = _
  rw [LocalHarmonicAnalysis.Lr.L.ph_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext ν (b := (rationalToAdelicGL₄ K _ γ0).1.1 w) (by rw [rat_w]; exact rows_tri hr)]
  simp [rat_w, rows_diag h0]
theorem adI_rational_mul_realPlace {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : adI (γ * g).1 = adI g.1 := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  have e : ((rationalToAdelicGL₄ K _ γ0 * g).1, (1 : GF K n)) = (((rationalToAdelicGL₄ K _ γ0).1, 1) : G K n) * (g.1, 1) := by simp
  rw [adI, e, ad_mul]
  have : ad ((((rationalToAdelicGL₄ K _ γ0).1, 1)) : G K n) = 1 := by
    simp only [ad, adelicDet, abI]
    have e1 : ∀ v, |((rationalToAdelicGL₄ K _ γ0).1.1 v).val.det| = 1 := fun v => by
      show |(γ0.val.map (reE v)).det| = 1
      rw [show (γ0.val.map (reE v)).det = reE v γ0.val.det from (RingHom.map_det _ _).symm, rows_det h0, map_one, abs_one]
    have e2 : ∀ v, ‖((rationalToAdelicGL₄ K _ γ0).1.2 v).val.det‖ ^ 2 = 1 := fun v => by
      show ‖(γ0.val.map (coE v)).det‖ ^ 2 = 1
      rw [show (γ0.val.map (coE v)).det = coE v γ0.val.det from (RingHom.map_det _ _).symm, rows_det h0, map_one, norm_one, one_pow]
    simp [e1, e2]
  rw [this, one_mul]; rfl
theorem lr_rational_mul_realPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : lr (γ * g) = lr g :=
  RankinSelbergTheory.C2.lr_P hn γ (RankinSelbergTheory.C2.ΓR_le (Nat.zero_le _) h) g
theorem ad_rational_mul_realPlace {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : ad (γ * g) = ad g := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  rw [ad_mul, ad_rat, one_mul]
theorem nw_lr_mul_jR (hn : 0 < n) (g : G K n) (y : GL (Fin n) ℝ) :
    nw w (lr (g * jR w y)) = √(∑ i, ‖(g.1.1 w * y).val ⟨n - 1, by omega⟩ i‖ ^ 2) := by
  rw [nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn, w_mul]
theorem nw_lr_pos_realPlace (hn : 0 < n) (g : G K n) : 0 < nw w (lr g) := by
  rw [nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn, sqrt_sum_norm_sq_lastRow_eq_dI hn]; exact LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos _ _
theorem nw_lr_mul_jR_scal (hn : 0 < n) (g : G K n) (u : ℝ) : nw w (lr (g * jR w (scal n u))) = Real.exp (2 * u) * nw w (lr g) := by
  rw [nw_lr_mul_jR w hn, nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn, ← Real.sqrt_sq (Real.exp_pos (2 * u)).le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have : (g.1.1 w * scal n u).val ⟨n - 1, by omega⟩ i = (g.1.1 w).val ⟨n - 1, by omega⟩ i * Real.exp (2 * u) := by
    simp [scal, GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [this, norm_mul, mul_pow, mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le]
theorem nw_lr_mul_jR_of_mem_KU (hn : 0 < n) (g : G K n) {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : nw w (lr (g * jR w k)) = nw w (lr g) := by
  rw [nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn, nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn, w_mul, sum_norm_sq_lastRow_eq_dI_sq_real hn, sum_norm_sq_lastRow_eq_dI_sq_real hn, LocalHarmonicAnalysis.Lr.L.dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ hk]
theorem norm_det_eq_one_of_mem_KU_real {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : ‖(k.val).det‖ = 1 := by
  have := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := ℝ) (n := n) ⟨k, hk⟩
  simpa [← coe_nnnorm] using congrArg (fun x : NNReal => (x : ℝ)) this
theorem ph_mul_scal_real (ν : Fin n → ℝ) (hν : ∑ a, (ν a + (rhoB n a).re) = 0) (h : GL (Fin n) ℝ) (u : ℝ) :
    LocalHarmonicAnalysis.Lr.ph ν (h * scal n u) = LocalHarmonicAnalysis.Lr.ph ν h := by
  rw [← scal_comm, LocalHarmonicAnalysis.Lr.L.ph_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext ν (b := scal n u) (fun i j (e : j < i) => by
    simp [scal, GeneralLinearGroup.scalar, Matrix.diagonal_apply, e.ne'])]
  have : ∀ a, ‖(scal n u).val a a‖ = Real.exp (2 * u) := fun a => by
    simp [scal, GeneralLinearGroup.scalar]
  simp only [this, ← Real.exp_mul, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hν]; simp
theorem sum_vv_eq_zero_real : ∑ a : Fin n, vv n a = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    have : ∀ a ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), vv n a = 1 := fun a ha => by
      have : (a : ℕ) + 1 ≠ n := fun e => (Finset.mem_erase.1 ha).1 (Fin.ext (by simp; omega))
      simp [vv, this]
    rw [Finset.sum_congr rfl this]
    simp [vv, show n - 1 + 1 = n by omega, Finset.card_erase_of_mem]
    rw [Nat.cast_sub (by omega)]; ring
theorem sum_rho : ∑ a : Fin n, (rhoB n a).re = 0 := by
  simp only [LocalHarmonicAnalysis.Lr.L.rho_re]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∑ a : Fin n, ((a : ℕ) : ℝ) = n * (n - 1) / 2 := by
    have := Finset.sum_range_id_mul_two n
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n]
    rw [← Nat.cast_sum, Finset.sum_range_id]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring
  rw [this]; ring
def RankinSelbergCharacterAt (σ : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (ad g ^ σ * nw w (lr g) ^ (-(n : ℝ) * σ))
def hwr (τ : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (adI g.1 ^ τ * nw w (lr g) ^ (-(n : ℝ) * τ))
def Φ2 (Φ' : AdelicRowVector K (Fin n) → ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (Φ' (lr g))
def qq (s : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-(s • vv n)) (g.1.1 w))
def bt (g : G K n) : ℝ≥0∞ := (Set.Icc (0 : ℝ) 2).indicator 1 (Real.log (nw w (lr g)))
end RankinSelbergTheory.H.R
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def vv (n : ℕ) (a : Fin n) : ℝ := if (a : ℕ) + 1 = n then 1 - n else 1
theorem rat_struct {γ : G K n} (h : γ ∈ ΓR K n 0) : ∃ γ0 : GL (Fin n) K, CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 (γ0 : Matrix (Fin n) (Fin n) K) ∧
    γ = rationalToAdelicGL₄ K _ γ0 := by
  obtain ⟨γ0, h0, rfl⟩ := h; exact ⟨γ0, h0, rfl⟩
theorem rows_tri {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : M.BlockTriangular id :=
  fun i j (hj : j < i) => by rw [h i j (Nat.zero_le _) hj.le, if_neg hj.ne]
theorem rows_diag {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) (a) : M a a = 1 := by
  rw [h a a (Nat.zero_le _) le_rfl, if_pos rfl]
theorem rows_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {M : Matrix (Fin n) (Fin n) A}
    (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 (M.map f) := fun i j hi hj => by
  rw [Matrix.map_apply, h i j hi hj]; split_ifs <;> simp
theorem rows_det {A : Type} [CommRing A] {M : Matrix (Fin n) (Fin n) A} (h : CellEstimates.MirabolicSeriesAndConstantTerms.Rows 0 M) : M.det = 1 := by
  rw [det_of_upperTriangular (rows_tri h)]; simp [rows_diag h]
theorem rat_w (γ0 : GL (Fin n) K) : ((rationalToAdelicGL₄ K _ γ0 : G K n).1.2 w).val = γ0.val.map (coE w) := rfl
theorem ph_rational_mul_complexPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (ν : Fin n → ℝ) (g : G K n) :
    LocalHarmonicAnalysis.Lr.ph ν ((γ * g).1.2 w) = LocalHarmonicAnalysis.Lr.ph ν (g.1.2 w) := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  have hr := rows_map (coE w) h0
  show LocalHarmonicAnalysis.Lr.ph ν ((rationalToAdelicGL₄ K _ γ0).1.2 w * g.1.2 w) = _
  rw [LocalHarmonicAnalysis.Lr.L.ph_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext ν (b := (rationalToAdelicGL₄ K _ γ0).1.2 w) (by rw [rat_w]; exact rows_tri hr)]
  simp [rat_w, rows_diag h0]
theorem adI_rational_mul_complexPlace {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : adI (γ * g).1 = adI g.1 := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  have e : ((rationalToAdelicGL₄ K _ γ0 * g).1, (1 : GF K n)) = (((rationalToAdelicGL₄ K _ γ0).1, 1) : G K n) * (g.1, 1) := by simp
  rw [adI, e, ad_mul]
  have : ad ((((rationalToAdelicGL₄ K _ γ0).1, 1)) : G K n) = 1 := by
    simp only [ad, adelicDet, abI]
    have e1 : ∀ v, |((rationalToAdelicGL₄ K _ γ0).1.1 v).val.det| = 1 := fun v => by
      show |(γ0.val.map (reE v)).det| = 1
      rw [show (γ0.val.map (reE v)).det = reE v γ0.val.det from (RingHom.map_det _ _).symm, rows_det h0, map_one, abs_one]
    have e2 : ∀ v, ‖((rationalToAdelicGL₄ K _ γ0).1.2 v).val.det‖ ^ 2 = 1 := fun v => by
      show ‖(γ0.val.map (coE v)).det‖ ^ 2 = 1
      rw [show (γ0.val.map (coE v)).det = coE v γ0.val.det from (RingHom.map_det _ _).symm, rows_det h0, map_one, norm_one, one_pow]
    simp [e1, e2]
  rw [this, one_mul]; rfl
theorem lr_rational_mul_complexPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : lr (γ * g) = lr g :=
  RankinSelbergTheory.C2.lr_P hn γ (RankinSelbergTheory.C2.ΓR_le (Nat.zero_le _) h) g
theorem ad_rational_mul_complexPlace {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : ad (γ * g) = ad g := by
  obtain ⟨γ0, h0, rfl⟩ := rat_struct h
  rw [ad_mul, ad_rat, one_mul]
theorem nw_lr_mul_jC (hn : 0 < n) (g : G K n) (y : GL (Fin n) ℂ) :
    nw w (lr (g * jC w y)) = ∑ i, ‖(g.1.2 w * y).val ⟨n - 1, by omega⟩ i‖ ^ 2 := by
  rw [nw_lr_eq_sum_norm_sq_lastRow w hn, w_mul]
theorem nw_lr_pos_complexPlace (hn : 0 < n) (g : G K n) : 0 < nw w (lr g) := by
  rw [nw_lr_eq_sum_norm_sq_lastRow w hn, sum_norm_sq_lastRow_eq_dI_sq_complex hn]; exact pow_pos (LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos _ _) 2
theorem nw_lr_mul_jC_scal (hn : 0 < n) (g : G K n) (u : ℝ) : nw w (lr (g * jC w (scal n u))) = Real.exp (2 * u) * nw w (lr g) := by
  rw [nw_lr_mul_jC w hn, nw_lr_eq_sum_norm_sq_lastRow w hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (g.1.2 w * scal n u).val ⟨n - 1, by omega⟩ i = (g.1.2 w).val ⟨n - 1, by omega⟩ i * (Real.exp u : ℂ) := by
    simp [scal, GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u), ← Real.exp_nat_mul]
  push_cast; ring_nf
theorem nw_lr_mul_jC_of_mem_KU (hn : 0 < n) (g : G K n) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : nw w (lr (g * jC w k)) = nw w (lr g) := by
  rw [nw_lr_eq_sum_norm_sq_lastRow w hn, nw_lr_eq_sum_norm_sq_lastRow w hn, w_mul, sum_norm_sq_lastRow_eq_dI_sq_complex hn, sum_norm_sq_lastRow_eq_dI_sq_complex hn, LocalHarmonicAnalysis.Lr.L.dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ hk]
theorem norm_det_eq_one_of_mem_KU_complex {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : ‖(k.val).det‖ = 1 := by
  have := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := ℂ) (n := n) ⟨k, hk⟩
  simpa [← coe_nnnorm] using congrArg (fun x : NNReal => (x : ℝ)) this
theorem ph_mul_scal_complex (ν : Fin n → ℝ) (hν : ∑ a, (ν a + (rhoB n a).re) = 0) (h : GL (Fin n) ℂ) (u : ℝ) :
    LocalHarmonicAnalysis.Lr.ph ν (h * scal n u) = LocalHarmonicAnalysis.Lr.ph ν h := by
  rw [← scal_comm, LocalHarmonicAnalysis.Lr.L.ph_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext ν (b := scal n u) (fun i j (e : j < i) => by
    simp [scal, GeneralLinearGroup.scalar, Matrix.diagonal_apply, e.ne'])]
  have : ∀ a, ‖(scal n u).val a a‖ = Real.exp u := fun a => by
    simp [scal, GeneralLinearGroup.scalar, Complex.norm_real, abs_of_pos (Real.exp_pos u)]
  simp only [this, ← Real.exp_mul, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hν]; simp
theorem sum_vv_eq_zero_complex : ∑ a : Fin n, vv n a = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    have : ∀ a ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), vv n a = 1 := fun a ha => by
      have : (a : ℕ) + 1 ≠ n := fun e => (Finset.mem_erase.1 ha).1 (Fin.ext (by simp; omega))
      simp [vv, this]
    rw [Finset.sum_congr rfl this]
    simp [vv, show n - 1 + 1 = n by omega, Finset.card_erase_of_mem]
    rw [Nat.cast_sub (by omega)]; ring
theorem sum_rho : ∑ a : Fin n, (rhoB n a).re = 0 := by
  simp only [LocalHarmonicAnalysis.Lr.L.rho_re]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∑ a : Fin n, ((a : ℕ) : ℝ) = n * (n - 1) / 2 := by
    have := Finset.sum_range_id_mul_two n
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n]
    rw [← Nat.cast_sum, Finset.sum_range_id]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring
  rw [this]; ring
def RankinSelbergCharacterAtPlace (σ : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (ad g ^ σ * nw w (lr g) ^ (-(n : ℝ) * σ))
def hwr (τ : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (adI g.1 ^ τ * nw w (lr g) ^ (-(n : ℝ) * τ))
def Φ2 (Φ' : AdelicRowVector K (Fin n) → ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (Φ' (lr g))
def qq (s : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-(s • vv n)) (g.1.2 w))
def bt (g : G K n) : ℝ≥0∞ := (Set.Icc (0 : ℝ) 2).indicator 1 (Real.log (nw w (lr g)))
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
theorem zw_mul_eq_mul_jC_scal (u : ℝ) (g : G K n) : zw w u * g = g * jC w (scal n u) := by rw [zw_mul_comm_complexPlace]; rfl
theorem ad_pos' (g : G K n) : 0 < ad g := ad_pos g
theorem zero_lt_adI_complexPlace (h : ArchimedeanGL₃ K n) : 0 < adI h := ad_pos _
theorem ad_z (u : ℝ) (g : G K n) : ad (zw w u * g) = ad g * Real.exp (2 * n * u) := by
  rw [zw_mul_eq_mul_jC_scal, ad_mul_jC_eq_mul_norm_det_sq, det_scal]
theorem adI_zw_mul_complexPlace (u : ℝ) (g : G K n) : adI (zw w u * g).1 = adI g.1 * Real.exp (2 * n * u) := by
  rw [zw_mul_eq_mul_jC_scal, adI_mul_jC_eq_mul_norm_det_sq, det_scal]
theorem nw_lr_zw_mul_complexPlace (hn : 0 < n) (u : ℝ) (g : G K n) : nw w (lr (zw w u * g)) = Real.exp (2 * u) * nw w (lr g) := by
  rw [zw_mul_eq_mul_jC_scal, nw_lr_mul_jC_scal w hn]
theorem mul_exp_rpow_mul_exp_mul_rpow_neg {A N : ℝ} (hA : 0 < A) (hN : 0 < N) (u σ : ℝ) :
    (A * Real.exp (2 * n * u)) ^ σ * (Real.exp (2 * u) * N) ^ (-(n : ℝ) * σ) = A ^ σ * N ^ (-(n : ℝ) * σ) := by
  rw [Real.mul_rpow hA.le (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le hN.le, ← Real.exp_mul, ← Real.exp_mul]
  have : Real.exp (2 * n * u * σ) * Real.exp (2 * u * (-(n : ℝ) * σ)) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  calc _ = A ^ σ * N ^ (-(n : ℝ) * σ) * (Real.exp (2 * n * u * σ) * Real.exp (2 * u * (-(n : ℝ) * σ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem Hs_z (hn : 0 < n) (σ u : ℝ) (g : G K n) : RankinSelbergCharacterAtPlace w σ (zw w u * g) = RankinSelbergCharacterAtPlace w σ g := by
  rw [RankinSelbergCharacterAtPlace, RankinSelbergCharacterAtPlace, ad_z, nw_lr_zw_mul_complexPlace w hn, mul_exp_rpow_mul_exp_mul_rpow_neg (ad_pos' g) (nw_lr_pos_complexPlace w hn g)]
theorem radialWeight_central_mul (hn : 0 < n) (τ u : ℝ) (g : G K n) : hwr w τ (zw w u * g) = hwr w τ g := by
  rw [hwr, hwr, adI_zw_mul_complexPlace, nw_lr_zw_mul_complexPlace w hn, mul_exp_rpow_mul_exp_mul_rpow_neg (zero_lt_adI_complexPlace g.1) (nw_lr_pos_complexPlace w hn g)]
theorem Hs_rat (hn : 0 < n) (σ : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : RankinSelbergCharacterAtPlace w σ (γ * g) = RankinSelbergCharacterAtPlace w σ g := by
  rw [RankinSelbergCharacterAtPlace, RankinSelbergCharacterAtPlace, ad_rational_mul_complexPlace h, lr_rational_mul_complexPlace hn h]
theorem radialWeight_rat (hn : 0 < n) (τ : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : hwr w τ (γ * g) = hwr w τ g := by
  rw [hwr, hwr, adI_rational_mul_complexPlace h, lr_rational_mul_complexPlace hn h]
theorem Hs_K (hn : 0 < n) (σ : ℝ) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (g : G K n) : RankinSelbergCharacterAtPlace w σ (g * jC w k) = RankinSelbergCharacterAtPlace w σ g := by
  rw [RankinSelbergCharacterAtPlace, RankinSelbergCharacterAtPlace, ad_mul_jC_eq_mul_norm_det_sq, norm_det_eq_one_of_mem_KU_complex hk, nw_lr_mul_jC_of_mem_KU w hn g hk]; simp
theorem radialWeight_mul_maximalCompact (hn : 0 < n) (τ : ℝ) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (g : G K n) : hwr w τ (g * jC w k) = hwr w τ g := by
  rw [hwr, hwr, adI_mul_jC_eq_mul_norm_det_sq, norm_det_eq_one_of_mem_KU_complex hk, nw_lr_mul_jC_of_mem_KU w hn g hk]; simp
variable {Φ' : AdelicRowVector K (Fin n) → ℝ} (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x')
include hΦ
theorem Phi2_mul_jC (hn : 0 < n) (y : GL (Fin n) ℂ) (g : G K n) : Φ2 Φ' (g * jC w y) = Φ2 Φ' g := by
  rw [Φ2, Φ2, hΦ _ _ (off_mul w hn g y)]
theorem Φ2_z (hn : 0 < n) (u : ℝ) (g : G K n) : Φ2 Φ' (zw w u * g) = Φ2 Φ' g := by rw [zw_mul_eq_mul_jC_scal, Phi2_mul_jC w hΦ hn]
theorem Φ2_rat (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : Φ2 Φ' (γ * g) = Φ2 Φ' g := by
  rw [Φ2, Φ2, lr_rational_mul_complexPlace hn h]
omit hΦ
theorem qq_zw_mul_complexPlace (s u : ℝ) (g : G K n) : qq w s (zw w u * g) = qq w s g := by
  rw [qq, qq, zw_mul_eq_mul_jC_scal, w_mul, ph_mul_scal_complex]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_vv_eq_zero_complex, sum_rho]; ring
theorem qq_rational_mul_complexPlace (hn : 0 < n) (s : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : qq w s (γ * g) = qq w s g := by
  rw [qq, qq, ph_rational_mul_complexPlace w hn h]
theorem qq_mul_jC_of_mem_KU (s : ℝ) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) (g : G K n) : qq w s (g * jC w k) = qq w s g := by
  rw [qq, qq, w_mul, LocalHarmonicAnalysis.Lr.L.ph_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ _ hk]
theorem bt_rational_mul_complexPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : bt w (γ * g) = bt w g := by
  rw [bt, bt, lr_rational_mul_complexPlace hn h]
theorem dk_complex_eq_two : (LocalHarmonicAnalysis.Lr.dk ℂ : ℝ) = 2 := by simp [LocalHarmonicAnalysis.Lr.dk, Complex.finrank_real_complex]
theorem ph_neg_smul_vv_complex (hn : 0 < n) (s : ℝ) (h : GL (Fin n) ℂ) : LocalHarmonicAnalysis.Lr.ph (-(s • vv n)) h =
    (‖h.val.det‖ ^ 2) ^ (-s) * (∑ i, ‖h.val ⟨n - 1, by omega⟩ i‖ ^ 2) ^ ((n : ℝ) * s) * LocalHarmonicAnalysis.Lr.ph 0 h := by
  set l : Fin n := ⟨n - 1, by omega⟩
  have pos : ∀ a, 0 < LocalHarmonicAnalysis.Lr.dI h a := fun a => LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos h a
  rw [norm_det_eq_prod_dI_complex, sum_norm_sq_lastRow_eq_dI_sq_complex hn]
  simp only [LocalHarmonicAnalysis.Lr.ph, dk_complex_eq_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
  have e : ∀ a, LocalHarmonicAnalysis.Lr.dI h a ^ (2 * (-(s * vv n a) + (rhoB n a).re)) =
      LocalHarmonicAnalysis.Lr.dI h a ^ (-2 * s) * (if a = l then LocalHarmonicAnalysis.Lr.dI h l ^ (2 * n * s) else 1) * LocalHarmonicAnalysis.Lr.dI h a ^ (2 * (rhoB n a).re) := by
    intro a
    by_cases ha : a = l
    · subst ha
      rw [if_pos rfl, ← Real.rpow_add (pos _), ← Real.rpow_add (pos _)]
      congr 1; simp [vv, l, show n - 1 + 1 = n by omega]; ring
    · have : (a : ℕ) + 1 ≠ n := fun e => ha (Fin.ext (by simp [l]; omega))
      rw [if_neg ha, mul_one, ← Real.rpow_add (pos _)]
      congr 1; simp [vv, this]; ring
  rw [Finset.prod_congr rfl fun a _ => e a, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _), Real.finsetProd_rpow _ _ (fun a _ => (pos a).le)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun a _ => (pos a).le), ← Real.rpow_natCast,
    ← Real.rpow_mul (pos l).le]
  push_cast; ring_nf
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
def InvariantWeightComplexPlace (Φ' : AdelicRowVector K (Fin n) → ℝ) (σ τ : ℝ) (g : G K n) : ℝ :=
  ad g ^ σ * adI g.1 ^ (-τ) * (‖(g.1.2 w).val.det‖ ^ 2) ^ (-(σ - τ)) * Φ' (lr g)
theorem normSqDet_pos (g : G K n) : 0 < ‖(g.1.2 w).val.det‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (Matrix.isUnits_det_units (g.1.2 w)).ne_zero) 2
theorem H1q (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ x, 0 ≤ Φ' x) (σ τ : ℝ) (g : G K n) :
    RankinSelbergCharacterAtPlace w σ g * Φ2 Φ' g * hwr w (-τ) g * qq w (σ - τ) g =
      ENNReal.ofReal (InvariantWeightComplexPlace w Φ' σ τ g) * ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (g.1.2 w)) := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_complexPlace g.1; have N0 := nw_lr_pos_complexPlace w hn g; have D0 := normSqDet_pos w g
  have P0 := LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos (𝕜 := ℂ) 0 (g.1.2 w)
  simp only [RankinSelbergCharacterAtPlace, Φ2, hwr, qq, InvariantWeightComplexPlace]
  have q1 : 0 ≤ ad g ^ σ * nw w (lr g) ^ (-(n : ℝ) * σ) := mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg N0.le _)
  have q2 : 0 ≤ adI g.1 ^ (-τ) * nw w (lr g) ^ (-(n : ℝ) * -τ) := mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _)
  have q3 : 0 ≤ ad g ^ σ * adI g.1 ^ (-τ) * (‖(g.1.2 w).val.det‖ ^ 2) ^ (-(σ - τ)) * Φ' (lr g) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg a1.le _)) (Real.rpow_nonneg D0.le _)) (h0 _)
  rw [← ENNReal.ofReal_mul q1, ← ENNReal.ofReal_mul (mul_nonneg q1 (h0 _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg q1 (h0 _)) q2),
    ← ENNReal.ofReal_mul q3]
  congr 1
  rw [ph_neg_smul_vv_complex hn, ← nw_lr_eq_sum_norm_sq_lastRow w hn]
  have : nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * nw w (lr g) ^ ((n : ℝ) * (σ - τ)) = 1 := by
    rw [← Real.rpow_add N0, ← Real.rpow_add N0]; ring_nf; simp
  calc _ = ad g ^ σ * adI g.1 ^ (-τ) * (‖(g.1.2 w).val.det‖ ^ 2) ^ (-(σ - τ)) * Φ' (lr g) * LocalHarmonicAnalysis.Lr.ph 0 (g.1.2 w) *
        (nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * nw w (lr g) ^ ((n : ℝ) * (σ - τ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem Rr_mul_jC (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') (σ τ : ℝ) (g : G K n)
    (y : GL (Fin n) ℂ) : InvariantWeightComplexPlace w Φ' σ τ (g * jC w y) = InvariantWeightComplexPlace w Φ' σ τ g := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_complexPlace g.1; have D0 := normSqDet_pos w g
  have Y0 : 0 < ‖(y.val).det‖ ^ 2 := pow_pos (norm_pos_iff.2 (Matrix.isUnits_det_units y).ne_zero) 2
  simp only [InvariantWeightComplexPlace, ad_mul_jC_eq_mul_norm_det_sq, adI_mul_jC_eq_mul_norm_det_sq, w_mul, hΦ _ _ (off_mul w hn g y), Units.val_mul, det_mul, norm_mul, mul_pow]
  rw [Real.mul_rpow a0.le Y0.le, Real.mul_rpow a1.le Y0.le, Real.mul_rpow D0.le Y0.le]
  have : (‖(y.val).det‖ ^ 2) ^ σ * (‖(y.val).det‖ ^ 2) ^ (-τ) * (‖(y.val).det‖ ^ 2) ^ (-(σ - τ)) = 1 := by
    rw [← Real.rpow_add Y0, ← Real.rpow_add Y0]; ring_nf; simp
  calc _ = ad g ^ σ * adI g.1 ^ (-τ) * (‖(g.1.2 w).val.det‖ ^ 2) ^ (-(σ - τ)) * Φ' (lr g) *
      ((‖(y.val).det‖ ^ 2) ^ σ * (‖(y.val).det‖ ^ 2) ^ (-τ) * (‖(y.val).det‖ ^ 2) ^ (-(σ - τ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem hS2 (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ x, 0 ≤ Φ' x) (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x')
    (σ τ : ℝ) (b : GL (Fin n) ℂ) (x : G K n) :
    ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, (RankinSelbergCharacterAtPlace w σ (x * jC w (k.1 * b)) * Φ2 Φ' (x * jC w (k.1 * b)) * hwr w (-τ) (x * jC w (k.1 * b))) *
      qq w (σ - τ) (x * jC w (k.1 * b)) ∂LocalHarmonicAnalysis.Lr.hm _ =
      (RankinSelbergCharacterAtPlace w σ x * Φ2 Φ' x * hwr w (-τ) x) * qq w (σ - τ) x * ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * b)) ∂LocalHarmonicAnalysis.Lr.hm _ := by
  simp only [H1q w hn h0, Rr_mul_jC w hn hΦ, w_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sph, mul_assoc]
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem setLIntegral_mul_right_of_rational_invariant {μ : Measure (G K n)} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set (G K n)} (hD : IsRationalFundamentalDomain 0 μ D) {h : G K n → ℝ≥0∞}
    (hl : ∀ γ ∈ ΓR K n 0, ∀ x, h (γ * x) = h x) (y : G K n) : ∫⁻ x in D, h (x * y) ∂μ = ∫⁻ x in D, h x ∂μ := by
  have mp : MeasurePreserving (· * y) μ μ := measurePreserving_mul_right μ y
  haveI : SMulInvariantMeasure (ΓR K n 0) (G K n) μ := ⟨fun c s hs => by
    simpa [Subgroup.smul_def] using measure_preimage_mul μ c.1 s⟩
  have hD' : IsFundamentalDomain (ΓR K n 0) ((· * y⁻¹) ⁻¹' D) μ :=
    hD.preimage_of_equiv (measurePreserving_mul_right μ y⁻¹).quasiMeasurePreserving (e := id) Function.bijective_id
      (fun g x => by show g.1 * x * y⁻¹ = g.1 * (x * y⁻¹); rw [mul_assoc])
  have e0 : (· * y) ⁻¹' ((· * y⁻¹) ⁻¹' D) = D := by ext x; simp
  have e1 : ∫⁻ x in D, h (x * y) ∂μ = ∫⁻ x in (· * y⁻¹) ⁻¹' D, h x ∂μ := by
    have := mp.setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight y) h ((· * y⁻¹) ⁻¹' D)
    rw [e0] at this; exact this
  rw [e1, hD'.setLIntegral_eq hD h fun γ x => hl γ.1 γ.2 x]
end RankinSelbergTheory.H
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K)
theorem zw_mul_eq_mul_jR_scal (u : ℝ) (g : G K n) : zw w u * g = g * jR w (scal n u) := by rw [zw_mul_comm_realPlace]; rfl
theorem ad_pos' (g : G K n) : 0 < ad g := ad_pos g
theorem zero_lt_adI_realPlace (h : ArchimedeanGL₃ K n) : 0 < adI h := ad_pos _
theorem ad_z (u : ℝ) (g : G K n) : ad (zw w u * g) = ad g * Real.exp (2 * n * u) := by
  rw [zw_mul_eq_mul_jR_scal, ad_mul_jR_eq_mul_norm_det, det_scal]
theorem adI_zw_mul_realPlace (u : ℝ) (g : G K n) : adI (zw w u * g).1 = adI g.1 * Real.exp (2 * n * u) := by
  rw [zw_mul_eq_mul_jR_scal, adI_mul_jR_eq_mul_norm_det, det_scal]
theorem nw_lr_zw_mul_realPlace (hn : 0 < n) (u : ℝ) (g : G K n) : nw w (lr (zw w u * g)) = Real.exp (2 * u) * nw w (lr g) := by
  rw [zw_mul_eq_mul_jR_scal, nw_lr_mul_jR_scal w hn]
theorem mul_exp_rpow_mul_exp_mul_rpow_neg_eq {A N : ℝ} (hA : 0 < A) (hN : 0 < N) (u σ : ℝ) :
    (A * Real.exp (2 * n * u)) ^ σ * (Real.exp (2 * u) * N) ^ (-(n : ℝ) * σ) = A ^ σ * N ^ (-(n : ℝ) * σ) := by
  rw [Real.mul_rpow hA.le (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le hN.le, ← Real.exp_mul, ← Real.exp_mul]
  have : Real.exp (2 * n * u * σ) * Real.exp (2 * u * (-(n : ℝ) * σ)) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  calc _ = A ^ σ * N ^ (-(n : ℝ) * σ) * (Real.exp (2 * n * u * σ) * Real.exp (2 * u * (-(n : ℝ) * σ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem Hs_z (hn : 0 < n) (σ u : ℝ) (g : G K n) : RankinSelbergCharacterAt w σ (zw w u * g) = RankinSelbergCharacterAt w σ g := by
  rw [RankinSelbergCharacterAt, RankinSelbergCharacterAt, ad_z, nw_lr_zw_mul_realPlace w hn, mul_exp_rpow_mul_exp_mul_rpow_neg_eq (ad_pos' g) (nw_lr_pos_realPlace w hn g)]
theorem radialWeight_central_mul (hn : 0 < n) (τ u : ℝ) (g : G K n) : hwr w τ (zw w u * g) = hwr w τ g := by
  rw [hwr, hwr, adI_zw_mul_realPlace, nw_lr_zw_mul_realPlace w hn, mul_exp_rpow_mul_exp_mul_rpow_neg_eq (zero_lt_adI_realPlace g.1) (nw_lr_pos_realPlace w hn g)]
theorem Hs_rat (hn : 0 < n) (σ : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : RankinSelbergCharacterAt w σ (γ * g) = RankinSelbergCharacterAt w σ g := by
  rw [RankinSelbergCharacterAt, RankinSelbergCharacterAt, ad_rational_mul_realPlace h, lr_rational_mul_realPlace hn h]
theorem radialWeight_rat (hn : 0 < n) (τ : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : hwr w τ (γ * g) = hwr w τ g := by
  rw [hwr, hwr, adI_rational_mul_realPlace h, lr_rational_mul_realPlace hn h]
theorem Hs_K (hn : 0 < n) (σ : ℝ) {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (g : G K n) : RankinSelbergCharacterAt w σ (g * jR w k) = RankinSelbergCharacterAt w σ g := by
  rw [RankinSelbergCharacterAt, RankinSelbergCharacterAt, ad_mul_jR_eq_mul_norm_det, norm_det_eq_one_of_mem_KU_real hk, nw_lr_mul_jR_of_mem_KU w hn g hk]; simp
theorem radialWeight_mul_maximalCompact (hn : 0 < n) (τ : ℝ) {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (g : G K n) : hwr w τ (g * jR w k) = hwr w τ g := by
  rw [hwr, hwr, adI_mul_jR_eq_mul_norm_det, norm_det_eq_one_of_mem_KU_real hk, nw_lr_mul_jR_of_mem_KU w hn g hk]; simp
variable {Φ' : AdelicRowVector K (Fin n) → ℝ} (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x')
include hΦ
theorem Phi2_mul_jR (hn : 0 < n) (y : GL (Fin n) ℝ) (g : G K n) : Φ2 Φ' (g * jR w y) = Φ2 Φ' g := by
  rw [Φ2, Φ2, hΦ _ _ (off_mul w hn g y)]
theorem Φ2_z (hn : 0 < n) (u : ℝ) (g : G K n) : Φ2 Φ' (zw w u * g) = Φ2 Φ' g := by rw [zw_mul_eq_mul_jR_scal, Phi2_mul_jR w hΦ hn]
theorem Φ2_rat (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : Φ2 Φ' (γ * g) = Φ2 Φ' g := by
  rw [Φ2, Φ2, lr_rational_mul_realPlace hn h]
omit hΦ
theorem qq_zw_mul_realPlace (s u : ℝ) (g : G K n) : qq w s (zw w u * g) = qq w s g := by
  rw [qq, qq, zw_mul_eq_mul_jR_scal, w_mul, ph_mul_scal_real]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_vv_eq_zero_real, sum_rho]; ring
theorem qq_rational_mul_realPlace (hn : 0 < n) (s : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : qq w s (γ * g) = qq w s g := by
  rw [qq, qq, ph_rational_mul_realPlace w hn h]
theorem qq_mul_jR_of_mem_KU (s : ℝ) {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (g : G K n) : qq w s (g * jR w k) = qq w s g := by
  rw [qq, qq, w_mul, LocalHarmonicAnalysis.Lr.L.ph_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext _ _ hk]
theorem bt_rational_mul_realPlace (hn : 0 < n) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : bt w (γ * g) = bt w g := by
  rw [bt, bt, lr_rational_mul_realPlace hn h]
theorem dk_real_eq_one : (LocalHarmonicAnalysis.Lr.dk ℝ : ℝ) = 1 := by simp [LocalHarmonicAnalysis.Lr.dk]
theorem ph_neg_smul_vv_real (hn : 0 < n) (s : ℝ) (h : GL (Fin n) ℝ) : LocalHarmonicAnalysis.Lr.ph (-(s • vv n)) h =
    ‖h.val.det‖ ^ (-s) * √(∑ i, ‖h.val ⟨n - 1, by omega⟩ i‖ ^ 2) ^ ((n : ℝ) * s) * LocalHarmonicAnalysis.Lr.ph 0 h := by
  set l : Fin n := ⟨n - 1, by omega⟩
  have pos : ∀ a, 0 < LocalHarmonicAnalysis.Lr.dI h a := fun a => LocalHarmonicAnalysis.Lr.L.iwasawaDiag_pos h a
  rw [norm_det_eq_prod_dI_real, sqrt_sum_norm_sq_lastRow_eq_dI hn]
  simp only [LocalHarmonicAnalysis.Lr.ph, dk_real_eq_one, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, one_mul]
  have e : ∀ a, LocalHarmonicAnalysis.Lr.dI h a ^ (-(s * vv n a) + (rhoB n a).re) =
      LocalHarmonicAnalysis.Lr.dI h a ^ (-s) * (if a = l then LocalHarmonicAnalysis.Lr.dI h l ^ (n * s) else 1) * LocalHarmonicAnalysis.Lr.dI h a ^ (rhoB n a).re := by
    intro a
    by_cases ha : a = l
    · subst ha
      rw [if_pos rfl, ← Real.rpow_add (pos _), ← Real.rpow_add (pos _)]
      congr 1; simp [vv, l, show n - 1 + 1 = n by omega]; ring
    · have : (a : ℕ) + 1 ≠ n := fun e => ha (Fin.ext (by simp [l]; omega))
      rw [if_neg ha, mul_one, ← Real.rpow_add (pos _)]
      congr 1; simp [vv, this]
  rw [Finset.prod_congr rfl fun a _ => e a, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _), Real.finsetProd_rpow _ _ (fun a _ => (pos a).le)]
def InvariantWeightRealPlace (Φ' : AdelicRowVector K (Fin n) → ℝ) (σ τ : ℝ) (g : G K n) : ℝ :=
  ad g ^ σ * adI g.1 ^ (-τ) * ‖(g.1.1 w).val.det‖ ^ (-(σ - τ)) * Φ' (lr g)
theorem normSqDet_pos (g : G K n) : 0 < ‖(g.1.1 w).val.det‖ :=
  norm_pos_iff.2 (Matrix.isUnits_det_units (g.1.1 w)).ne_zero
theorem H1q (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ x, 0 ≤ Φ' x) (σ τ : ℝ) (g : G K n) :
    RankinSelbergCharacterAt w σ g * Φ2 Φ' g * hwr w (-τ) g * qq w (σ - τ) g =
      ENNReal.ofReal (InvariantWeightRealPlace w Φ' σ τ g) * ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (g.1.1 w)) := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_realPlace g.1; have N0 := nw_lr_pos_realPlace w hn g; have D0 := normSqDet_pos w g
  have P0 := LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos (𝕜 := ℝ) 0 (g.1.1 w)
  simp only [RankinSelbergCharacterAt, Φ2, hwr, qq, InvariantWeightRealPlace]
  have q1 : 0 ≤ ad g ^ σ * nw w (lr g) ^ (-(n : ℝ) * σ) := mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg N0.le _)
  have q2 : 0 ≤ adI g.1 ^ (-τ) * nw w (lr g) ^ (-(n : ℝ) * -τ) := mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _)
  have q3 : 0 ≤ ad g ^ σ * adI g.1 ^ (-τ) * ‖(g.1.1 w).val.det‖ ^ (-(σ - τ)) * Φ' (lr g) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg a1.le _)) (Real.rpow_nonneg D0.le _)) (h0 _)
  rw [← ENNReal.ofReal_mul q1, ← ENNReal.ofReal_mul (mul_nonneg q1 (h0 _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg q1 (h0 _)) q2),
    ← ENNReal.ofReal_mul q3]
  congr 1
  rw [ph_neg_smul_vv_real hn, ← nw_lr_eq_sqrt_sum_norm_sq_lastRow w hn]
  have : nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * nw w (lr g) ^ ((n : ℝ) * (σ - τ)) = 1 := by
    rw [← Real.rpow_add N0, ← Real.rpow_add N0]; ring_nf; simp
  calc _ = ad g ^ σ * adI g.1 ^ (-τ) * ‖(g.1.1 w).val.det‖ ^ (-(σ - τ)) * Φ' (lr g) * LocalHarmonicAnalysis.Lr.ph 0 (g.1.1 w) *
        (nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * nw w (lr g) ^ ((n : ℝ) * (σ - τ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem Rr_mul_jR (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') (σ τ : ℝ) (g : G K n)
    (y : GL (Fin n) ℝ) : InvariantWeightRealPlace w Φ' σ τ (g * jR w y) = InvariantWeightRealPlace w Φ' σ τ g := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_realPlace g.1; have D0 := normSqDet_pos w g
  have Y0 : 0 < ‖(y.val).det‖ := norm_pos_iff.2 (Matrix.isUnits_det_units y).ne_zero
  simp only [InvariantWeightRealPlace, ad_mul_jR_eq_mul_norm_det, adI_mul_jR_eq_mul_norm_det, w_mul, hΦ _ _ (off_mul w hn g y), Units.val_mul, det_mul, norm_mul]
  rw [Real.mul_rpow a0.le Y0.le, Real.mul_rpow a1.le Y0.le, Real.mul_rpow D0.le Y0.le]
  have : ‖(y.val).det‖ ^ σ * ‖(y.val).det‖ ^ (-τ) * ‖(y.val).det‖ ^ (-(σ - τ)) = 1 := by
    rw [← Real.rpow_add Y0, ← Real.rpow_add Y0]; ring_nf; simp
  calc _ = ad g ^ σ * adI g.1 ^ (-τ) * ‖(g.1.1 w).val.det‖ ^ (-(σ - τ)) * Φ' (lr g) *
      (‖(y.val).det‖ ^ σ * ‖(y.val).det‖ ^ (-τ) * ‖(y.val).det‖ ^ (-(σ - τ))) := by ring
    _ = _ := by rw [this, mul_one]
theorem hS2 (hn : 0 < n) {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ x, 0 ≤ Φ' x) (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x')
    (σ τ : ℝ) (b : GL (Fin n) ℝ) (x : G K n) :
    ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, (RankinSelbergCharacterAt w σ (x * jR w (k.1 * b)) * Φ2 Φ' (x * jR w (k.1 * b)) * hwr w (-τ) (x * jR w (k.1 * b))) *
      qq w (σ - τ) (x * jR w (k.1 * b)) ∂LocalHarmonicAnalysis.Lr.hm _ =
      (RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w (-τ) x) * qq w (σ - τ) x * ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * b)) ∂LocalHarmonicAnalysis.Lr.hm _ := by
  simp only [H1q w hn h0, Rr_mul_jR w hn hΦ, w_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sph, mul_assoc]
def cc (n : ℕ) (Φw : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))
theorem centralOrbitIntegral_bt_realPlace (hn : 0 < n) (g : G K n) : CentralOrbitIntegral (zw w) (bt w) g = 1 := by
  have N0 := nw_lr_pos_realPlace w hn g
  have e : ∀ u : ℝ, bt w (zw w u * g) = (Set.Icc (-(Real.log (nw w (lr g))) / 2) ((2 - Real.log (nw w (lr g))) / 2)).indicator 1 u := by
    intro u
    rw [bt, nw_lr_zw_mul_realPlace w hn, Real.log_mul (Real.exp_pos _).ne' N0.ne', Real.log_exp]
    simp only [Set.indicator, Set.mem_Icc]
    congr 1; apply propext; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [CentralOrbitIntegral, e]
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; ring_nf; simp
theorem centralOrbitIntegral_radial_realPlace (hn : 0 < n) (Φw : ℝ → ℝ) (s : ℝ) (g : G K n) :
    CentralOrbitIntegral (zw w) (fun g => ENNReal.ofReal (Φw (nw w (lr g)) * nw w (lr g) ^ ((n : ℝ) * s))) g = cc n Φw s := by
  have N0 := nw_lr_pos_realPlace w hn g
  set c := Real.log (nw w (lr g)) / 2
  have e : ∀ u : ℝ, ENNReal.ofReal (Φw (nw w (lr (zw w u * g))) * nw w (lr (zw w u * g)) ^ ((n : ℝ) * s)) =
      (fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))) (u + c) := by
    intro u
    have : Real.exp (2 * u) * nw w (lr g) = Real.exp (2 * (u + c)) := by
      rw [show 2 * (u + c) = 2 * u + Real.log (nw w (lr g)) by simp [c]; ring, Real.exp_add, Real.exp_log N0]
    simp only [nw_lr_zw_mul_realPlace w hn, this]
    rw [← Real.exp_mul]; congr 3; ring
  simp only [CentralOrbitIntegral, e]
  exact lintegral_add_right_eq_self (fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * s * u))) c
theorem scal_val (u : ℝ) : ((scal n u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Real.exp (2 * u) • 1 := by
  simp [scal, GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]
theorem scal_inv_val (u : ℝ) : (((scal n u)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Real.exp (2 * -u) • 1 := by
  have : (scal n u)⁻¹ = scal n (-u) := inv_eq_of_mul_eq_one_right (Units.ext (by
    rw [Units.val_mul, scal_val, scal_val, Units.val_one, smul_mul_smul_comm, one_mul, ← Real.exp_add]
    simp))
  rw [this, scal_val]
theorem scal_cont : Continuous (scal n) := Units.continuous_iff.2 ⟨by
  show Continuous fun u => ((scal n u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  simp_rw [scal_val]; fun_prop, by
  show Continuous fun u => (((scal n u)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  simp_rw [scal_inv_val]; fun_prop⟩
theorem lr_cont' : Continuous (lr : G K n → _) := RankinSelbergTheory.C2.lr_cont
theorem continuous_nw_lr_realPlace : Continuous fun g : G K n => nw w (lr g) := by
  unfold nw
  exact (continuous_finsetSum _ fun i _ => (((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp
    ((continuous_apply i).comp lr_cont')))).norm).pow 2).sqrt
theorem hzm : Measurable fun p : G K n × ℝ => zw w p.2 * p.1 := by
  refine Continuous.measurable ?_
  simp only [zw]
  exact ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp (scal_cont.comp continuous_snd)).mul continuous_fst
def rad (Φw : ℝ → ℝ) (s : ℝ) (g : G K n) : ℝ≥0∞ := ENNReal.ofReal (Φw (nw w (lr g)) * nw w (lr g) ^ ((n : ℝ) * s))
theorem m_rad {Φw : ℝ → ℝ} (mΦw : Measurable Φw) (s : ℝ) : Measurable (rad w (n := n) (K := K) Φw s) :=
  ENNReal.measurable_ofReal.comp ((mΦw.comp (continuous_nw_lr_realPlace w).measurable).mul ((continuous_nw_lr_realPlace w).measurable.pow_const _))
theorem m_Φ2 {Φ' : AdelicRowVector K (Fin n) → ℝ} (mΦ' : Measurable Φ') : Measurable (Φ2 (n := n) Φ') :=
  ENNReal.measurable_ofReal.comp (mΦ'.comp lr_cont'.measurable)
theorem measurable_bt_realPlace : Measurable (bt w (n := n) (K := K)) :=
  (measurable_one.indicator measurableSet_Icc).comp (Real.measurable_log.comp (continuous_nw_lr_realPlace w).measurable)
theorem rad_rat (hn : 0 < n) (Φw : ℝ → ℝ) (s : ℝ) {γ : G K n} (h : γ ∈ ΓR K n 0) (g : G K n) : rad w Φw s (γ * g) = rad w Φw s g := by
  rw [rad, rad, lr_rational_mul_realPlace hn h]
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
theorem conv (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) {Φw : ℝ → ℝ} (mΦw : Measurable Φw) {Φ' : AdelicRowVector K (Fin n) → ℝ} (mΦ' : Measurable Φ')
    (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') (s : ℝ) {X : G K n → ℝ≥0∞} (mX : Measurable X)
    (lX : ∀ γ ∈ ΓR K n 0, ∀ g, X (γ * g) = X g) (zX : ∀ u g, X (zw w u * g) = X g) :
    ∫⁻ g in DN, X g * rad w Φw s g * Φ2 Φ' g ∂μ = cc n Φw s * ∫⁻ g in DN, X g * bt w g * Φ2 Φ' g ∂μ := by
  have hinv : ∀ h : G K n → ℝ≥0∞, Measurable h → IsLeftInvariantUnder₂ (ΓR K n 0 : Set (G K n)) h → ∀ y : G K n,
      ∫⁻ x, h (x * y) ∂μ.restrict DN = ∫⁻ x, h x ∂μ.restrict DN := fun h _ lh y => setLIntegral_mul_right_of_rational_invariant hD lh y
  have c := cen (μ0 := μ.restrict DN) (Γ := (ΓR K n 0 : Set (G K n))) (z := zw w) hinv (zw_mul_comm_realPlace w) (zw_neg_eq_inv_realPlace w) (hzm w)
    (F := fun g => X g * Φ2 Φ' g) (ρ1 := rad w Φw s) (ρ2 := bt w) (mX.mul (m_Φ2 mΦ')) (m_rad w mΦw s) (measurable_bt_realPlace w)
    (fun γ hγ g => by simp only [lX γ hγ, Φ2_rat w hΦ hn hγ]) (fun u g => by simp only [zX, Φ2_z w hΦ hn])
    (fun γ hγ g => rad_rat w hn Φw s hγ g) (fun γ hγ g => bt_rational_mul_realPlace w hn hγ g)
  have q : ∀ g, CentralOrbitIntegral (zw w) (rad w Φw s) g = cc n Φw s := fun g => centralOrbitIntegral_radial_realPlace w hn Φw s g
  simp only [centralOrbitIntegral_bt_realPlace w hn, q, mul_one] at c
  calc ∫⁻ g in DN, X g * rad w Φw s g * Φ2 Φ' g ∂μ = ∫⁻ g in DN, X g * Φ2 Φ' g * rad w Φw s g ∂μ :=
        lintegral_congr fun g => by ring
    _ = ∫⁻ g in DN, X g * Φ2 Φ' g * bt w g * cc n Φw s ∂μ := c
    _ = _ := by
        rw [← lintegral_const_mul (f := fun g => X g * bt w g * Φ2 Φ' g) _ ((mX.mul (measurable_bt_realPlace w)).mul (m_Φ2 mΦ'))]
        exact lintegral_congr fun g => by ring
end RankinSelbergTheory.H.R
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K)
def CompactAverageNormSqReal (W : G K n → ℂ) (g : G K n) : ℝ≥0∞ := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (g * jR w k.1)‖ₑ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
theorem measurable_compactAverageNormSqReal {W : G K n → ℂ} (hW : Continuous W) : Measurable (CompactAverageNormSqReal w W) := by
  have : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => ‖W (p.1 * jR w p.2.1)‖ₑ ^ 2 :=
    ((hW.comp (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp (continuous_subtype_val.comp continuous_snd)))).measurable.enorm).pow_const 2
  exact this.lintegral_prod_right'
theorem compactAverageNormSqReal_mul_jR (W : G K n → ℂ) {k : GL (Fin n) ℝ} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (g : G K n) : CompactAverageNormSqReal w W (g * jR w k) = CompactAverageNormSqReal w W g := by
  simp only [CompactAverageNormSqReal, mul_assoc, ← map_mul]
  exact lintegral_mul_left_eq_self (fun k' : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => ‖W (g * jR w k'.1)‖ₑ ^ 2) ⟨k, hk⟩
theorem compactAverageNormSqReal_mul_left {W : G K n → ℂ} {x : G K n} (h : ∀ g, ‖W (x * g)‖ = ‖W g‖) (g : G K n) : CompactAverageNormSqReal w W (x * g) = CompactAverageNormSqReal w W g := by
  simp only [CompactAverageNormSqReal, mul_assoc, enorm_eq_nnnorm, ← coe_nnnorm]; congr 1; funext k; simp [← norm_toNNReal, h]
theorem cc_holder {Φw : ℝ → ℝ} (mΦw : Measurable Φw) (h0 : ∀ r, 0 ≤ Φw r) (σ τ : ℝ) :
    cc n Φw σ ≤ cc n Φw (σ - τ) ^ (1 / 2 : ℝ) * cc n Φw (σ + τ) ^ (1 / 2 : ℝ) := by
  set f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ - τ) * u)) ^ (1 / 2 : ℝ)
  set g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ + τ) * u)) ^ (1 / 2 : ℝ)
  have mf : Measurable f := (ENNReal.measurable_ofReal.comp ((mΦw.comp (by fun_prop)).mul (by fun_prop))).pow_const _
  have mg : Measurable g := (ENNReal.measurable_ofReal.comp ((mΦw.comp (by fun_prop)).mul (by fun_prop))).pow_const _
  have e : ∀ u, ENNReal.ofReal (Φw (Real.exp (2 * u)) * Real.exp (2 * n * σ * u)) = (f * g) u := fun u => by
    simp only [f, g, Pi.mul_apply]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (h0 _) (Real.exp_pos _).le)]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (h0 _) (Real.exp_pos _).le)
      (mul_nonneg (h0 _) (Real.exp_pos _).le)) (by norm_num)]
    congr 1
    have : Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ - τ) * u) * (Φw (Real.exp (2 * u)) * Real.exp (2 * n * (σ + τ) * u)) =
        (Φw (Real.exp (2 * u)) * Real.exp (2 * n * σ * u)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; push_cast
      rw [mul_mul_mul_comm, ← Real.exp_add, sq]; ring_nf
    rw [this, ← Real.rpow_mul (mul_nonneg (h0 _) (Real.exp_pos _).le)]; norm_num
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two mf.aemeasurable mg.aemeasurable
  simp only [f, g, ← ENNReal.rpow_mul] at this
  norm_num at this
  simp only [cc, e]
  exact this
theorem enorm_le_mul_compactAverageNormSqReal_rpow {W : G K n → ℂ} (hW : Continuous W) {C : ℝ}
    (h : ∀ g, ‖W g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (g * jR w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _) (g : G K n) :
    ‖W g‖ₑ ≤ ENNReal.ofReal (Real.sqrt C) * CompactAverageNormSqReal w W g ^ (1 / 2 : ℝ) := by
  set I := ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (g * jR w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
  have I0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  have c : Continuous fun k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => ‖W (g * jR w k.1)‖ ^ 2 :=
    ((hW.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp continuous_subtype_val))).norm).pow 2
  have eI : ENNReal.ofReal I = CompactAverageNormSqReal w W g := by
    rw [ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => by positivity), CompactAverageNormSqReal]
    congr 1; funext k; rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_pow (norm_nonneg _)]
  rcases lt_or_ge C 0 with hC | hC
  · have : ‖W g‖ ^ 2 ≤ 0 := (h g).trans (mul_nonpos_of_nonpos_of_nonneg hC.le I0)
    have : W g = 0 := by simpa using (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (by positivity))
    simp [this]
  rw [← ofReal_norm_eq_enorm, ← eI, ENNReal.ofReal_rpow_of_nonneg I0 (by norm_num), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_sq (norm_nonneg (W g))]
  exact Real.sqrt_le_sqrt (h g)
theorem wt_id (hn : 0 < n) {Φw : ℝ → ℝ} {Φ' : AdelicRowVector K (Fin n) → ℝ} (h0 : ∀ r, 0 ≤ Φw r) (h1 : ∀ x, 0 ≤ Φ' x) (σ τ : ℝ) (g : G K n) :
    ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) =
      RankinSelbergCharacterAt w σ g * hwr w τ g * rad w Φw (σ + τ) g * Φ2 Φ' g := by
  have a0 := ad_pos' g; have a1 := zero_lt_adI_realPlace g.1; have N0 := nw_lr_pos_realPlace w hn g
  simp only [RankinSelbergCharacterAt, hwr, rad, Φ2]
  rw [← ENNReal.ofReal_mul (mul_nonneg (h0 _) (h1 _)), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg a0.le _)
    (Real.rpow_nonneg N0.le _)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _)
    (Real.rpow_nonneg N0.le _)) (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg N0.le _))
      (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))) (mul_nonneg (h0 _) (Real.rpow_nonneg N0.le _)))]
  congr 1
  have : nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * τ) * nw w (lr g) ^ ((n : ℝ) * (σ + τ)) = 1 := by
    rw [← Real.rpow_add N0, ← Real.rpow_add N0]; ring_nf; simp
  calc _ = Φw (nw w (lr g)) * Φ' (lr g) * (ad g ^ σ * adI g.1 ^ τ) *
      (nw w (lr g) ^ (-(n : ℝ) * σ) * nw w (lr g) ^ (-(n : ℝ) * τ) * nw w (lr g) ^ ((n : ℝ) * (σ + τ))) := by rw [this, mul_one]
    _ = _ := by ring
theorem radialWeight_pair (hn : 0 < n) (τ : ℝ) (g : G K n) : hwr w (-τ) g * hwr w τ g = 1 := by
  have a1 := zero_lt_adI_realPlace g.1; have N0 := nw_lr_pos_realPlace w hn g
  simp only [hwr]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg a1.le _) (Real.rpow_nonneg N0.le _))]
  have : adI g.1 ^ (-τ) * nw w (lr g) ^ (-(n : ℝ) * -τ) * (adI g.1 ^ τ * nw w (lr g) ^ (-(n : ℝ) * τ)) = 1 := by
    rw [mul_mul_mul_comm, ← Real.rpow_add a1, ← Real.rpow_add N0]; ring_nf; simp
  rw [this, ENNReal.ofReal_one]
def Zs : Set (G K n) := (ΓR K n 0 : Set (G K n)) ∪ Set.range (zw w)
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
theorem leftInvariant_leftInvarianceSetReal {f : G K n → ℝ≥0∞} (l : ∀ γ ∈ ΓR K n 0, ∀ g, f (γ * g) = f g) (z : ∀ u g, f (zw w u * g) = f g) :
    IsLeftInvariantUnder₂ (Zs w) f := by
  rintro x (hx | ⟨u, rfl⟩) g
  · exact l x hx g
  · exact z u g
theorem lintegral_mul_right_withDensity (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) (f : G K n → ℝ≥0∞) (mf : Measurable f) (lf : IsLeftInvariantUnder₂ (Zs w) f) (y : GL (Fin n) ℝ) :
    ∫⁻ x, f (x * jR w y) ∂(μ.restrict DN).withDensity (bt w) = ∫⁻ x, f x ∂(μ.restrict DN).withDensity (bt w) := by
  have hinv : ∀ h : G K n → ℝ≥0∞, Measurable h → IsLeftInvariantUnder₂ (ΓR K n 0 : Set (G K n)) h → ∀ y : G K n,
      ∫⁻ x, h (x * y) ∂μ.restrict DN = ∫⁻ x, h x ∂μ.restrict DN := fun h _ lh y => setLIntegral_mul_right_of_rational_invariant hD lh y
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_realPlace w) (show Measurable fun x => f (x * jR w y) from mf.comp (measurable_mul_const _)),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_realPlace w) mf]
  have := cen_inv (μ0 := μ.restrict DN) (Γ := (ΓR K n 0 : Set (G K n))) (z := zw w) hinv (zw_mul_comm_realPlace w) (zw_neg_eq_inv_realPlace w) (hzm w)
    (fun y => measurable_mul_const y) (measurable_bt_realPlace w) (fun γ hγ g => bt_rational_mul_realPlace w hn hγ g) (centralOrbitIntegral_bt_realPlace w hn) mf
    (fun γ hγ g => lf γ (Or.inl hγ) g) (fun u g => lf _ (Or.inr ⟨u, rfl⟩) g) (jR w y)
  simpa only [Pi.mul_apply, mul_comm (bt w _)] using this
theorem radialWeight_zero (g : G K n) : hwr w 0 g = 1 := by simp [hwr]
theorem measurable_mul_jR_mul (y : GL (Fin n) ℝ) : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => p.1 * jR w (p.2.1 * y) :=
  (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp ((continuous_subtype_val.comp continuous_snd).mul continuous_const))).measurable
theorem lintegral_compactAverageNormSqReal_mul (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) {W : G K n → ℂ} (cW : Continuous W) (lW : IsLeftInvariantUnder₂ (Zs w) fun g => ‖W g‖ₑ ^ 2)
    {H : G K n → ℝ≥0∞} (mH : Measurable H) (lH : IsLeftInvariantUnder₂ (Zs w) H) (kH : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, H (g * jR w k) = H g) :
    ∫⁻ x, CompactAverageNormSqReal w W x * H x ∂(μ.restrict DN).withDensity (bt w) = ∫⁻ x, ‖W x‖ₑ ^ 2 * H x ∂(μ.restrict DN).withDensity (bt w) := by
  set ν := (μ.restrict DN).withDensity (bt w)
  have mf : Measurable fun x => ‖W x‖ₑ ^ 2 * H x := (cW.measurable.enorm.pow_const 2).mul mH
  have lf : IsLeftInvariantUnder₂ (Zs w) fun x => ‖W x‖ₑ ^ 2 * H x := lW.mul lH
  have e : ∀ x, CompactAverageNormSqReal w W x * H x = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (x * jR w k.1)‖ₑ ^ 2 * H (x * jR w k.1) ∂LocalHarmonicAnalysis.Lr.hm _ := fun x => by
    simp only [kH _ (Subtype.prop _), CompactAverageNormSqReal]
    exact (lintegral_mul_const _ ((cW.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp continuous_subtype_val))).measurable.enorm.pow_const 2)).symm
  have mp : Measurable fun p : G K n × LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n => p.1 * jR w p.2.1 :=
    (continuous_fst.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp (continuous_subtype_val.comp continuous_snd))).measurable
  have jm : Measurable (Function.uncurry fun (x : G K n) (k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) => ‖W (x * jR w k.1)‖ₑ ^ 2 * H (x * jR w k.1)) :=
    mf.comp mp
  calc ∫⁻ x, CompactAverageNormSqReal w W x * H x ∂ν = ∫⁻ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (x * jR w k.1)‖ₑ ^ 2 * H (x * jR w k.1) ∂LocalHarmonicAnalysis.Lr.hm _ ∂ν :=
        lintegral_congr fun x => e x
    _ = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ∫⁻ x, ‖W (x * jR w k.1)‖ₑ ^ 2 * H (x * jR w k.1) ∂ν ∂LocalHarmonicAnalysis.Lr.hm _ :=
        lintegral_lintegral_swap jm.aemeasurable
    _ = ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ∫⁻ x, ‖W x‖ₑ ^ 2 * H x ∂ν ∂LocalHarmonicAnalysis.Lr.hm _ :=
        lintegral_congr fun k => lintegral_mul_right_withDensity w hD hn _ mf lf k.1
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
end RankinSelbergTheory.H.R
end
end
section
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H.R
open AutomorphicRepresentationsGL SymplecticTransfer
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K)
variable {μ : Measure (G K n)} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {DN : Set (G K n)}
structure WhittakerTypeRealPlace (W : G K n → ℂ) (C : ℝ) : Prop where
  cont : Continuous W
  rat : ∀ γ ∈ ΓR K n 0, ∀ g, ‖W (γ * g)‖ = ‖W g‖
  cen : ∀ u g, ‖W (zw w u * g)‖ = ‖W g‖
  norm_sq_le_compact_average : ∀ g, ‖W g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖W (g * jR w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm _
theorem WhittakerTypeRealPlace.lFq {W : G K n → ℂ} {C} (h : WhittakerTypeRealPlace w W C) : IsLeftInvariantUnder₂ (Zs w) (CompactAverageNormSqReal w W) :=
  leftInvariant_leftInvarianceSetReal w (fun γ hγ g => compactAverageNormSqReal_mul_left w (fun g => h.rat γ hγ g) g) (fun u g => compactAverageNormSqReal_mul_left w (fun g => h.cen u g) g)
theorem WhittakerTypeRealPlace.lW2 {W : G K n → ℂ} {C} (h : WhittakerTypeRealPlace w W C) : IsLeftInvariantUnder₂ (Zs w) fun g => ‖W g‖ₑ ^ 2 :=
  leftInvariant_leftInvarianceSetReal w (fun γ hγ g => by simp only [← ofReal_norm, h.rat γ hγ g]) (fun u g => by simp only [← ofReal_norm, h.cen u g])
variable {Φw : ℝ → ℝ} {Φ' : AdelicRowVector K (Fin n) → ℝ}
theorem key (hD : IsRationalFundamentalDomain 0 μ DN) (hn : 0 < n) (mΦw : Measurable Φw) (h0w : ∀ r, 0 ≤ Φw r) (mΦ' : Measurable Φ')
    (h0' : ∀ x, 0 ≤ Φ' x) (hΦ : ∀ x x', Off w x x' → Φ' x = Φ' x') {W W' : G K n → ℂ} {C C' : ℝ} (hW : WhittakerTypeRealPlace w W C)
    (hW' : WhittakerTypeRealPlace w W' C') (a : GL (Fin n) ℝ) (σ τ : ℝ) :
    ∫⁻ g in DN, ‖W (g * jR w a)‖ₑ * ‖W' g‖ₑ * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal (Real.sqrt C') *
      ((∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-((σ - τ) • vv n)) (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _) *
        ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _) ^ (1 / 2 : ℝ) *
      ((∫⁻ g in DN, ‖W g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ (-τ))) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ g in DN, ‖W' g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ)) ∂μ) ^ (1 / 2 : ℝ)) := by
  set ν := (μ.restrict DN).withDensity (bt w)
  set c1 := ENNReal.ofReal (Real.sqrt C); set c2 := ENNReal.ofReal (Real.sqrt C')
  set Fs := fun g => CompactAverageNormSqReal w W g ^ (1 / 2 : ℝ); set Gs := fun g => CompactAverageNormSqReal w W' g ^ (1 / 2 : ℝ)
  set H1 := fun g => RankinSelbergCharacterAt w σ g * Φ2 Φ' g * hwr w (-τ) g
  set H2 := fun g => RankinSelbergCharacterAt w σ g * Φ2 Φ' g * hwr w τ g
  set Wt := fun g => RankinSelbergCharacterAt w σ g * Φ2 Φ' g
  set S1 := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph (-((σ - τ) • vv n)) (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _
  set S2 := ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ENNReal.ofReal (LocalHarmonicAnalysis.Lr.ph 0 (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _
  have mHs : ∀ s, Measurable (RankinSelbergCharacterAt w (n := n) (K := K) s) := fun s =>
    ENNReal.measurable_ofReal.comp ((ad_cont.measurable.pow_const _).mul ((continuous_nw_lr_realPlace w).measurable.pow_const _))
  have adIc : Continuous fun g : G K n => adI g.1 := (ad_cont (K := K) (ι := Fin n)).comp (continuous_fst.prodMk continuous_const)
  have mhw : ∀ s, Measurable (hwr w (n := n) (K := K) s) := fun s =>
    ENNReal.measurable_ofReal.comp ((adIc.measurable.pow_const _).mul ((continuous_nw_lr_realPlace w).measurable.pow_const _))
  have mq : Measurable (qq w (n := n) (K := K) (σ - τ)) :=
    ENNReal.measurable_ofReal.comp ((continuous_ph_real _).measurable.comp (continuous_apply w |>.comp (continuous_fst.comp continuous_fst)).measurable)
  have mFs : Measurable Fs := (measurable_compactAverageNormSqReal w hW.cont).pow_const _
  have mGs : Measurable Gs := (measurable_compactAverageNormSqReal w hW'.cont).pow_const _
  have mH1 : Measurable H1 := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
  have mH2 : Measurable H2 := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
  have mWt : Measurable Wt := (mHs σ).mul (m_Φ2 mΦ')
  have lFs : IsLeftInvariantUnder₂ (Zs w) Fs := (hW.lFq w).pow _
  have lGs : IsLeftInvariantUnder₂ (Zs w) Gs := (hW'.lFq w).pow _
  have lHs : ∀ s, IsLeftInvariantUnder₂ (Zs w) (RankinSelbergCharacterAt w (n := n) s) := fun s => leftInvariant_leftInvarianceSetReal w (fun γ hγ g => Hs_rat w hn s hγ g) (fun u g => Hs_z w hn s u g)
  have lhw : ∀ s, IsLeftInvariantUnder₂ (Zs w) (hwr w (n := n) s) := fun s => leftInvariant_leftInvarianceSetReal w (fun γ hγ g => radialWeight_rat w hn s hγ g) (fun u g => radialWeight_central_mul w hn s u g)
  have lΦ2 : IsLeftInvariantUnder₂ (Zs w) (Φ2 (n := n) Φ') := leftInvariant_leftInvarianceSetReal w (fun γ hγ g => Φ2_rat w hΦ hn hγ g) (fun u g => Φ2_z w hΦ hn u g)
  have lq : IsLeftInvariantUnder₂ (Zs w) (qq w (n := n) (σ - τ)) := leftInvariant_leftInvarianceSetReal w (fun γ hγ g => qq_rational_mul_realPlace w hn _ hγ g) (fun u g => qq_zw_mul_realPlace w _ u g)
  have lH1 : IsLeftInvariantUnder₂ (Zs w) H1 := ((lHs σ).mul lΦ2).mul (lhw _)
  have lH2 : IsLeftInvariantUnder₂ (Zs w) H2 := ((lHs σ).mul lΦ2).mul (lhw _)
  have lWt : IsLeftInvariantUnder₂ (Zs w) Wt := (lHs σ).mul lΦ2
  have kFs : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) Fs := fun k hk x => by simp only [Fs, compactAverageNormSqReal_mul_jR w W hk]
  have kGs : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) Gs := fun k hk x => by simp only [Gs, compactAverageNormSqReal_mul_jR w W' hk]
  have kH1 : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) H1 := fun k hk x => by simp only [H1, Hs_K w hn σ hk, Phi2_mul_jR w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]
  have kH2 : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) H2 := fun k hk x => by simp only [H2, Hs_K w hn σ hk, Phi2_mul_jR w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]
  have kWt : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) Wt := fun k hk x => by simp only [Wt, Hs_K w hn σ hk, Phi2_mul_jR w hΦ hn]
  have kq : IsRightInvariantUnder₄ (jR w) (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n) (qq w (σ - τ)) := fun k hk x => qq_mul_jR_of_mem_KU w _ hk x
  have hWW : ∀ x, Wt x ^ 2 ≤ H1 x * H2 x := fun x => le_of_eq (by
    simp only [Wt, H1, H2]
    rw [show RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w (-τ) x * (RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w τ x) =
      (RankinSelbergCharacterAt w σ x * Φ2 Φ' x) ^ 2 * (hwr w (-τ) x * hwr w τ x) by ring, radialWeight_pair w hn, mul_one])
  have q0 : ∀ x : G K n, qq w (σ - τ) x ≠ 0 := fun x => by simp [qq, LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos]
  have qt : ∀ x : G K n, qq w (σ - τ) x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hS1' : ∀ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, qq w (σ - τ) (x * jR w (k.1 * a)) ∂LocalHarmonicAnalysis.Lr.hm _ = qq w (σ - τ) x * S1 := fun x => by
    simp only [qq, w_mul]; exact sph _ _ _
  have hS2' : ∀ x, ∫⁻ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, H1 (x * jR w (k.1 * a⁻¹)) * qq w (σ - τ) (x * jR w (k.1 * a⁻¹)) ∂LocalHarmonicAnalysis.Lr.hm _ =
      H1 x * qq w (σ - τ) x * S2 := fun x => hS2 w hn h0' hΦ σ τ a⁻¹ x
  have sch := schur (lintegral_mul_right_withDensity w hD hn) (fun y => measurable_mul_const _) (measurable_mul_jR_mul w) mFs mGs mH1 mH2 mq mWt lFs lGs lH1 lq lWt
    kFs kGs kH1 kq kWt q0 qt hWW a hS1' hS2'
  have sq : ∀ f : ℝ≥0∞, (f ^ (1 / 2 : ℝ)) ^ 2 = f := fun f => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have A : ∀ (V : G K n → ℂ) (D : ℝ) (hV : WhittakerTypeRealPlace w V D) (t : ℝ), cc n Φw (σ + t) *
      ∫⁻ x, (CompactAverageNormSqReal w V x ^ (1 / 2 : ℝ)) ^ 2 * (RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w t x) ∂ν =
      ∫⁻ g in DN, ‖V g‖ₑ ^ 2 * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ t)) ∂μ := by
    intro V D hV t
    have mH : Measurable fun x => RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w t x := ((mHs σ).mul (m_Φ2 mΦ')).mul (mhw _)
    simp only [sq]
    rw [lintegral_compactAverageNormSqReal_mul w hD hn hV.cont (hV.lW2 w) mH (((lHs σ).mul lΦ2).mul (lhw _)) (fun k hk g => by
      simp only [Hs_K w hn σ hk, Phi2_mul_jR w hΦ hn, radialWeight_mul_maximalCompact w hn _ hk]),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_realPlace w) (show Measurable fun x => ‖V x‖ₑ ^ 2 * (RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w t x)
        from (hV.cont.measurable.enorm.pow_const 2).mul mH)]
    have cv := conv w hD hn mΦw mΦ' hΦ (σ + t) (X := fun g => ‖V g‖ₑ ^ 2 * (RankinSelbergCharacterAt w σ g * hwr w t g))
      ((hV.cont.measurable.enorm.pow_const 2).mul ((mHs σ).mul (mhw t)))
      (fun γ hγ g => by simp only [(hV.lW2 w) γ (Or.inl hγ), Hs_rat w hn σ hγ, radialWeight_rat w hn t hγ])
      (fun u g => by simp only [(hV.lW2 w) _ (Or.inr ⟨u, rfl⟩), Hs_z w hn σ u, radialWeight_central_mul w hn t u])
    have e2 : ∫⁻ g in DN, ‖V g‖ₑ ^ 2 * (RankinSelbergCharacterAt w σ g * hwr w t g) * bt w g * Φ2 Φ' g ∂μ =
        ∫⁻ a in DN, ((bt w * (fun x => ‖V x‖ₑ ^ 2 * (RankinSelbergCharacterAt w σ x * Φ2 Φ' x * hwr w t x)) : G K n → ℝ≥0∞) a) ∂μ :=
      lintegral_congr fun g => by simp only [Pi.mul_apply]; ring
    rw [← e2, ← cv]
    refine lintegral_congr fun g => ?_
    rw [wt_id w hn h0w h0' σ t g]; ring
  have A1 := A W C hW (-τ); have A2 := A W' C' hW' τ
  rw [← sub_eq_add_neg] at A1
  have A1' : cc n Φw (σ - τ) * ∫⁻ x, Fs x ^ 2 * H1 x ∂ν = _ := A1
  have A2' : cc n Φw (σ + τ) * ∫⁻ x, Gs x ^ 2 * H2 x ∂ν = _ := A2
  set X0 := fun g => Fs (g * jR w a) * Gs g * RankinSelbergCharacterAt w σ g
  have mX0 : Measurable X0 := ((mFs.comp (measurable_mul_const _)).mul mGs).mul (mHs σ)
  have lX0 : ∀ γ ∈ ΓR K n 0, ∀ g, X0 (γ * g) = X0 g := fun γ hγ g => by
    simp only [X0, mul_assoc γ g, lFs γ (Or.inl hγ) (g * jR w a), lGs γ (Or.inl hγ) g, Hs_rat w hn σ hγ g]
  have zX0 : ∀ u g, X0 (zw w u * g) = X0 g := fun u g => by
    simp only [X0, mul_assoc (zw w u) g, lFs _ (Or.inr ⟨u, rfl⟩) (g * jR w a), lGs _ (Or.inr ⟨u, rfl⟩) g, Hs_z w hn σ u g]
  have cvX := conv w hD hn mΦw mΦ' hΦ σ mX0 lX0 zX0
  have step1 : ∫⁻ g in DN, ‖W (g * jR w a)‖ₑ * ‖W' g‖ₑ * (ENNReal.ofReal (Φw (nw w (lr g)) * Φ' (lr g)) *
      ENNReal.ofReal (ad g ^ σ)) ∂μ ≤ c1 * c2 * ∫⁻ g in DN, X0 g * rad w Φw σ g * Φ2 Φ' g ∂μ := by
    rw [← lintegral_const_mul (f := fun g => X0 g * rad w Φw σ g * Φ2 Φ' g) _ ((mX0.mul (m_rad w mΦw σ)).mul (m_Φ2 mΦ'))]
    refine lintegral_mono fun g => ?_
    have k1 := enorm_le_mul_compactAverageNormSqReal_rpow w hW.cont hW.norm_sq_le_compact_average (g * jR w a)
    have k2 := enorm_le_mul_compactAverageNormSqReal_rpow w hW'.cont hW'.norm_sq_le_compact_average g
    have e := wt_id w hn h0w h0' σ 0 g
    simp only [Real.rpow_zero, mul_one, radialWeight_zero, add_zero] at e
    rw [e]
    calc ‖W (g * jR w a)‖ₑ * ‖W' g‖ₑ * (RankinSelbergCharacterAt w σ g * rad w Φw σ g * Φ2 Φ' g) ≤
        (c1 * Fs (g * jR w a)) * (c2 * Gs g) * (RankinSelbergCharacterAt w σ g * rad w Φw σ g * Φ2 Φ' g) := by gcongr
      _ = _ := by simp only [X0]; ring
  have step4 : ∫⁻ g in DN, X0 g * bt w g * Φ2 Φ' g ∂μ = ∫⁻ x, Fs (x * jR w a) * (Gs x * Wt x) ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_bt_realPlace w) (show Measurable fun x => Fs (x * jR w a) * (Gs x * Wt x) from
      ((mFs.comp (measurable_mul_const _)).mul (mGs.mul mWt)))]
    exact lintegral_congr fun g => by simp only [X0, Wt, Pi.mul_apply]; ring
  have hol := cc_holder (n := n) mΦw h0w σ τ
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc _ ≤ c1 * c2 * ∫⁻ g in DN, X0 g * rad w Φw σ g * Φ2 Φ' g ∂μ := step1
    _ = c1 * c2 * (cc n Φw σ * ∫⁻ x, Fs (x * jR w a) * (Gs x * Wt x) ∂ν) := by rw [cvX, step4]
    _ ≤ c1 * c2 * (cc n Φw σ * ((S1 * S2) ^ (1 / 2 : ℝ) * ((∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)))) := by gcongr
    _ ≤ c1 * c2 * ((cc n Φw (σ - τ) ^ (1 / 2 : ℝ) * cc n Φw (σ + τ) ^ (1 / 2 : ℝ)) * ((S1 * S2) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)))) := by gcongr
    _ = c1 * c2 * (S1 * S2) ^ (1 / 2 : ℝ) * ((cc n Φw (σ - τ) * ∫⁻ x, Fs x ^ 2 * H1 x ∂ν) ^ (1 / 2 : ℝ) *
        (cc n Φw (σ + τ) * ∫⁻ x, Gs x ^ 2 * H2 x ∂ν) ^ (1 / 2 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg (cc n Φw (σ - τ)) _ h2, ENNReal.mul_rpow_of_nonneg (cc n Φw (σ + τ)) _ h2]; ring
    _ = _ := by rw [A1', A2']
end RankinSelbergTheory.H.R
end
end
