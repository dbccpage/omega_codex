import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def thetaNoConstantTerm : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isHodgeTateDatum p d e act c up →
    isLogHodgeTateDecomposition p d e c up th uu → ∀ j, constantCoeff (th j) = 0

def noLinearTermOfConstant : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (T0 : padicComplexPowerSeries p (d + 1 + e))
    (b : padicIntMvPowerSeries p (d + 1 + e)) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)) (κ : ℂ_[p]),
    isHodgeTateDatum p d e act c up →
    isLogHodgeTateDecomposition p d e c up th uu →
    T0 - C ((p : ℂ_[p])⁻¹) * mulPPullbackCp p T0 - senDerivation₂ p d e c th (seriesPadicIntToCp p b) = C κ →
    ∀ i, coeff (Finsupp.single i 1) b = 0

def eulerCommutesMulP : Prop :=
  ∀ (d e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (uu : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isHodgeTateDatum p d e act c up →
    isLogHodgeTateDecomposition p d e c up th uu →
    ∀ f, senDerivation₂ p d e c th (mulPPullbackCp p f) = mulPPullbackCp p (senDerivation₂ p d e c th f)

def mulPEquationSolvable : Prop :=
  ∀ (h : ℕ) (b : MvPowerSeries (Fin h) ℤ_[p]), constantCoeff b = 0 →
    (∀ i, coeff (Finsupp.single i 1) b = 0) →
    ∃ F : MvPowerSeries (Fin h) ℚ_[p], constantCoeff F = 0 ∧
      (∀ i, coeff (Finsupp.single i 1) F = 0) ∧
      F - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] F = map PadicInt.Coe.ringHom b

def mulPEigenIsLog : Prop :=
  ∀ (h : ℕ) (f : padicComplexPowerSeries p h), mulPPullbackCp p f = C (p : ℂ_[p]) * f →
    f = ∑ i, C (coeff (Finsupp.single i 1) f) * logOneAddX₂ p i

def dworkLemma : Prop :=
  ∀ (h : ℕ) (F : MvPowerSeries (Fin h) ℚ_[p]) (b : MvPowerSeries (Fin h) ℤ_[p]), p ≠ 2 →
    constantCoeff F = 0 → (∀ i, coeff (Finsupp.single i 1) F = 0) → constantCoeff b = 0 →
    F - C ((p : ℚ_[p])⁻¹) * mulPPullback p ℚ_[p] F = map PadicInt.Coe.ringHom b →
    ∃ u : MvPowerSeries (Fin h) ℤ_[p], constantCoeff u = 1 ∧
      ∀ i, pderiv (R := ℚ_[p]) i (map PadicInt.Coe.ringHom u) =
        pderiv (R := ℚ_[p]) i F * map PadicInt.Coe.ringHom u

variable {p}

theorem mvPowerSeries_pderiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {h : ℕ}
    (i : Fin h) (f : MvPowerSeries (Fin h) R) :
    pderiv (R := S) i (map φ f) = map φ (pderiv (R := R) i f) := by
  ext n
  simp [coeff_pderiv, coeff_map, map_mul]

variable (p)

theorem senOperatorFormOfConstant_of_parts (h0 : thetaNoConstantTerm p) (h1 : noLinearTermOfConstant p)
    (h2 : eulerCommutesMulP p) (h3 : mulPEquationSolvable p) (h4 : mulPEigenIsLog p)
    (h5 : dworkLemma p) : senOperatorFormOfConstant p := by
  intro d e act c up T0 w0 b th uu hp hHT hlog hT0 hD
  obtain ⟨κ, hD⟩ := hD
  have hth := h0 d e act c up th uu hHT hlog
  have hlin := h1 d e act c up T0 b th uu κ hHT hlog hD
  set bb : padicIntMvPowerSeries p (d + 1 + e) := b - C (constantCoeff b) with hbb
  have hbb0 : constantCoeff bb = 0 := by simp [hbb]
  have hbb1 : ∀ i, coeff (Finsupp.single i 1) bb = 0 := by
    intro i
    rw [hbb, map_sub, hlin i, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
  obtain ⟨F, hF0, hF1, hF⟩ := h3 _ bb hbb0 hbb1
  obtain ⟨u, hu0, hu⟩ := h5 _ F bb hp hF0 hF1 hbb0 hF
  set q : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] with hq
  set Ft : padicComplexPowerSeries p (d + 1 + e) := map q F with hFt_def
  have hofZ : ∀ g : padicIntMvPowerSeries p (d + 1 + e),
      seriesPadicIntToCp p g = map q (map PadicInt.Coe.ringHom g) := by
    intro g
    ext I
    simp only [seriesPadicIntToCp, coeff_map]
    rfl
  set ut : padicComplexPowerSeries p (d + 1 + e) := seriesPadicIntToCp p u with hut_def
  have hdu : ∀ i, pderiv (R := ℂ_[p]) i ut = pderiv (R := ℂ_[p]) i Ft * ut := by
    intro i
    rw [hut_def, hofZ, hFt_def, mvPowerSeries_pderiv_map q, mvPowerSeries_pderiv_map q, hu i, map_mul]
  have hqp : q ((p : ℚ_[p])⁻¹) = (p : ℂ_[p])⁻¹ := by
    rw [map_inv₀, map_natCast]
  have hFt : Ft - C ((p : ℂ_[p])⁻¹) * mulPPullbackCp p Ft = seriesPadicIntToCp p bb := by
    have := congrArg (MvPowerSeries.map q) hF
    rw [map_sub, map_mul, map_C, hqp, mulPPullback_map] at this
    rw [hofZ]
    exact this
  have hE := h2 d e act c up th uu hHT hlog
  have hpne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hCp : (C (p : ℂ_[p]) : padicComplexPowerSeries p (d + 1 + e)) * C ((p : ℂ_[p])⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hpne, map_one]
  have hEb : senDerivation₂ p d e c th (seriesPadicIntToCp p b) = senDerivation₂ p d e c th (seriesPadicIntToCp p bb) := by
    have : seriesPadicIntToCp p b = seriesPadicIntToCp p bb + C ((rankOneBaseCp p).ι (constantCoeff b)) := by
      simp only [seriesPadicIntToCp, hbb, map_sub, map_C, sub_add_cancel]
    rw [this, eulerOperator_add₂, euler_C, add_zero]
  have hκ : κ = (w0 : ℂ_[p]) - (p : ℂ_[p])⁻¹ * w0 := by
    have := congrArg constantCoeff hD
    simp only [map_sub, map_mul, constantCoeff_C] at this
    rw [mulPPullbackCp, mulPPullback_const, hT0, constantCoeff_eulerOperator_eq_zero c th hth] at this
    rw [← this]
    ring
  set G : padicComplexPowerSeries p (d + 1 + e) := T0 - senDerivation₂ p d e c th Ft - C (w0 : ℂ_[p]) with hG_def
  have hEpp : senDerivation₂ p d e c th (mulPPullbackCp p Ft) =
      C (p : ℂ_[p]) * senDerivation₂ p d e c th Ft - C (p : ℂ_[p]) * senDerivation₂ p d e c th (seriesPadicIntToCp p bb) := by
    have hpF : mulPPullbackCp p Ft = C (p : ℂ_[p]) * Ft - C (p : ℂ_[p]) * seriesPadicIntToCp p bb := by
      rw [← hFt]
      linear_combination (-(mulPPullbackCp p Ft)) * hCp
    rw [hpF, eulerOperator_sub₂, euler_C_mul, euler_C_mul]
  have hG : mulPPullbackCp p G = C (p : ℂ_[p]) * G := by
    have e1 : mulPPullbackCp p G = mulPPullbackCp p T0 - mulPPullbackCp p (senDerivation₂ p d e c th Ft) -
        C (w0 : ℂ_[p]) := by
      rw [hG_def, mulPPullbackCp, mulPPullback_sub, mulPPullback_sub, mulPPullback_C]
      rfl
    rw [e1, ← hE, hEpp, hG_def]
    have hκC : (C κ : padicComplexPowerSeries p (d + 1 + e)) = C (w0 : ℂ_[p]) - C ((p : ℂ_[p])⁻¹) * C (w0 : ℂ_[p]) := by
      rw [hκ, map_sub, map_mul]
    rw [hEb, hκC] at hD
    linear_combination (-(C (p : ℂ_[p]))) * hD - (mulPPullbackCp p T0 - C (w0 : ℂ_[p])) * hCp
  have hGf := h4 _ G hG
  set la : Fin (d + 1 + e) → ℂ_[p] := fun i => coeff (Finsupp.single i 1) G with hla
  refine ⟨ut, fun j => ∑ i, la i * c j (Pi.single i 1),
    fun l => ∑ i, la i * up l (Pi.single i 1), ?_, ?_, ?_⟩
  · intro I
    rw [hut_def, seriesPadicIntToCp, coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
    exact PadicInt.norm_le_one _
  · rw [hut_def, seriesPadicIntToCp, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hu0, map_one, norm_one]
  · have hone : ∀ i, C (la i) * logOneAddX₂ p i =
        (∑ j, C (la i * c j (Pi.single i 1)) * th j) +
          ∑ l, C (la i * up l (Pi.single i 1)) * uu l := by
      intro i
      rw [hlog i, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
    have hsum : (∑ i, C (la i) * logOneAddX₂ p i : padicComplexPowerSeries p (d + 1 + e)) =
        (∑ j, C (∑ i, la i * c j (Pi.single i 1)) * th j) +
        ∑ l, C (∑ i, la i * up l (Pi.single i 1)) * uu l := by
      rw [Finset.sum_congr rfl fun i _ => hone i, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp only [map_sum, Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp only [map_sum, Finset.sum_mul]
    have hTf : T0 = C (w0 : ℂ_[p]) + senDerivation₂ p d e c th Ft + (∑ i, C (la i) * logOneAddX₂ p i) := by
      rw [← hGf, hG_def]
      ring
    rw [E_exp c th Ft ut hdu]
    rw [hsum] at hTf
    linear_combination ut * hTf

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
