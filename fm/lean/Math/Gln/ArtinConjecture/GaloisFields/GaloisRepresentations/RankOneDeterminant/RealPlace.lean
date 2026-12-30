import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.RealSigns
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open NumberField.InfinitePlace.Completion

theorem realDet_weilInduction_trivial : detReal (AutomorphicRepresentationsGL.weilInductionComplexReal {((0 : ℤ), (0 : ℂ))}) = (-1, 0) := by
  simp [AutomorphicRepresentationsGL.weilInductionComplexReal, SymmetricPowerDeduction.RI.D, detReal]
theorem realDet_trivial : detReal {((Sum.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))} = (1, 0) := by
  simp [detReal]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem real_place {χ' : (RamanujanSelberg.Ad K)ˣ →* Circle} {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hS : LocalCorrespondence.LocalDataNonempty) (hι : AdeleInclusionCompatible ι)
    (ω' φ1' φ0' : Fam K) (θ φ1 φ0 φ2 : Fam F) (hθ : Ind ω' θ) (h1 : Ind φ1' φ1) (h0 : Ind φ0' φ0)
    (h1R : ∀ w hw, φ1'.re w hw = Multiset.replicate 1 ((Sum.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ)))
    (h1C : ∀ w hw, φ1'.co w hw = Multiset.replicate 1 ((0 : ℤ), (0 : ℂ)))
    (h0R : ∀ w hw, φ0'.re w hw = Multiset.replicate 0 ((Sum.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ)))
    (h0C : ∀ w hw, φ0'.co w hw = Multiset.replicate 0 ((0 : ℤ), (0 : ℂ)))
    (x : ℝ) (eR : ∀ w : InfinitePlace K, w.IsReal → Bool) (tR : ∀ w : InfinitePlace K, w.IsReal → ℝ)
    (kC : ∀ w : InfinitePlace K, w.IsComplex → ℤ) (tC : ∀ w : InfinitePlace K, w.IsComplex → ℝ)
    (hωR : ∀ w h, ω'.re w h = {((Sum.inl (eR w h, tR w h) : SymmetricPowerDeduction.RI), x)})
    (hωC : ∀ w h, ω'.co w h = {(kC w h, (tC w h : ℂ) * I + x)})
    (hχR : ∀ w h (y : ℝˣ), (χ' (jR w h y) : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter (eR w h).toNat (tR w h * I) y)
    (hχC : ∀ w h (z : ℂˣ), (χ' (complexPlaceIdele w (ringEquivComplexOfIsComplex h) z) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (kC w h) (tC w h * I) z)
    (v : InfinitePlace F) (hv : v.IsReal) (e2 : Bool) (t2 : ℝ)
    (hχ2 : ∀ y : ℝˣ, (χ' (Units.map ι.toMonoidHom (jR v hv y)) : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter e2.toNat (t2 * I) y)
    (hφ2 : φ2.re v hv = {((Sum.inl (e2, t2) : SymmetricPowerDeduction.RI), (θ.n : ℝ) * x)}) :
    detReal (θ.re v hv + φ0.re v hv) = detReal (φ1.re v hv + φ2.re v hv) := by
  have hprod : ∀ y : ℝˣ, ArchimedeanLanglandsParameter.realQuasiCharacter e2.toNat (t2 * I) y =
      ∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (if h : w.1.IsReal then
        ArchimedeanLanglandsParameter.realQuasiCharacter (eR w.1 h).toNat (tR w.1 h * I) y else
        ArchimedeanLanglandsParameter.complexQuasiCharacter (kC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)) (tC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h) * I) (y : ℂ)) := by
    intro y
    rw [← hχ2, map_realIdele_eq_prod hS hι v hv y, map_prod]
    refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun w _ => ?_)
    unfold IdeleOverRealPlace
    split_ifs with h
    · exact hχR _ h y
    · exact hχC _ _ _
  have ht2 : t2 = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (if h : w.1.IsReal then tR w.1 h
      else 2 * tC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)) := by
    apply exp_param
    intro s
    have := hprod (Units.mk0 (Real.exp s) (Real.exp_pos s).ne')
    simp only [Units.val_mk0, realCharacter_exp₃] at this
    rw [this, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases h : w.1.IsReal
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, complexCharacter_exp₃]
  have hsg : (if e2 then -1 else 1 : ℤ) = ∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      (if h : w.1.IsReal then (if eR w.1 h then -1 else 1 : ℤ) else
        (-1) ^ (kC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)).natAbs) := by
    apply Int.cast_injective (α := ℂ)
    rw [sign_cast, Int.cast_prod]
    have := hprod (-1)
    simp only [Units.val_neg, Units.val_one, realCharacter_neg_one] at this
    rw [this]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases h : w.1.IsReal
    · rw [dif_pos h, dif_pos h, sign_cast]
    · rw [dif_neg h, dif_neg h]
      push_cast
      rw [complexCharacter_neg_one]
  have h0z : (∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, if h : w.1.IsReal then φ0'.re w.1 h
      else AutomorphicRepresentationsGL.weilInductionComplexReal (φ0'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h))) = 0 :=
    Finset.sum_eq_zero fun w _ => by split_ifs <;> simp [h0R, h0C, AutomorphicRepresentationsGL.weilInductionComplexReal]
  have hdim := θ.dimR v hv
  rw [hθ.2.1 v hv, dim_finsum] at hdim
  rw [hθ.2.1 v hv, h0.2.1 v hv, h0z, add_zero, h1.2.1 v hv, hφ2, ArtinGaloisProofs.MonomialFamilySmallness.realDet_add₂, realDet_finset_sum, realDet_finset_sum,
    realDet_singleton_inl]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hsg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases h : w.1.IsReal
    · simp only [dif_pos h]
      rw [hωR, realDet_singleton_inl, h1R, Multiset.replicate_one, realDet_trivial]; simp
    · simp only [dif_neg h]
      rw [hωC, realDet_weilInduction, h1C, Multiset.replicate_one, realDet_weilInduction_trivial]; simp [pow_succ, mul_comm]
  · simp only
    have e1 : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (detReal (if h : w.1.IsReal then φ1'.re w.1 h
        else AutomorphicRepresentationsGL.weilInductionComplexReal (φ1'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)))).2 = 0 := fun w => by
      by_cases h : w.1.IsReal
      · simp only [dif_pos h]; rw [h1R, Multiset.replicate_one, realDet_trivial]
      · simp only [dif_neg h]; rw [h1C, Multiset.replicate_one, realDet_weilInduction_trivial]
    have e2' : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, (detReal (if h : w.1.IsReal then ω'.re w.1 h
        else AutomorphicRepresentationsGL.weilInductionComplexReal (ω'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)))).2 =
        ((((if h : w.1.IsReal then ω'.re w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (ω'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h))).map
          fun c => SymmetricPowerDeduction.RI.dim c.1).sum : ℕ) : ℂ) * x + ((if h : w.1.IsReal then tR w.1 h
          else 2 * tC w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h) : ℝ) : ℂ) * I := fun w => by
      by_cases h : w.1.IsReal
      · simp only [dif_pos h]; rw [hωR, realDet_singleton_inl, dim_inl]; push_cast; ring
      · simp only [dif_neg h]; rw [hωC, realDet_weilInduction, dim_ind]; push_cast; ring
    rw [Finset.sum_eq_zero fun w _ => e1 w, zero_add, Finset.sum_congr rfl fun w _ => e2' w, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, hdim, ht2]
    push_cast; ring

end ArtinGaloisProofs.DeterminantRankOneFamily
