import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.PlacesAbove
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField ArtinGalois.Par Complex
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

theorem invLFactorReal_def (P : RealParameter₄) (s : ℂ) : invLFactorReal P s = (P.map fun a => SymmetricPowerDeduction.RI.RealWeilLFactorInv a.1 (s + (a.2 : ℂ))).prod := rfl
theorem realEpsilon_eq_prod (P : RealParameter₄) : epsilonReal P = (P.map fun a => WeilDeligneTheory.realEpsilon a.1 (0 + (a.2 : ℂ))).prod := rfl

theorem invLFactorReal_add (P Q : RealParameter₄) (s : ℂ) : invLFactorReal (P + Q) s = invLFactorReal P s * invLFactorReal Q s := by
  rw [invLFactorReal_def, invLFactorReal_def, invLFactorReal_def, Multiset.map_add, Multiset.prod_add]

theorem invLFactorComplex_add (P Q : ComplexParameter₅) (s : ℂ) : invLFactorComplex (P + Q) s = invLFactorComplex P s * invLFactorComplex Q s := by
  simp only [invLFactorComplex, Multiset.map_add, Multiset.prod_add]

theorem realEpsilon_add (P Q : RealParameter₄) : epsilonReal (P + Q) = epsilonReal P * epsilonReal Q := by
  rw [realEpsilon_eq_prod, realEpsilon_eq_prod, realEpsilon_eq_prod, Multiset.map_add, Multiset.prod_add]

theorem complexEpsilon_add (P Q : ComplexParameter₅) : epsilonComplex (P + Q) = epsilonComplex P * epsilonComplex Q := by
  simp only [epsilonComplex, Multiset.map_add, Multiset.prod_add]

theorem invLFactorReal_zero (s : ℂ) : invLFactorReal 0 s = 1 := by rw [invLFactorReal_def, Multiset.map_zero, Multiset.prod_zero]
theorem realEpsilon_zero : epsilonReal 0 = 1 := by rw [realEpsilon_eq_prod, Multiset.map_zero, Multiset.prod_zero]

theorem invLFactorReal_sum {ι : Type} (t : Finset ι) (P : ι → RealParameter₄) (s : ℂ) :
    invLFactorReal (∑ i ∈ t, P i) s = ∏ i ∈ t, invLFactorReal (P i) s := by
  induction t using Finset.induction_on with
  | empty => simp [invLFactorReal_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, invLFactorReal_add, ih]

theorem invLFactorComplex_sum {ι : Type} (t : Finset ι) (P : ι → ComplexParameter₅) (s : ℂ) :
    invLFactorComplex (∑ i ∈ t, P i) s = ∏ i ∈ t, invLFactorComplex (P i) s := by
  induction t using Finset.induction_on with
  | empty => simp [invLFactorComplex]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, invLFactorComplex_add, ih]

theorem realEpsilon_sum {ι : Type} (t : Finset ι) (P : ι → RealParameter₄) : epsilonReal (∑ i ∈ t, P i) = ∏ i ∈ t, epsilonReal (P i) := by
  induction t using Finset.induction_on with
  | empty => simp [realEpsilon_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, realEpsilon_add, ih]

theorem complexEpsilon_sum {ι : Type} (t : Finset ι) (P : ι → ComplexParameter₅) : epsilonComplex (∑ i ∈ t, P i) = ∏ i ∈ t, epsilonComplex (P i) := by
  induction t using Finset.induction_on with
  | empty => simp [epsilonComplex]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, complexEpsilon_add, ih]

theorem weilInductionComplexReal_cons (a : ℤ × ℂ) (P : ComplexParameter₅) : AutomorphicRepresentationsGL.weilInductionComplexReal (a ::ₘ P) =
    ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) + AutomorphicRepresentationsGL.weilInductionComplexReal P := by
  simp [AutomorphicRepresentationsGL.weilInductionComplexReal]

theorem invLFactorReal_one (a : ℤ × ℂ) (s : ℂ) :
    invLFactorReal ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) s =
      (Gammaℂ (s + a.2 + (a.1.natAbs : ℂ) / 2))⁻¹ := by
  have key : s + (a.2.re : ℂ) + (a.2.im : ℂ) * I = s + a.2 := by rw [add_assoc s, Complex.re_add_im]
  rw [invLFactorReal_def]
  unfold SymmetricPowerDeduction.RI.D
  split_ifs with hk
  · simp only [Multiset.map_singleton, Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv, PNat.mk_coe]
    rw [key]
  · have hk0 : a.1.natAbs = 0 := by omega
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, SymmetricPowerDeduction.RI.RealWeilLFactorInv, hk0, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
      add_zero, key, zero_div]
    rw [← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]

theorem realEpsilon_induced_eq_I_mul_I_pow (a : ℤ × ℂ) : epsilonReal ((SymmetricPowerDeduction.RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) =
    I * I ^ a.1.natAbs := by
  rw [realEpsilon_eq_prod]
  unfold SymmetricPowerDeduction.RI.D
  split_ifs with hk
  · simp only [Multiset.map_singleton, Multiset.prod_singleton, WeilDeligneTheory.realEpsilon, PNat.mk_coe]
    rw [pow_succ]; ring
  · have hk0 : a.1.natAbs = 0 := by omega
    simp [WeilDeligneTheory.realEpsilon, hk0]

theorem invLFactorReal_weilInductionComplexReal (P : ComplexParameter₅) (s : ℂ) : invLFactorReal (AutomorphicRepresentationsGL.weilInductionComplexReal P) s = invLFactorComplex P s := by
  induction P using Multiset.induction_on with
  | empty => simp [invLFactorComplex, AutomorphicRepresentationsGL.weilInductionComplexReal, invLFactorReal_zero]
  | cons a P ih =>
    rw [weilInductionComplexReal_cons, invLFactorReal_add, ih, invLFactorReal_one]
    simp [invLFactorComplex, Multiset.map_cons, Multiset.prod_cons]

theorem epsR_weilInductionComplexReal (P : ComplexParameter₅) : epsilonReal (AutomorphicRepresentationsGL.weilInductionComplexReal P) = I ^ Multiset.card P * epsilonComplex P := by
  induction P using Multiset.induction_on with
  | empty => simp [epsilonComplex, AutomorphicRepresentationsGL.weilInductionComplexReal, realEpsilon_zero]
  | cons a P ih =>
    rw [weilInductionComplexReal_cons, realEpsilon_add, ih, realEpsilon_induced_eq_I_mul_I_pow]
    simp only [epsilonComplex, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    ring

theorem invLFactorComplex_neg (P : ComplexParameter₅) (s : ℂ) : invLFactorComplex (P.map fun a => (-a.1, a.2)) s = invLFactorComplex P s := by
  simp [invLFactorComplex, Multiset.map_map, Function.comp_def]

theorem complexEpsilon_map_neg (P : ComplexParameter₅) : epsilonComplex (P.map fun a => (-a.1, a.2)) = epsilonComplex P := by
  simp [epsilonComplex, Multiset.map_map, Function.comp_def]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem invLFactorComplex_orient (v : InfinitePlace F) (w : InfinitePlace K) (P : ComplexParameter₅) (s : ℂ) :
    invLFactorComplex (ArtinGalois.Aut.orient v w P) s = invLFactorComplex P s := by
  unfold ArtinGalois.Aut.orient; split_ifs
  · rfl
  · exact invLFactorComplex_neg P s

theorem complexEpsilon_orient (v : InfinitePlace F) (w : InfinitePlace K) (P : ComplexParameter₅) :
    epsilonComplex (ArtinGalois.Aut.orient v w P) = epsilonComplex P := by
  unfold ArtinGalois.Aut.orient; split_ifs
  · rfl
  · exact complexEpsilon_map_neg P

theorem invLFactorInfinite_ind {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (s : ℂ) : invLFactorInfinite φ s = invLFactorInfinite φ' s := by
  unfold invLFactorInfinite
  rw [← Fintype.prod_fiberwise (fun w : InfinitePlace K => w.comap (algebraMap F K))]
  refine Fintype.prod_congr _ _ fun v => ?_
  by_cases hv : v.IsReal
  · rw [dif_pos hv, h.2.1 v hv, invLFactorReal_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w.1.IsReal
    · rw [dif_pos hw, dif_pos hw]
    · rw [dif_neg hw, dif_neg hw, invLFactorReal_weilInductionComplexReal]
  · rw [dif_neg hv, h.2.2 v _, invLFactorComplex_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw : ¬ w.1.IsReal := fun hw => hv (w.2 ▸ hw.comap _)
    have hwc : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [dif_pos hwc, dif_neg hw, invLFactorComplex_orient]

def cardComplexPlacesOverReal (F K : Type) [Field F] [Field K] [NumberField K] [Algebra F K] : ℕ :=
  (Finset.univ.filter fun w : InfinitePlace K => w.IsComplex ∧ (w.comap (algebraMap F K)).IsReal).card

theorem infiniteEpsilon_of_ind {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) : epsilonInfinite φ = I ^ (φ'.n * cardComplexPlacesOverReal F K) * epsilonInfinite φ' := by
  set c : InfinitePlace K → ℂ := fun w =>
    if w.IsComplex ∧ (w.comap (algebraMap F K)).IsReal then I ^ φ'.n else 1 with hc
  have hcprod : ∏ w, c w = I ^ (φ'.n * cardComplexPlacesOverReal F K) := by
    rw [hc, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul]
    rfl
  unfold epsilonInfinite
  rw [← hcprod, ← Finset.prod_mul_distrib,
    ← Fintype.prod_fiberwise (fun w : InfinitePlace K => w.comap (algebraMap F K))]
  refine Fintype.prod_congr _ _ fun v => ?_
  by_cases hv : v.IsReal
  · rw [dif_pos hv, h.2.1 v hv, realEpsilon_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hw : w.1.IsReal
    · have hnc : ¬ w.1.IsComplex := InfinitePlace.not_isComplex_iff_isReal.2 hw
      rw [dif_pos hw, dif_pos hw, hc]; simp [hnc]
    · have hwc : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
      rw [dif_neg hw, dif_neg hw, epsR_weilInductionComplexReal, φ'.dimC w.1 hwc, hc]
      simp only [hwc, true_and]
      rw [w.2, if_pos hv]
  · rw [dif_neg hv, h.2.2 v _, complexEpsilon_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw : ¬ w.1.IsReal := fun hw => hv (w.2 ▸ hw.comap _)
    have hwc : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [dif_pos hwc, dif_neg hw, complexEpsilon_orient, hc]
    simp only [hwc, true_and]
    rw [w.2, if_neg hv, one_mul]

end ArtinGaloisProofs.InductionFunctionalEquation
