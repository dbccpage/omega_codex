import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.ComplexToRealInduction
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.DeterminantOfInduction
open ArtinGalois.Par

theorem realDet_sum_congr {ι : Type} (s : Finset ι) (X Y : ι → RealParameter₄) (h : ∀ i ∈ s, detReal (X i) = detReal (Y i)) :
    detReal (∑ i ∈ s, X i) = detReal (∑ i ∈ s, Y i) := by
  rw [realDet_sum, realDet_sum]
  exact Prod.ext (Finset.prod_congr rfl fun i hi => by rw [h i hi]) (Finset.sum_congr rfl fun i hi => by rw [h i hi])

open scoped Classical in
noncomputable def complexOrientationAction {F K : Type} [Field F] [Field K] [Algebra F K] (v : InfinitePlace F) (w : InfinitePlace K) (c : ℤ × ℂ) :
    ℤ × ℂ := if w.embedding.comp (algebraMap F K) = v.embedding then c else (-c.1, c.2)

theorem complexDet_orient {F K : Type} [Field F] [Field K] [Algebra F K] (v : InfinitePlace F) (w : InfinitePlace K)
    (P : ComplexParameter₅) : detComplex (ArtinGalois.Aut.orient v w P) = complexOrientationAction v w (detComplex P) := by
  unfold ArtinGalois.Aut.orient complexOrientationAction
  split_ifs
  · rfl
  · unfold detComplex
    induction P using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; rfl
    | cons a P ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons]
      ext <;> simp <;> ring

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem re_eq (φ' ω' T1' Tm' : Fam K) (φ θ T1 Tm : Fam F) (hT1 : T1'.n = ω'.n) (hTm : Tm'.n = φ'.n)
    (hI : Ind φ' φ) (hIθ : Ind ω' θ) (hI1 : Ind T1' T1) (hIm : Ind Tm' Tm)
    (hdR : ∀ w hw, detReal (φ'.re w hw) = detReal (ω'.re w hw)) (hdC : ∀ w hw, detComplex (φ'.co w hw) = detComplex (ω'.co w hw))
    (hR1 : ∀ w hw, detReal (T1'.re w hw) = (1, 0)) (hRm : ∀ w hw, detReal (Tm'.re w hw) = (1, 0))
    (hC1 : ∀ w hw, detComplex (T1'.co w hw) = 0) (hCm : ∀ w hw, detComplex (Tm'.co w hw) = 0)
    (v : InfinitePlace F) (hv : v.IsReal) :
    detReal (φ.re v hv + T1.re v hv) = detReal (Tm.re v hv + θ.re v hv) := by
  rw [hI.2.1 v hv, hI1.2.1 v hv, hIm.2.1 v hv, hIθ.2.1 v hv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply realDet_sum_congr
  intro w _
  by_cases h : w.1.IsReal
  · simp only [dif_pos h]
    rw [realDet_add, realDet_add, hdR, hR1, hRm]
    ext <;> simp [mul_comm, add_comm]
  · simp only [dif_neg h]
    rw [realDet_add, realDet_add, detR_weilInductionComplexReal, detR_weilInductionComplexReal, detR_weilInductionComplexReal, detR_weilInductionComplexReal, hdC, hC1, hCm, φ'.dimC, ω'.dimC,
      T1'.dimC, Tm'.dimC, hT1, hTm]
    ext <;> simp; ring

theorem co_eq (φ' ω' T1' Tm' : Fam K) (φ θ T1 Tm : Fam F)
    (hI : Ind φ' φ) (hIθ : Ind ω' θ) (hI1 : Ind T1' T1) (hIm : Ind Tm' Tm)
    (hdC : ∀ w hw, detComplex (φ'.co w hw) = detComplex (ω'.co w hw))
    (hC1 : ∀ w hw, detComplex (T1'.co w hw) = 0) (hCm : ∀ w hw, detComplex (Tm'.co w hw) = 0)
    (v : InfinitePlace F) (hv : v.IsComplex) :
    detComplex (φ.co v hv + T1.co v hv) = detComplex (Tm.co v hv + θ.co v hv) := by
  rw [hI.2.2 v hv, hI1.2.2 v hv, hIm.2.2 v hv, hIθ.2.2 v hv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    complexDet_sum, complexDet_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w.1.IsComplex
  · simp only [dif_pos h]
    rw [complexDet_add, complexDet_add, complexDet_orient, complexDet_orient, complexDet_orient, complexDet_orient, hdC, hC1, hCm, add_comm]
  · simp only [dif_neg h]
end ArtinGaloisProofs.DeterminantOfInduction
