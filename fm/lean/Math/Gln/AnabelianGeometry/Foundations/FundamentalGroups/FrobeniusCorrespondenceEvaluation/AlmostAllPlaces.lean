import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement

noncomputable section

namespace PadicSections
namespace G

theorem almostAllPlaces_mono {K : Type} [Field K] {D : HE.Datum K} {P Q : ValuationSubring (HE.Cl K) → Prop}
    (h : HE.AA D P) (hPQ : ∀ u, P u → Q u) : HE.AA D Q := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, fun u hu hb => hPQ u (h u hu hb)⟩

theorem almostAllPlaces_forall_le {K : Type} [Field K] (p : ℕ) (D : HE.Datum K) (hE : HE.EvAx p D) :
    ∀ i0 : ℕ, HE.AA D (fun u => ∀ i ≤ i0, HE.EvaluationClauseAt p D i u)
  | 0 => almostAllPlaces_mono (HE.almostAll_evaluationClauseAt p D hE 0) fun u hu i hi => by
      rw [Nat.le_zero.mp hi]; exact hu
  | i0 + 1 => almostAllPlaces_mono (HE.almostAll_and (almostAllPlaces_forall_le p D hE i0) (HE.almostAll_evaluationClauseAt p D hE (i0 + 1)))
      fun u hu i hi => by
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact hu.1 i (Nat.lt_succ_iff.mp h)
        · rw [h]; exact hu.2

theorem cLStarC_of (hC1 : KummerIdentityAtOnePartnerPair) : KummerIdentityAtPartnerPairs := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo e1 he1 t m b ht hb P Q hPQ hP hQ
  classical
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hE : HE.EvAx p D := hR.2.2.1
  have hFb : (HE.rootsField D.Om l b : Set D.Om).Finite := HE.rootsField_finite p l hp hl hpl b
  set Sx : Set D.Om := ({t, (P.eval t)⁻¹, (Q.eval t)⁻¹} : Set D.Om) ∪
    (P.support.image P.coeff : Set D.Om) ∪ (Q.support.image Q.coeff : Set D.Om) ∪
    (HE.rootsField D.Om l b : Set D.Om) with hSx
  have hSf : Sx.Finite := by
    refine ((((Set.toFinite _).union (Set.toFinite _)).union (Set.toFinite _)).union hFb)
  obtain ⟨i0, -, hi0⟩ := HE.exists_level_ring_containing_finite hE hSf 0
  have hcoef : ∀ (R : Polynomial D.Om) (n : ℕ), (R = P ∨ R = Q) → R.coeff n ∈ D.R i0 := by
    intro R n hR'
    by_cases hn : n ∈ R.support
    · apply hi0
      rcases hR' with rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn))))
      · exact Or.inl (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)))
    · rw [Polynomial.notMem_support_iff.mp hn]; exact (D.R i0).zero_mem
  have htR : t ∈ D.R i0 := hi0 _ (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  have hPi : (P.eval t)⁻¹ ∈ D.R i0 := hi0 _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
  have hQi : (Q.eval t)⁻¹ ∈ D.R i0 := hi0 _ (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
  have hFR : ∀ z ∈ HE.rootsField D.Om l b, z ∈ D.R i0 := fun z hz => hi0 _ (Or.inr hz)
  have hevR : ∀ R : Polynomial D.Om, (∀ n, R.coeff n ∈ D.R i0) → R.eval t ∈ D.R i0 := by
    intro R hR'
    rw [Polynomial.eval_eq_sum_range]
    exact Subring.sum_mem _ fun n _ => Subring.mul_mem _ (hR' n) (Subring.pow_mem _ htR n)
  have hbeR : P.eval t / Q.eval t ∈ D.R i0 := by
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ (hevR P fun n => hcoef P n (Or.inl rfl)) hQi
  obtain ⟨-, hbeL⟩ := mem_Omm_and_eval_div_eval_mem_Lf p l D hR.2.1 ht (le_refl m) hPQ
  have hchF := hKo.2.1 m b hb _ hbeL (div_ne_zero hP hQ)
  have hA := HE.almostAll_and (almostAllPlaces_forall_le p D hE i0) (hchF.2.2.2 i0 hbeR hFR)
  refine almostAllPlaces_mono hA ?_
  intro u hu g' n x' hg' hx' hpart w hw hwe z hz hzw
  have hev := hC1 p l hl hpl K D e1 he1 hE t m b i0 u hu.1 htR P Q
    (fun n => ⟨(hPQ n).1, (hPQ n).2, hcoef P n (Or.inl rfl), hcoef Q n (Or.inr rfl)⟩)
    hPi hQi hP hQ hFR g' n x' hx' hpart w hw hwe z hz hzw
  exact hu.2 g' hg' n hpart.1 z hz hev

end G
end PadicSections

end
