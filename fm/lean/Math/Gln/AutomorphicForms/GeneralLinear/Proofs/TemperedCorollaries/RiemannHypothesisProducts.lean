import Gln.AutomorphicForms.GeneralLinear.TemperedCorollaries.RiemannHypothesisForPairs
import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RiemannHypothesisPairsProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : WhittakerExponentBound.TemperedWeakProductHasNoShifts → ProductsFromTransfers.RiemannHypothesisUnshiftedSums → TemperedCorollaries.RiemannHypothesisForPairs := by
  intro hns hA k _ _ hPr h1 hR f g S a b L hf hg hE hm
  refine ⟨fun _ => 0, 0, fun s hs hL => ?_⟩
  obtain ⟨Y, hY⟩ := hPr S f g a b hf hg
  have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have hW : IsWeakProduct f g Y := by
    filter_upwards [hS] with v hv
    exact ⟨a v, b v, hf v hv, hg v hv, hY v hv⟩
  have ht : g.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hS] with v hv
    exact ⟨b v, hg v hv, h1 g v _ (hg v hv)⟩
  have hx := hns k f g Y ht hW
  let bb : Fin Y.r → Sys k := fun i v => if h : v ∉ S then (hY v h).choose i else 0
  have hbb : ∀ v (h : v ∉ S), (∀ i, Sat v (Y.f i).φ (bb i v)) ∧ ten (a v) (b v) = ∑ i, bb i v := by
    intro v h
    have := (hY v h).choose_spec
    simp only [bb, dif_pos h]
    refine ⟨this.1, this.2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [hx i]; simp
  have hne : L s ≠ 0 := by
    refine hA k S (Finset.univ.val.map bb) L hR (fun c hc => ?_) (fun z hz => ?_) hm s hs hL
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨Y.f i, fun v hv => (hbb v hv).1 i⟩
    · have e : (fun v : {v // v ∉ S} => (eulerFactorPolynomial ((Finset.univ.val.map bb).bind (· v.1)) (qs v.1 z))⁻¹) =
          fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v.1) (b v.1)) (qs v.1 z))⁻¹ := by
        funext v
        rw [(hbb v.1 v.2).2, Multiset.bind_map]
        rfl
      have := hE z hz
      rw [← e] at this
      exact this
  rw [hL.analyticOrderAt_eq_zero.2 hne]
  exact zero_le

end GeneralLinearForms.Proofs₂.RiemannHypothesisPairsProof
