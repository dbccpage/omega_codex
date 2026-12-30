import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.MaximalExponentMatching

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSumUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → EulerProductPoles.St_pair → EulerProductPoles.StrongMultiplicityOneParameters → St_uniq := by
  intro hpo hq hpair hsmo Θ hΘ k _ _ S m m' hm hm' hae
  have hfin := Filter.eventually_cofinite.mp hae
  let T : Finset (Pl k) := S ∪ hfin.toFinset
  have hST : S ⊆ T := Finset.subset_union_left
  have hev : ∀ v ∉ T, ev m v = ev m' v := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.mpr h))
  have hdisj : ∀ x ∈ m - m', x ∉ m' - m := by
    intro x h1 h2
    rw [← Multiset.count_pos, Multiset.count_sub] at h1 h2
    omega
  have hevAB : ∀ v ∉ T, ev (m - m') v = ev (m' - m) v := by
    intro v hv
    have h : ev (m - m') v + ev (m ∩ m') v = ev (m' - m) v + ev (m ∩ m') v := by
      rw [← ev_add, Multiset.sub_add_inter, Multiset.inter_comm, ← ev_add, Multiset.sub_add_inter]
      exact hev v hv
    exact add_right_cancel h
  have hall : ∀ x ∈ m - m' + (m' - m), Θ.Cusp S x.2 ∧ ∀ v ∈ S, x.2 v = 0 := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact hm x (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    · exact hm' x (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
  have hcusp : ∀ x ∈ m - m' + (m' - m), Θ.Cusp T x.2 := fun x hx =>
    (hΘ.api k).mono S T x.2 hST (hall x hx).1
  have hsame : ∀ x ∈ m - m' + (m' - m), ∀ x' ∈ m - m' + (m' - m), x'.1 = x.1 → EqOff T x'.2 x.2 → x' = x := by
    intro x hx x' hx' h1 h2
    have hAE : EqAlmostEverywhere x'.2 x.2 := Filter.eventually_cofinite.mpr
      ((T.finite_toSet).subset fun v hv => by
        by_contra hT
        exact hv (h2 v hT))
    have h3 := hsmo Θ hΘ k S x'.2 x.2 (hall x' hx').1 (hall x hx).1 hAE
    refine Prod.ext h1 (funext fun v => ?_)
    by_cases hv : v ∈ S
    · rw [(hall x' hx').2 v hv, (hall x hx).2 v hv]
    · exact h3 v hv
  by_cases h0 : m - m' = 0 ∧ m' - m = 0
  · have e1 := Multiset.sub_add_inter m m'
    have e2 := Multiset.sub_add_inter m' m
    rw [h0.1, zero_add] at e1
    rw [h0.2, zero_add, Multiset.inter_comm] at e2
    exact e1.symm.trans e2
  · exfalso
    have hne : m - m' + (m' - m) ≠ 0 := fun h => h0 (add_eq_zero.mp h)
    obtain ⟨x₀, hx₀, hmax⟩ := Multiset.exists_max_image Prod.fst hne
    rcases Multiset.mem_add.mp hx₀ with h | h
    · obtain ⟨x, hx, h1, h2⟩ := core hpo hq hpair Θ hΘ T (m - m') (m' - m) hcusp hevAB x₀ h hmax
      have := hsame x₀ hx₀ x (Multiset.mem_add.mpr (Or.inr hx)) h1 h2
      exact hdisj x₀ h (this ▸ hx)
    · have hc' : ∀ x ∈ m' - m + (m - m'), Θ.Cusp T x.2 := fun x hx => hcusp x (by rwa [add_comm])
      have hmax' : ∀ x ∈ m' - m + (m - m'), x.1 ≤ x₀.1 := fun x hx => hmax x (by rwa [add_comm])
      obtain ⟨x, hx, h1, h2⟩ := core hpo hq hpair Θ hΘ T (m' - m) (m - m') hc'
        (fun v hv => (hevAB v hv).symm) x₀ h hmax'
      have := hsame x₀ hx₀ x (Multiset.mem_add.mpr (Or.inl hx)) h1 h2
      exact hdisj x hx (this ▸ h)

end GeneralLinearForms.Proofs₂.IsobaricSumUniqueness
