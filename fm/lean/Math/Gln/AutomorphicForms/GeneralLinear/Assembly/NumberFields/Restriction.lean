import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground Pair

theorem s_rest : St_rest := by
  intro mn dg cr wa seq mem rem loc K _ _ S c fl b hc ic
  have M := mn K
  have D := dg K
  obtain ⟨r, χ, hχ, hr⟩ := seq K
  obtain ⟨C, hC⟩ := rem K S c fl b hc ic
  choose E wE eE bE using fun j => hC (χ j) (hχ j)
  refine ⟨χ, E, C, fun j => ⟨hχ j, wE j, eE j, bE j⟩, fun γ hγ => ?_⟩
  obtain ⟨n, hn⟩ := ic.1
  have key : ∀ (S' : Finset (Pl K)) (a : Sys K), IsUnimodularCuspidalOff S' a → ∀ J : Finset ℕ, (∀ j ∈ J, ¬ HasMeanInnerProduct (tr a) (tr (E j)) 0) → J.card ≤ Module.finrank ℚ K * (n * r) := by
    intro S' a ha J hJ
    have h1 : ∀ᶠ v in cofinite, ∀ j ∈ J, sX c (χ j) v = c v + E j v ∧ a v ≤ E j v := (eventually_all_finset J).2 fun j hj => by
      obtain ⟨δ, -, e⟩ := mem K S' a (E j) ha (wE j) (hJ j hj)
      filter_upwards [eE j, e] with v e1 e2
      exact ⟨e1, e2 ▸ Multiset.le_add_right _ _⟩
    obtain ⟨v, pv, h1, h2, h3⟩ := (D.inf.and_eventually (h1.and ((ev_notMem S').and (D.up _ (D.down _ hn))))).exists
    obtain ⟨f, hf⟩ := ha.1
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 ((hf v h2).1 ▸ f.pos : 0 < (a v).card)
    obtain ⟨T, hd, hT⟩ := D.fib (v.under (𝓞 ℚ))
    have sub : J ⊆ (T.erase v).biUnion fun w => (c w).toFinset.biUnion fun z =>
        J.filter fun j => χ j w = y ^ w.asIdeal.inertiaDeg (𝓞 ℚ) / z * χ j v ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := fun j hj => by
      have n0 : χ j v ≠ 0 := norm_ne_zero_iff.1 (by rw [(cr K).norm _ (hχ j)]; exact one_ne_zero)
      obtain ⟨w, ne, u, z, hz, e⟩ := loc K c (χ j) v (E j v) pv n0 (h1 j hj).1 y (Multiset.mem_of_le (h1 j hj).2 hy)
      have z0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [(h3 w u).2 z hz]; exact one_ne_zero)
      refine Finset.mem_biUnion.2 ⟨w, Finset.mem_erase.2 ⟨ne, (hT w).2 u⟩, Finset.mem_biUnion.2 ⟨z, Multiset.mem_toFinset.2 hz, Finset.mem_filter.2 ⟨hj, ?_⟩⟩⟩
      rw [div_mul_eq_mul_div, ← mul_pow, e, mul_div_cancel_left₀ _ z0]
    refine (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul _ _ (n * r) fun w hw => ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans hd)))
    obtain ⟨ne, hw⟩ := Finset.mem_erase.1 hw
    have u := (hT w).1 hw
    exact (Finset.card_biUnion_le_card_mul _ _ r fun z _ => hr v w pv ne u _ _ fun j hj => (Finset.mem_filter.1 hj).2).trans
      (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (h3 w u).1.le))
  obtain ⟨S', m, a, ha, e⟩ := hγ.fam
  have fin : ∀ i, {j | ¬ HasMeanInnerProduct (tr (a i)) (tr (E j)) 0}.Finite := fun i => by
    by_contra h
    obtain ⟨J, s, hJ⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank ℚ K * (n * r) + 1)
    have := key S' (a i) (ha i) J fun j hj => s hj
    omega
  refine (Set.finite_iUnion fin).subset fun j hj => ?_
  by_contra h
  refine hj ?_
  have ba := fun i => M.tm _ (ha i).tm
  have bj := M.tm _ ((wa K).tm _ (wE j))
  have := sum_l M Finset.univ (fun i => tr (a i)) (fun _ => 0) bj fun i _ => ⟨ba i, by_contra fun h' => h (Set.mem_iUnion.2 ⟨i, h'⟩)⟩
  rw [Finset.sum_const_zero] at this
  refine congr M (bd_sum _ _ fun i _ => ba i) bj ((ev_notMem S').mono fun v hv => ?_) .rfl this
  rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]

end GeneralLinearForms.LanglandsGroupStatements
