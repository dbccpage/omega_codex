import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.GaussNorm

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {C : Type} [NormedField C] [IsAlgClosed C]

theorem degree_div_neg_of_hasNoPoleOn_compl {p g : C[X]} (hp : p ≠ 0) (hd : p.natDegree < g.natDegree) {A : Set C}
    (h : HasNoPoleOn (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g) Aᶜ) :
    dg (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g) A < 0 := by
  have hg : g ≠ 0 := by rintro rfl; simp at hd
  set u := algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g with hu
  have e := (RatFunc.num_mul_eq_mul_denom_iff (x := u) (p := p) hg).2 hu
  have hn : u.num ≠ 0 := fun h0 => mul_ne_zero hp u.denom_ne_zero (by rw [← e, h0, zero_mul])
  have e2 := congrArg natDegree e
  rw [natDegree_mul hn hg, natDegree_mul hp u.denom_ne_zero] at e2
  have h1 : (u.num.roots.filter (· ∈ A)).card ≤ u.num.natDegree :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (card_roots' _)
  rw [dg, Multiset.filter_eq_self.2 fun z hz => not_not.1 (denom_root_notMem_of_np h z hz), IsAlgClosed.card_roots_eq_natDegree]
  omega

theorem spl_split (r : RatFunc C) (A : Set C) : ∃ p g : C[X], (p = 0 ∨ p.natDegree < g.natDegree) ∧
    HasNoPoleOn (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g) Aᶜ ∧
    HasNoPoleOn (r - algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g) A := by
  set g : C[X] := ((r.denom.roots.filter (· ∈ A)).map fun z => X - Polynomial.C z).prod with hg
  set g' : C[X] := ((r.denom.roots.filter fun z => ¬ z ∈ A).map fun z => X - Polynomial.C z).prod with hg'
  have m : g.Monic := monic_multisetProd_X_sub_C _
  have m' : g'.Monic := monic_multisetProd_X_sub_C _
  have n : ∀ t ∉ A, g.eval t ≠ 0 := fun t ht h0 => by
    have : t ∈ g.roots := (mem_roots m.ne_zero).2 h0
    rw [hg, roots_multiset_prod_X_sub_C] at this
    exact ht (Multiset.mem_filter.1 this).2
  have n' : ∀ t ∈ A, g'.eval t ≠ 0 := fun t ht h0 => by
    have : t ∈ g'.roots := (mem_roots m'.ne_zero).2 h0
    rw [hg', roots_multiset_prod_X_sub_C] at this
    exact (Multiset.mem_filter.1 this).2 ht
  have hD : r.denom = g * g' := by
    rw [hg, hg', ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
    exact (IsAlgClosed.splits r.denom).eq_prod_roots_of_monic r.monic_denom
  obtain ⟨x, y, hxy⟩ : IsCoprime g g' := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed C C g g').2 fun t => ?_
    by_cases ht : t ∈ A
    · exact .inr (by simpa using n' t ht)
    · exact .inl (by simpa using n t ht)
  clear_value g g'
  refine ⟨(r.num * y) %ₘ g, g, ?_, fun t ht => (ratFunc_eval_div_polynomial (n t ht)).1, fun t ht => ?_⟩
  · by_cases h0 : (r.num * y) %ₘ g = 0
    · exact .inl h0
    · exact .inr (natDegree_lt_natDegree h0 (degree_modByMonic_lt _ m))
  · have k := modByMonic_add_div (r.num * y) g
    have e : r.num = (r.num * y) %ₘ g * g' + g * (r.num * x + (r.num * y) /ₘ g * g') := by
      linear_combination (-g') * k - r.num * hxy
    have : r - algebraMap C[X] (RatFunc C) ((r.num * y) %ₘ g) / algebraMap C[X] (RatFunc C) g =
        algebraMap C[X] (RatFunc C) (r.num * x + (r.num * y) /ₘ g * g') / algebraMap C[X] (RatFunc C) g' := by
      rw [sub_eq_iff_eq_add', div_add_div _ _ (RatFunc.algebraMap_ne_zero m.ne_zero) (RatFunc.algebraMap_ne_zero m'.ne_zero),
        ← map_mul, ← map_mul, ← map_mul, ← map_add, ← e, ← hD, RatFunc.num_div_denom]
    rw [this]
    exact (ratFunc_eval_div_polynomial (n' t ht)).1

theorem spl_main [IsUltrametricDist C] (hw : ∃ w : C, 0 < ‖w‖ ∧ ‖w‖ < 1) (a c : C) (r : RatFunc C) (hc : c ≠ 0) :
    ∃ u : RatFunc C, HasNoPoleOn u (ball a ‖c‖)ᶜ ∧ HasNoPoleOn (r - u) (ball a ‖c‖) ∧ ∀ t ∉ ball a ‖c‖, ‖ev u t‖ ≤ gv r a ‖c‖ := by
  have hc' := norm_pos_iff.2 hc
  obtain ⟨p, g, hd, h1, h2⟩ := spl_split r (ball a ‖c‖)
  refine ⟨_, h1, h2, fun t ht => ?_⟩
  by_cases hp : p = 0
  · simp [hp, ev_zero, ratGaussNorm_nonneg]
  have hd := hd.resolve_left hp
  have neg : ∀ A, ball a ‖c‖ ⊆ A → dg (algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g) A < 0 :=
    fun A hA => degree_div_neg_of_hasNoPoleOn_compl hp hd (hasNoPoleOn_mono h1 (Set.compl_subset_compl.2 hA))
  generalize algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) g = u at *
  have hin : ∀ z ∈ u.denom.roots, z ∈ ball a ‖c‖ := fun z hz => not_not.1 (denom_root_notMem_of_np h1 z hz)
  have k1 : gv u a ‖c‖ ≤ gv r a ‖c‖ := by
    by_contra hn
    have e := (ratGaussNorm_rouche hw (r := u) (s := -(r - u)) (a := a) hc (by simpa using hn)).1
    have := neg _ subset_rfl
    rw [e, dg, Multiset.filter_eq_nil.2 (denom_root_notMem_of_np (hasNoPoleOn_neg h2))] at this
    simp only [Multiset.card_zero] at this
    omega
  rw [mem_ball_iff_norm, not_lt] at ht
  have k2 : ‖ev u t‖ ≤ gv u a ‖t - a‖ := norm_ev_le_ratGaussNorm le_rfl fun z hz =>
    (le_max_iff.1 (norm_sub_le_max_norm_sub t z a)).resolve_right ((mem_ball_iff_norm.1 (hin z hz)).trans_le ht).not_ge
  refine k2.trans (le_trans ?_ k1)
  rcases ht.eq_or_lt with h | h
  · rw [h]
  · refine (ratGaussNorm_annulus_bounds u a hc' h fun z hz k => k.2 (ball_subset_closedBall (hin z hz))).2.trans ?_
    exact mul_le_of_le_one_right (ratGaussNorm_nonneg _ _ _)
      (zpow_le_one_of_nonpos₀ ((one_le_div hc').2 ht) (neg _ (ball_subset_ball ht)).le)

end

theorem spl_holds' : PolePartSplitting := fun p _ _ _ _ _ _ _ hp => spl_main (ac_small p hp)

theorem spl_holds : GaussNormOnDisc → PolePartSplitting := fun _ => spl_holds'

end ProPGrothendieck.SurfaceActionLimitTower.A
