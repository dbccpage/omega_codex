import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem A1roots_eval_eq_prod (p : Polynomial ℂ) (hp : p.Monic) (z : ℂ) :
    p.eval z = (p.roots.map (fun r => z - r)).prod := by
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem A1roots_exists_root_near (p : Polynomial ℂ) (hp : p.Monic) (z : ℂ) (ε : ℝ) (hε : 0 < ε)
    (h : ‖p.eval z‖ < ε ^ p.natDegree) : ∃ w, p.eval w = 0 ∧ dist w z < ε := by
  by_contra hne
  push Not at hne
  have key : ∀ s : Multiset ℂ, (∀ w ∈ s, ε ≤ ‖z - w‖) →
      ε ^ Multiset.card s ≤ ‖(s.map (fun r => z - r)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
        (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)
  have h2 : ε ^ p.natDegree ≤ ‖p.eval z‖ := by
    rw [A1roots_eval_eq_prod p hp z, ← IsAlgClosed.card_roots_eq_natDegree]
    apply key
    intro w hw
    have hw' : p.eval w = 0 := (Polynomial.mem_roots hp.ne_zero).1 hw
    have := hne w hw'
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this
  exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)

theorem A1roots_nodup_of_discr (p : Polynomial ℂ) (hp : p.Monic) (hD : p.discr ≠ 0) :
    p.roots.Nodup := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have : p.roots = 0 := Multiset.card_eq_zero.1 (by rw [IsAlgClosed.card_roots_eq_natDegree, h0])
    rw [this]; exact Multiset.nodup_zero
  · have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.1 hpos
    have hres := Polynomial.resultant_deriv hdeg
    have hne : p.resultant (Polynomial.derivative p) p.natDegree (p.natDegree - 1) ≠ 0 := by
      rw [hres, hp.leadingCoeff, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hD
    rw [Polynomial.resultant_eq_prod_eval p _ _ (Polynomial.natDegree_derivative_le p)
      (IsAlgClosed.splits p), hp.leadingCoeff, one_pow, one_mul] at hne
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    rw [Polynomial.count_roots]
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp.ne_zero).1 hlt
    apply hne
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨r, (Polynomial.mem_roots hp.ne_zero).2 h1, h2⟩

theorem A1roots_local {T : Type} [TopologicalSpace T] {d : ℕ} (P : T → Polynomial ℂ)
    (hm : ∀ t, (P t).Monic) (hdeg : ∀ t, (P t).natDegree = d)
    (hcz : ∀ z, Continuous fun t => (P t).eval z)
    (t1 : T) (a : Fin d → ℂ) (ha : ∀ i, (P t1).eval (a i) = 0)
    (ε : ℝ) (hε : 0 < ε) (hsep : ∀ i j, i ≠ j → 2 * ε ≤ dist (a i) (a j)) :
    ∀ᶠ t in nhds t1, ∃ b : Fin d → ℂ, (∀ i, (P t).eval (b i) = 0) ∧
      (∀ i, dist (b i) (a i) < ε) ∧ ∀ w, (P t).eval w = 0 → ∃ i, w = b i := by
  have h1 : ∀ i, ∀ᶠ t in nhds t1, ∃ w, (P t).eval w = 0 ∧ dist w (a i) < ε := by
    intro i
    have hc : Continuous fun t => ‖(P t).eval (a i)‖ := (hcz (a i)).norm
    have h0 : ‖(P t1).eval (a i)‖ < ε ^ d := by rw [ha i, norm_zero]; positivity
    have hev : ∀ᶠ t in nhds t1, ‖(P t).eval (a i)‖ < ε ^ d :=
      (isOpen_lt hc continuous_const).mem_nhds h0
    filter_upwards [hev] with t ht
    exact A1roots_exists_root_near (P t) (hm t) (a i) ε hε (by rw [hdeg t]; exact ht)
  filter_upwards [Filter.eventually_all.2 h1] with t ht
  choose b hb0 hb1 using ht
  have hbinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have h3 := hsep i j hne
    have h4 := dist_triangle (a i) (b i) (a j)
    have h5 := dist_comm (a i) (b i)
    have h6 := hb1 i
    have h7 := hb1 j
    rw [hij] at h4 h5 h6
    linarith
  refine ⟨b, hb0, hb1, ?_⟩
  intro w hw
  have hne : P t ≠ 0 := (hm t).ne_zero
  have hsub : (Finset.univ.image b).val ≤ (P t).roots := by
    rw [Multiset.le_iff_subset (Finset.univ.image b).nodup]
    intro x hx
    simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (Polynomial.mem_roots hne).2 (hb0 i)
  have hcard : Multiset.card (P t).roots ≤ Multiset.card (Finset.univ.image b).val := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg t, Finset.card_val,
      Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin]
  have heq := Multiset.eq_of_le_of_card_le hsub hcard
  have hw' : w ∈ (P t).roots := (Polynomial.mem_roots hne).2 hw
  rw [← heq] at hw'
  simp only [Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and] at hw'
  obtain ⟨i, hi⟩ := hw'
  exact ⟨i, hi.symm⟩

theorem roots_covering {T : Type} [TopologicalSpace T] (d : ℕ) (c : Fin d → T → ℂ) (hc : ∀ i, Continuous (c i))
    (P : T → Polynomial ℂ) (hP : ∀ t, P t = Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i t) * Polynomial.X ^ (i : ℕ))
    (hD : ∀ t, (P t).discr ≠ 0) :
    IsCoveringMap (fun q : {q : T × ℂ // (P q.1).eval q.2 = 0} => q.1.1) ∧
    ∀ t, Nat.card {q : {q : T × ℂ // (P q.1).eval q.2 = 0} // q.1.1 = t} = d := by
  have hm : ∀ t, (P t).Monic := fun t => by
    rw [hP t]; exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hdeg : ∀ t, (P t).natDegree = d := fun t => by
    have h1 : (∑ i : Fin d, Polynomial.C (c i t) * Polynomial.X ^ (i : ℕ)).degree <
        (Polynomial.X ^ d : Polynomial ℂ).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _
    rw [hP t, Polynomial.natDegree_add_eq_left_of_degree_lt h1, Polynomial.natDegree_X_pow]
  have hcz : ∀ z, Continuous fun t => (P t).eval z := by
    intro z
    have hfun : (fun t => (P t).eval z) = fun t => z ^ d + ∑ i : Fin d, c i t * z ^ (i : ℕ) := by
      funext t
      rw [hP t, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hfun]
    exact continuous_const.add (continuous_finsetSum _ fun i _ => (hc i).mul continuous_const)
  have hnd : ∀ t, (P t).roots.Nodup := fun t => A1roots_nodup_of_discr (P t) (hm t) (hD t)
  have henum : ∀ t, ∃ a : Fin d → ℂ, Function.Injective a ∧ ∀ i, (P t).eval (a i) = 0 := by
    intro t
    have hs : (P t).roots.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup (hnd t), IsAlgClosed.card_roots_eq_natDegree, hdeg t]
    let e : Fin d ≃ (P t).roots.toFinset := ((P t).roots.toFinset.equivFin.trans (finCongr hs)).symm
    refine ⟨fun i => ((e i : (P t).roots.toFinset) : ℂ), fun i j h => e.injective (Subtype.ext h), fun i => ?_⟩
    have h2 := (e i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hm t).ne_zero] at h2
    exact h2
  refine ⟨?_, fun t => ?_⟩
  swap
  · let e1 : {q : {q : T × ℂ // (P q.1).eval q.2 = 0} // q.1.1 = t} ≃ (P t).roots.toFinset :=
      { toFun := fun q => ⟨q.1.1.2, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hm t).ne_zero).2
            (by have h := q.1.2; rw [q.2] at h; exact h))⟩
        invFun := fun z => ⟨⟨(t, z.1), by
            have h2 := z.2
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (hm t).ne_zero] at h2
            exact h2⟩, rfl⟩
        left_inv := fun q => by
          rcases q with ⟨⟨⟨t', z⟩, hz⟩, rfl⟩
          rfl
        right_inv := fun z => rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (hnd t), IsAlgClosed.card_roots_eq_natDegree, hdeg t]
  · intro t0
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin d)
    obtain ⟨a, hainj, ha⟩ := henum t0
    obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → 4 * δ ≤ dist (a i) (a j) := by
      have h1 : ∀ p : Fin d × Fin d, ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0),
          p.1 ≠ p.2 → 4 * δ ≤ dist (a p.1) (a p.2) := by
        intro p
        by_cases hp : p.1 = p.2
        · exact Filter.Eventually.of_forall fun _ h => absurd hp h
        · have hpos : 0 < dist (a p.1) (a p.2) := dist_pos.2 (fun h => hp (hainj h))
          have h3 : ∀ᶠ δ in nhds (0:ℝ), δ < dist (a p.1) (a p.2) / 4 :=
            eventually_lt_nhds (by positivity)
          filter_upwards [nhdsWithin_le_nhds h3] with δ hδ _
          linarith
      have h2 := (Filter.eventually_all.2 h1).and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
      obtain ⟨δ, hδ1, hδ2⟩ := h2.exists
      exact ⟨δ, hδ2, fun i j hij => hδ1 (i, j) hij⟩
    have hG0 := A1roots_local P hm hdeg hcz t0 a ha δ hδ (fun i j hij => by linarith [hsep i j hij])
    obtain ⟨U, hUo, ht0U, hUG⟩ : ∃ U : Set T, IsOpen U ∧ t0 ∈ U ∧ ∀ t ∈ U, ∃ b : Fin d → ℂ,
        (∀ i, (P t).eval (b i) = 0) ∧ (∀ i, dist (b i) (a i) < δ) ∧
        ∀ w, (P t).eval w = 0 → ∃ i, w = b i :=
      ⟨interior {x | ∃ b : Fin d → ℂ, (∀ i, (P x).eval (b i) = 0) ∧ (∀ i, dist (b i) (a i) < δ) ∧
        ∀ w, (P x).eval w = 0 → ∃ i, w = b i}, isOpen_interior, mem_interior_iff_mem_nhds.2 hG0, fun t ht => by have h := interior_subset ht; exact h⟩
    have hball : ∀ w i j, dist w (a i) < δ → dist w (a j) < δ → i = j := by
      intro w i j hi hj
      by_contra hne
      have h3 := hsep i j hne
      have h4 := dist_triangle (a i) w (a j)
      have h5 := dist_comm (a i) w
      linarith
    have huniq : ∀ t ∈ U, ∀ i w w', (P t).eval w = 0 → dist w (a i) < δ →
        (P t).eval w' = 0 → dist w' (a i) < δ → w = w' := by
      intro t ht i w w' hw hwi hw' hw'i
      obtain ⟨b, -, hb1, hb2⟩ := hUG t ht
      obtain ⟨j, rfl⟩ := hb2 w hw
      obtain ⟨k, rfl⟩ := hb2 w' hw'
      have h1 := hball _ _ _ hwi (hb1 j)
      have h2 := hball _ _ _ hw'i (hb1 k)
      subst h1 h2
      rfl
    have hin : ∀ t ∈ U, ∀ w, (P t).eval w = 0 → ∃ i, dist w (a i) < δ := by
      intro t ht w hw
      obtain ⟨b, -, hb1, hb2⟩ := hUG t ht
      obtain ⟨i, rfl⟩ := hb2 w hw
      exact ⟨i, hb1 i⟩
    have hex : ∀ (i : Fin d) (t : T), ∃ w : ℂ, t ∈ U → (P t).eval w = 0 ∧ dist w (a i) < δ := by
      intro i t
      by_cases ht : t ∈ U
      · obtain ⟨b, hb0, hb1, -⟩ := hUG t ht
        exact ⟨b i, fun _ => ⟨hb0 i, hb1 i⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose r hr using hex
    have hrcont : ∀ i, ∀ t1 ∈ U, ContinuousAt (r i) t1 := by
      intro i t1 ht1
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hmin : min ε δ ≤ δ := min_le_right _ _
      have hsep1 : ∀ j k, j ≠ k → 2 * min ε δ ≤ dist (r j t1) (r k t1) := by
        intro j k hjk
        have h1 := (hr j t1 ht1).2
        have h2 := (hr k t1 ht1).2
        have h3 := hsep j k hjk
        have h4 := dist_triangle (a j) (r j t1) (a k)
        have h5 := dist_triangle (r j t1) (r k t1) (a k)
        have h6 := dist_comm (a j) (r j t1)
        linarith
      have hL := A1roots_local P hm hdeg hcz t1 (fun j => r j t1) (fun j => (hr j t1 ht1).1)
        (min ε δ) (lt_min hε hδ) hsep1
      filter_upwards [hL, hUo.mem_nhds ht1] with t ht htU
      obtain ⟨b, -, hb1, hb2⟩ := ht
      obtain ⟨j, hj⟩ := hb2 (r i t) (hr i t htU).1
      have hd : dist (r i t) (r j t1) < min ε δ := by rw [hj]; exact hb1 j
      have hij : i = j := by
        by_contra hne
        have h3 := hsep i j hne
        have h1 := (hr i t htU).2
        have h2 := (hr j t1 ht1).2
        have h4 := dist_triangle (a i) (r i t) (a j)
        have h5 := dist_triangle (r i t) (r j t1) (a j)
        have h6 := dist_comm (a i) (r i t)
        linarith
      subst hij
      exact lt_of_lt_of_le hd (min_le_left _ _)
    have hidx : ∀ q : {q : T × ℂ // (P q.1).eval q.2 = 0}, q.1.1 ∈ U → ∃ i : Fin d, dist q.1.2 (a i) < δ :=
      fun q hq => hin _ hq _ q.2
    choose idx hidx using hidx
    unfold IsEvenlyCovered
    refine ⟨inferInstance, U, ht0U, hUo, hUo.preimage (continuous_fst.comp continuous_subtype_val), ?_⟩
    refine ⟨{ toFun := fun q => (⟨q.1.1.1, q.2⟩, idx q.1 q.2)
              invFun := fun p => ⟨⟨(p.1.1, r p.2 p.1.1), (hr p.2 p.1.1 p.1.2).1⟩, p.1.2⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun q => rfl⟩
    · intro q
      apply Subtype.ext
      apply Subtype.ext
      have hU : q.1.1.1 ∈ U := q.2
      have h1 := huniq q.1.1.1 hU (idx q.1 q.2) _ _ q.1.2 (hidx q.1 q.2) (hr _ _ hU).1 (hr _ _ hU).2
      exact Prod.ext rfl h1.symm
    · rintro ⟨u, i⟩
      refine Prod.ext rfl ?_
      exact hball _ _ _ (hidx _ _) (hr i u.1 u.2).2
    · apply Continuous.prodMk
      · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      · rw [continuous_discrete_rng]
        intro i
        have hset : (fun q : ((fun q : {q : T × ℂ // (P q.1).eval q.2 = 0} => q.1.1) ⁻¹' U) =>
            idx q.1 q.2) ⁻¹' {i} = {q | dist q.1.1.2 (a i) < δ} := by
          ext q
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro rfl; exact hidx q.1 q.2
          · intro h; exact hball _ _ _ (hidx q.1 q.2) h
        rw [hset]
        exact isOpen_lt ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).dist
          continuous_const) continuous_const
    · rw [continuous_prod_of_discrete_right]
      intro i
      dsimp only
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_subtype_val.prodMk
        (ContinuousOn.domRestrict (fun t ht => (hrcont i t ht).continuousWithinAt))

end NonPolarizableAndCovers

end
