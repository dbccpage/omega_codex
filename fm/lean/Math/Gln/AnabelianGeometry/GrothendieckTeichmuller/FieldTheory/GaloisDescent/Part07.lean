import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial Finset

private lemma per_ev (g : ℂ[X][X]) (x y : ℂ) :
    (g.map (evalRingHom x)).eval y = g.evalEval x y := map_evalRingHom_eval x y g

private lemma per_sum (g : ℂ[X][X]) (n : ℕ) (h : g.natDegree < n) (x y : ℂ) :
    g.evalEval x y = ∑ i ∈ range n, (g.coeff i).eval x * y ^ i := by
  rw [← per_ev, eval_eq_sum_range' (n := n) (lt_of_le_of_lt natDegree_map_le h)]
  simp

private lemma per_cont (g : ℂ[X][X]) : Continuous fun w : ℂ × ℂ => g.evalEval w.1 w.2 := by
  simp only [per_sum g _ (Nat.lt_succ_self _)]
  fun_prop

private lemma per_bd (p : ℂ[X]) (hp : p.Monic) (y : ℂ) (hy : p.eval y = 0) :
    ‖y‖ ≤ ∑ i ∈ range p.natDegree, ‖p.coeff i‖ + 1 := by
  have h := IsRoot.norm_lt_cauchyBound hp.ne_zero hy
  rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at h
  have h2 : (range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi =>
      single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => by positivity) hi
  have h3 : ‖y‖₊ ≤ ∑ i ∈ range p.natDegree, ‖p.coeff i‖₊ + 1 := h.le.trans (by gcongr)
  simpa using NNReal.coe_le_coe.2 h3

private lemma per_cpt {K : Set ℂ} {g : ℂ[X][X]} (hK : IsCompact K) (hg : g.Monic) :
    IsCompact {w : ℂ × ℂ | w.1 ∈ K ∧ g.evalEval w.1 w.2 = 0} := by
  have hc : Continuous fun x : ℂ => ∑ i ∈ range g.natDegree, ‖(g.coeff i).eval x‖ + 1 := by
    fun_prop
  obtain ⟨R, hR⟩ := hK.bddAbove_image hc.continuousOn
  refine (hK.prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset
    ((hK.isClosed.preimage continuous_fst).inter (isClosed_eq (per_cont g) continuous_const)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨hx, ?_⟩
  have h := per_bd _ (hg.map (evalRingHom x)) y (by rw [per_ev]; exact hy)
  rw [hg.natDegree_map] at h
  simp only [coeff_map, coe_evalRingHom] at h
  simpa using h.trans (hR ⟨x, hx, rfl⟩)

private lemma per_sep {K : Set ℂ} {g : ℂ[X][X]} (hK : IsCompact K) (hg : g.Monic)
    (hs : ∀ z ∈ K, (g.map (evalRingHom z)).Separable) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ y y', g.evalEval x y = 0 → g.evalEval x y' = 0 →
      ‖y - y'‖ < δ → y = y' := by
  let D : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun v => ∑ i ∈ range (g.natDegree + 1),
    (g.coeff i).eval v.1.1 * ∑ k ∈ range i, v.1.2 ^ k * v.2.2 ^ (i - 1 - k)
  have hD : Continuous D := by fun_prop
  have hZ := (((per_cpt hK hg).prod (per_cpt hK hg)).inter_right
    (isClosed_eq hD (continuous_const (y := (0 : ℂ)))))
  obtain ⟨δ, h0, hδ⟩ := hZ.exists_forall_le' (a := (0 : ℝ))
    (f := fun v => ‖v.1.2 - v.2.2‖) (by fun_prop) (by
      rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ⟨⟨⟨hx, hy⟩, -⟩, h⟩
      simp only [norm_pos_iff, sub_ne_zero]
      rintro rfl
      apply (hs x hx).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := y)
      · rw [eval₂_id, per_ev]; exact hy
      · rw [eval₂_id, derivative_eval, sum_over_range' _ (by simp) (g.natDegree + 1)
          (Nat.lt_succ_of_le natDegree_map_le)]
        simp only [Set.mem_ofPred_eq, D, geom_sum₂_self] at h
        simpa [mul_assoc] using h)
  refine ⟨δ, h0, fun x hx y y' hy hy' h => ?_⟩
  by_contra hne
  refine absurd h (not_lt.2 (hδ ((x, y), (x, y')) ⟨⟨⟨hx, hy⟩, hx, hy'⟩, ?_⟩))
  have : D ((x, y), (x, y')) * (y - y') = g.evalEval x y - g.evalEval x y' := by
    simp only [D, per_sum g _ (Nat.lt_succ_self _), ← sum_sub_distrib]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all y y')]; ring
  rw [hy, hy', sub_self, mul_eq_zero] at this
  exact this.resolve_right (sub_ne_zero.2 hne)

private lemma per_root (q : ℂ[X]) (hq : q.Monic) (n : ℕ) (hn : q.natDegree ≤ n) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ ≤ 1) (y : ℂ) (h : ‖q.eval y‖ < δ ^ n) :
    ∃ z, q.eval z = 0 ∧ ‖z - y‖ < δ := by
  by_contra hc
  push Not at hc
  have hs : q.Splits := IsAlgClosed.splits q
  have key : ∀ s : Multiset ℂ, (∀ z ∈ s, δ ≤ ‖z - y‖) →
      δ ^ s.card ≤ ‖(s.map fun z => y - z).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro H
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      have := H a (by simp)
      rw [norm_sub_rev] at this
      exact mul_le_mul this (ih fun z hz => H z (by simp [hz])) (by positivity) (by positivity)
  have h2 := key q.roots fun z hz => hc z (isRoot_of_mem_roots hz)
  rw [← hs.eval_eq_prod_roots_of_monic hq] at h2
  have := pow_le_pow_of_le_one h0.le h1 ((card_roots' q).trans hn)
  linarith

private lemma per_deg {η : ℝ} {g g' : ℂ[X][X]} (h : Near η g g') :
    g'.natDegree ≤ g.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  ext j
  exact (h.2 i j).2 (by rw [coeff_eq_zero_of_natDegree_lt hi]; simp)

private lemma per_near {Γ : Set (ℂ × ℂ)} (hΓ : IsCompact Γ) (g : ℂ[X][X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ g', Near η g g' → ∀ w ∈ Γ,
      ‖g'.evalEval w.1 w.2 - g.evalEval w.1 w.2‖ < ε := by
  have hc : Continuous fun w : ℂ × ℂ => ∑ i ∈ range (g.natDegree + 1),
      ∑ j ∈ range ((g.coeff i).natDegree + 1), ‖w.1 ^ j * w.2 ^ i‖ := by fun_prop
  obtain ⟨M, hM⟩ := hΓ.bddAbove_image hc.continuousOn
  have hp : 0 < |M| + 1 := by positivity
  refine ⟨ε / (|M| + 1), by positivity, fun g' h w hw => ?_⟩
  have hd : ∀ i, (g'.coeff i).natDegree < (g.coeff i).natDegree + 1 := fun i =>
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
      (h.2 i j).2 (coeff_eq_zero_of_natDegree_lt hj))
  have e : g'.evalEval w.1 w.2 - g.evalEval w.1 w.2 = ∑ i ∈ range (g.natDegree + 1),
      ∑ j ∈ range ((g.coeff i).natDegree + 1),
        ((g'.coeff i).coeff j - (g.coeff i).coeff j) * (w.1 ^ j * w.2 ^ i) := by
    rw [per_sum g' _ (Nat.lt_succ_of_le (per_deg h)), per_sum g _ (Nat.lt_succ_self _),
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_eq_sum_range' (hd i), eval_eq_sum_range, sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hb := hM ⟨w, hw, rfl⟩
  have hη : 0 < ε / (|M| + 1) := by positivity
  calc _ ≤ ε / (|M| + 1) * ∑ i ∈ range (g.natDegree + 1),
      ∑ j ∈ range ((g.coeff i).natDegree + 1), ‖w.1 ^ j * w.2 ^ i‖ := by
        rw [e, mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h.2 i j).1.le (norm_nonneg _)
    _ < ε / (|M| + 1) * (|M| + 1) :=
        mul_lt_mul_of_pos_left (by linarith [le_abs_self M]) hη
    _ = ε := by field_simp

theorem b1_per : GaloisAlgebraFact5 := by
  classical
  intro K g hK hg hs
  obtain ⟨d, hd0, hd⟩ := per_sep hK hg hs
  obtain ⟨δ, h0, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ d / 2 :=
    ⟨min 1 (d / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hΓ := per_cpt hK hg
  set Γ := {w : ℂ × ℂ | w.1 ∈ K ∧ g.evalEval w.1 w.2 = 0} with hΓd
  obtain ⟨η, hη, hN⟩ := per_near hΓ g (δ ^ g.natDegree) (by positivity)
  refine ⟨η, hη, fun g' h => ?_⟩
  have hdeg : ∀ x, (g'.map (evalRingHom x)).natDegree ≤ g.natDegree := fun x =>
    natDegree_map_le.trans (per_deg h)
  have hex : ∀ w : ℂ × ℂ, ∃ z, w ∈ Γ → g'.evalEval w.1 z = 0 ∧ ‖z - w.2‖ < δ := by
    intro w
    by_cases hw : w ∈ Γ
    · have := hN g' h w hw
      rw [hw.2, sub_zero, ← per_ev] at this
      obtain ⟨z, hz, hz'⟩ := per_root _ (h.1.map _) _ (hdeg w.1) δ h0 h1 _ this
      exact ⟨z, fun _ => ⟨by rw [← per_ev]; exact hz, hz'⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose β hβ using hex
  have hinj : ∀ x ∈ K, ∀ y y', g.evalEval x y = 0 → g.evalEval x y' = 0 →
      ‖β (x, y') - y‖ ≤ δ → y = y' := by
    intro x hx y y' hy hy' H
    refine hd x hx y y' hy hy' ?_
    have a := (hβ (x, y') ⟨hx, hy'⟩).2
    have b := norm_sub_le (β (x, y') - y') (β (x, y') - y)
    rw [show β (x, y') - y' - (β (x, y') - y) = y - y' by ring] at b
    simp only at a
    linarith
  have hinj' : ∀ x ∈ K, ∀ y y', g.evalEval x y = 0 → g.evalEval x y' = 0 →
      β (x, y) = β (x, y') → y = y' := fun x hx y y' hy hy' H =>
    hinj x hx y y' hy hy' (by rw [← H]; exact (hβ (x, y) ⟨hx, hy⟩).2.le)
  have huniq : ∀ w ∈ Γ, ∀ z, g'.evalEval w.1 z = 0 → ‖z - w.2‖ ≤ δ → z = β w := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ z hz H
    have mA : ∀ y, y ∈ (g.map (evalRingHom x)).roots.toFinset ↔ g.evalEval x y = 0 := fun y => by
      rw [Multiset.mem_toFinset, mem_roots (hg.map _).ne_zero, IsRoot, per_ev]
    have mB : ∀ y, y ∈ (g'.map (evalRingHom x)).roots.toFinset ↔ g'.evalEval x y = 0 :=
      fun y => by rw [Multiset.mem_toFinset, mem_roots (h.1.map _).ne_zero, IsRoot, per_ev]
    have hcard : (g'.map (evalRingHom x)).roots.toFinset.card ≤
        (g.map (evalRingHom x)).roots.toFinset.card := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (hs x hx)),
        ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hg.natDegree_map]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg x))
    obtain ⟨y', hy', e⟩ := Finset.surj_on_of_inj_on_of_card_le (fun y _ => β (x, y))
      (fun y hy => (mB _).2 (hβ (x, y) ⟨hx, (mA _).1 hy⟩).1)
      (fun a b ha hb e => hinj' x hx a b ((mA _).1 ha) ((mA _).1 hb) e) hcard z ((mB _).2 hz)
    have : y = y' := hinj x hx y y' hy ((mA _).1 hy') (by rw [← e]; exact H)
    rw [e, this]
  refine ⟨β, ?_, fun x hx y hy => ⟨(hβ (x, y) ⟨hx, hy⟩).1, fun y' hy' => hinj' x hx y y' hy hy'⟩⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  have c1 : Continuous fun v : (ℂ × ℂ) × ℂ => v.1.2 + v.2 := by fun_prop
  have c2 : Continuous fun v : (ℂ × ℂ) × ℂ => g'.evalEval v.1.1 (v.1.2 + v.2) :=
    (per_cont g').comp ((continuous_fst.comp continuous_fst).prodMk c1)
  have hC := ((hΓ.prod (isCompact_closedBall (0 : ℂ) δ)).inter_right
    ((isClosed_eq c2 (continuous_const (y := (0 : ℂ)))).inter (ht.preimage c1))).image
    continuous_fst
  refine ⟨_, hC.isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨ha, hw⟩
    refine ⟨⟨(w, β w - w.2), ⟨⟨hw, ?_⟩, ?_, ?_⟩, rfl⟩, hw⟩
    · simpa using (hβ w hw).2.le
    · simpa using (hβ w hw).1
    · simpa using ha
  · rintro ⟨⟨⟨w, u⟩, ⟨⟨-, hu⟩, hr, hm⟩, rfl⟩, hw⟩
    refine ⟨?_, hw⟩
    have := huniq w hw (w.2 + u) hr (by simpa using hu)
    show β w ∈ t
    rw [← this]; exact hm

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
