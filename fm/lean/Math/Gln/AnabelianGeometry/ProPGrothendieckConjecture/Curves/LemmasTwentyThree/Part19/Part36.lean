import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part37

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem uniformInertiaBound_of (lu : K.SmoothLayersFormModPower) (_ : C1) (ri : PassageToBoundary) : UniformInertiaBound := by
  rintro p hp Y T v D ζ U x na vc hζ sm W dk iv B C' x' hU on co
  obtain rfl : U = ⊤ := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I, hI, -⟩, -, l3, -⟩ := lu p Y T v D ζ ⊤ x na vc hζ sm
  obtain ⟨r1, r2⟩ := ri p Y T v D ζ ⊤ x na vc hζ sm W dk iv
  obtain ⟨s', sm'⟩ := (l3 B le_top).1
  let _ := Fintype.ofFinite (Y.Q ⧸ B.toSubgroup)
  have q0 : p ^ C' ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have a1 : v x' ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 ((map_pow ..).symm.trans_le (K.absoluteValue_le_of_sub_le na co.2.2.le sm.1.2.1))
  have cj : ∀ d, v (T.af d x' - x') < 1 := fun d => (exists_mem_action_eq_on_fixedField (hI ▸ on) d).elim fun e o => o.2 _ co.2.1 ▸ hI.le o.1 _ a1
  obtain ⟨c, hc⟩ : ∃ c, c = ruP T B.toSubgroup x' - X ^ p ^ C' + C x := ⟨_, rfl⟩
  have sf := fun a => eventually_rimFilter_abv_le_mul (r1 a).1
  obtain ⟨δ, ⟨⟨⟨e1, e2⟩, e3, e4⟩, d0, d1⟩⟩ := (((((eventually_all_finset c.support).2 fun i _ => sf _ (hc ▸ val_coeff_ruP_sub_X_pow_add_C_lt_one na vc co.1 a1 cj co.2.2 i)).and (eventually_all.2 fun q : Y.Q ⧸ B.toSubgroup => sf _ (cj q.out))).and
    ((sf _ co.2.2).and (sf _ (abv_prime_lt_one₂ vc)))).and (Ioo_mem_nhdsLT one_pos)).exists
  refine ⟨δ, d1, Ri_iff_eventually_rimFilter.2 ?_⟩
  filter_upwards [(eventually_all_finset _).2 e1, eventually_all.2 e2, e3, e4, eventually_rimFilter_exists_circle, Ri_iff_eventually_rimFilter.1 ((r2 B le_top).1 on s' sm' _ (lt_add_one _))] with w e1 e2 e3 e4 ⟨ϖ, p0, p1, ck⟩ ⟨ow, s, sw, _⟩
  have nw := ck.1
  have wx := val_eq_norm_of_Ck ck
  have x0 : x ≠ 0 := w.pos_iff.1 (wx ▸ norm_pos_iff.2 p0)
  have g : ∀ c : Qb p, w x ≤ w (x - algebraMap _ _ c) := fun c => by rw [(ck.2.1 c).2, wx]; exact le_max_left _ _
  have xq : w x' ^ p ^ C' = w x := (map_pow ..).symm.trans (RelativeErrorBound.eq nw d1 e3)
  have b1 : w x' ≤ 1 := (pow_le_one_iff_of_nonneg (w.nonneg _) q0).1 (xq.trans_le (wx.trans_le p1.le))
  have b2 : w x ≤ w x' := xq ▸ pow_le_of_le_one (w.nonneg _) b1 q0
  have ln : ∀ e : Qb p, RelativeErrorBound w δ ((x' - algebraMap _ _ e) ^ p ^ C') (x - algebraMap _ _ (e ^ p ^ C')) := fun e => by
    obtain ⟨t, t0, t1, t2, t3⟩ : ∃ t ≠ 0, w x' ≤ w t ∧ w (-algebraMap _ T.KK e) ≤ w t ∧ w t ^ p ^ C' ≤ w (x - algebraMap _ _ (e ^ p ^ C')) := (le_total (w (-algebraMap _ T.KK e)) (w x')).elim
      (fun o => ⟨_, w.pos_iff.1 ((w.pos x0).trans_le b2), le_rfl, o, xq.trans_le (g _)⟩) fun o => ⟨_, w.pos_iff.1 ((w.pos x0).trans_le (b2.trans o)), o, le_rfl, by rw [w.map_neg, (ck.2.1 _).1, (ck.2.1 _).2, norm_pow]; exact le_max_right _ _⟩
    have := abv_add_le_of_le_of_le nw ((abv_add_pow_prime_pow_sub_le₂ nw hp.1 t0 t1 t2 C').trans (mul_le_mul (e4.trans (mul_le_of_le_one_right d0.le (b2.trans b1))) t3 (by positivity) d0.le)) (e3.trans (mul_le_mul_of_nonneg_left (g _) d0.le))
    rw [(hp.1.odd_of_ne_two Y.odd).pow.neg_pow] at this
    exact (congrArg w (by rw [map_pow, sub_eq_add_neg x']; ring)).trans_le this
  obtain ⟨S, hS⟩ := exists_subfield_closure_near nw (Qb p)⟮x⟯.toSubfield
  have dA : ∀ a ∈ W.A, a ∈ S := fun a m => (hS a).2 fun ε e => (eq_or_ne a 0).elim (fun o => ⟨a, o ▸ zero_mem _, .rf e.le a⟩) fun o => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos e (w.pos o)) p1
    refine ((N.rec (fun a m => ⟨0, zero_mem _, by simpa using ck.2.2 a m⟩) fun N q a m => ?_ : ∀ a ∈ W.A, ∃ r ∈ (Qb p)⟮x⟯, w (r - a) ≤ ‖ϖ‖ ^ N) a m).imp fun r u => ⟨u.1, u.2.trans hN.le⟩
    obtain ⟨b, a', m', rfl⟩ := CurveTowers.T.B.layerCount_sp dk x0 m
    obtain ⟨r, u, u'⟩ := q a' m'
    exact ⟨_, add_mem (_root_.algebraMap_mem _ b) (mul_mem (mem_adjoin_simple_self _ x) u), by rw [add_sub_add_left_eq_sub, ← mul_sub, map_mul, wx, pow_succ']; exact mul_le_mul_of_nonneg_left u' (norm_nonneg _)⟩
  have dL : ∀ a ∈ fx (Qb p) T.af ⊤, ∀ ε > 0, ∃ r ∈ (Qb p)⟮x⟯, RelativeErrorBound w ε r a := fun a m => (dk.2.2.2.2.1 a m).1.elim fun b o => (hS a).1 (mul_div_cancel_right₀ a o.2.1 ▸ div_mem (dA _ o.2.2) (dA _ o.1))
  refine ⟨fun a m d => ?_, fun a m => ?_⟩
  · obtain ⟨⟨J, hJ, -, iso⟩, -⟩ := lu p Y T w D ζ B s nw (fun c => (ck.2.1 c).1) hζ sw
    obtain ⟨e, eJ, he⟩ := exists_mem_action_eq_on_fixedField (hJ ▸ ow) d
    obtain ⟨S', hS'⟩ := exists_subfield_closure_near nw (Qb p)⟮x'⟯.toSubfield
    obtain ⟨r, u, u'⟩ := (hS' a).1 (mem_subfield_of_generator_mem m co.2.1 (mem_of_action_eq_self na co sm.1 a1 cj) S' (fun a m => (hS' a).2 (adjoin_simple_dense_of_eq_pow_add_eval nw d0 d1 g b1 dL (c := c) (n := p ^ C') (fun i => ⟨by
        simp only [hc, coeff_add, coeff_sub, coeff_X_pow, coeff_C]
        exact add_mem (sub_mem (coeff_conjugatePolynomial_mem_fixedField co.2.1 i) (by split_ifs; exacts [one_mem _, zero_mem _])) (by split_ifs; exacts [sm.1.1, zero_mem _]),
      (em _).elim (e1 i) fun o => by rw [notMem_support_iff.1 o, map_zero]; positivity⟩) (by simp [hc, eval_conjugatePolynomial_eq_zero co.2.1]) a m)) ((hS' _).2 fun ε e => ⟨_, mem_adjoin_simple_self _ x', .rf e.le _⟩)) δ d0
    have k : RelativeErrorBound w δ (T.af e r) (T.af e a) := by rw [RelativeErrorBound, ← map_sub, iso e eJ, iso e eJ]; exact u'
    refine he a m ▸ (k.sy nw d1).tr nw d1 ((adjoin_simple_induction_linear_factors (R := fun r => RelativeErrorBound w δ (T.af e r) r) (fun c => by rw [T.lin.1]; exact .rf d0.le _) (fun c => ?_) (fun _ _ s t => map_mul (T.af e) _ _ ▸ s.mul nw d1 t) (fun _ s => map_inv₀ (T.af e) _ ▸ s.inv nw d1) r u).tr nw d1 u')
    rw [RelativeErrorBound, map_sub (T.af e), T.lin.1, sub_sub_sub_cancel_right, ← action_quotient_out_eq co.2.1]
    exact (e2 _).trans (mul_le_mul_of_nonneg_left (b2.trans (le_of_pow_le_pow_left₀ q0 (w.nonneg _) (xq.trans_le ((g _).trans_eq (((ln c).eq nw d1).symm.trans (map_pow ..)))))) d0.le)
  obtain ⟨r, u, u'⟩ := dL a m δ d0
  have rt := fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c q0.bot_lt
  exact (adjoin_simple_induction_linear_factors (R := fun r => ∃ a' ∈ fx (Qb p) T.af B, RelativeErrorBound w δ (a' ^ p ^ C') r) (fun c => (rt c).elim fun e o => ⟨_, _root_.algebraMap_mem _ e, by rw [← map_pow, o]; exact .rf d0.le _⟩) (fun c => (rt c).elim fun e o => ⟨_, sub_mem co.2.1 (_root_.algebraMap_mem _ e), o ▸ ln e⟩)
    (fun _ _ ⟨_, s, t⟩ ⟨_, s', t'⟩ => ⟨_, mul_mem s s', by rw [mul_pow]; exact t.mul nw d1 t'⟩) (fun _ ⟨_, s, t⟩ => ⟨_, inv_mem s, by rw [inv_pow]; exact t.inv nw d1⟩) r u).imp fun a' o => ⟨o.1, o.2.tr nw d1 u'⟩
end ProPGrothendieck.CurveTowers.W
