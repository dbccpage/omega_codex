import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.U.M (tower_mem_fixedField_iff₂)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem c2_of (lu : K.SmoothLayersFormModPower) (c1 : C1) (ri : PassageToBoundary) (_ : UniformInertiaBound) : C2 := by
  rintro p hp Y T v D ζ U x na vc hζ sm W dk iv B C' x' hU on co
  classical
  obtain rfl : U = ⊤ := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I, hI, -⟩, -, l3, -⟩ := lu p Y T v D ζ ⊤ x na vc hζ sm
  obtain ⟨r1, r2⟩ := ri p Y T v D ζ ⊤ x na vc hζ sm W dk iv
  replace c1 := c1 p Y T v D ζ ⊤ x na vc hζ sm W dk iv
  obtain ⟨s', sm'⟩ := (l3 B le_top).1
  let _ := Fintype.ofFinite (Y.Q ⧸ B.toSubgroup)
  have q0 : p ^ C' ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have a1 : v x' ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 ((map_pow ..).symm.trans_le (K.absoluteValue_le_of_sub_le na co.2.2.le sm.1.2.1))
  have st := mem_of_action_eq_self na co sm.1 a1 fun d => (exists_mem_action_eq_on_fixedField (hI ▸ on) d).elim fun e o => o.2 _ co.2.1 ▸ hI.le o.1 _ a1
  have gs : ∀ {w : AbsoluteValue T.KK ℝ} {L s}, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → ResidueNotPthPower (p := p) w L s → ∀ c : Qb p, w (s - algebraMap _ _ c) = max 1 ‖c‖ := fun {w _ s} na vc rd c => (le_or_gt ‖c‖ 1).elim
    (fun o => (abv_sub_algebraMap_eq_one na vc rd c o).trans (max_eq_left o).symm) fun o => by rw [max_eq_right o.le, w.map_sub, ← vc c]; exact abv_eq_of_abv_sub_lt₂ na (by rw [sub_sub_cancel_left, w.map_neg, vc]; exact rd.2.1.trans_lt o)
  obtain ⟨φ, k₀⟩ := U.M.gs_absoluteValue_property vc (gs na vc sm.1) dk
  have np : ∀ a ∈ fx (Qb p) T.af ⊤, ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ V (c : Qb p), CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V.valuation (x - algebraMap _ _ c) < 1 → ‖c‖ = ρ → a ∈ V := fun a m => (eq_or_ne a 0).elim (fun o => .of_forall fun _ V _ _ _ _ => o ▸ zero_mem V) fun o => by
    obtain ⟨e, he⟩ := k₀.fac a m o
    refine ((eventually_all_finset e.support).2 fun c _ => show ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ‖c‖ ≠ ρ from (lt_or_ge ‖c‖ 1).elim (fun l => mem_of_superset (Ioo_mem_nhdsLT l) fun _ u => u.1.ne)
      fun l => mem_of_superset self_mem_nhdsWithin fun _ u => (lt_of_lt_of_le u l).ne').mono fun ρ u V c z l n => (V.valuation_le_one_iff _).1 ?_
    rw [he V z c l, Finsupp.notMem_support_iff.1 fun m => u c m n, zpow_zero]
  obtain ⟨δ, e3, d1⟩ := ((eventually_rimFilter_abv_le_mul (r1 _).1 co.2.2).and self_mem_nhdsWithin).exists
  refine Ri_iff_eventually_rimFilter.2 ?_
  filter_upwards [tendsto_rimFilter_nhdsLT_one.eventually ((eventually_all_finset (ruP T B.toSubgroup x').support).2 fun i _ => np _ (coeff_conjugatePolynomial_mem_fixedField co.2.1 i)), e3, eventually_rimFilter_exists_circle, Ri_iff_eventually_rimFilter.1 ((r2 B le_top).1 on s' sm' _ (lt_add_one _))] with w e1 e3 ⟨ϖ₁, p0, p1, ck⟩ ⟨ow, s, sw, _⟩ ϖ Z D' hϖ hZ hD
  have nw := ck.1
  have wc := fun c => (ck.2.1 c).1
  have wx := val_eq_norm_of_Ck ck
  have x0 : 0 < w x := wx ▸ norm_pos_iff.2 p0
  have π0 : ϖ ≠ 0 := fun o => x0.ne (by rw [← hϖ, o, norm_zero, zero_pow q0])
  have eZ : Z = ϖ⁻¹ • x' := by rw [← hZ, inv_smul_smul₀ π0]
  have ZB : Z ∈ fx (Qb p) T.af B := eZ ▸ SMulMemClass.smul_mem _ co.2.1
  have Z1 : w Z = 1 := (pow_eq_one_iff_of_nonneg (w.nonneg _) q0).1 (mul_left_cancel₀ x0.ne' (by rw [mul_one]; nth_rw 1 [← hϖ]; rw [← mul_pow, ← abv_smul_eq_norm_mul wc, hZ, ← map_pow]; exact RelativeErrorBound.eq nw d1 e3))
  obtain ⟨⟨J, hJ, -, iso⟩, -⟩ := lu p Y T w D ζ B s nw wc hζ sw
  have cw : ∀ a ∈ fx (Qb p) T.af B, ∀ d, w (T.af d a) = w a ∧ (w a ≤ 1 → w (T.af d a - a) < 1) := fun a m d => (exists_mem_action_eq_on_fixedField (hJ ▸ ow) d).elim fun e o => o.2 _ m ▸ ⟨iso e o.1 a, hJ.le o.1 a⟩
  have n1 : ∀ {κ : Qb p}, ‖κ - 1‖ < 1 → ‖κ‖ = 1 := fun o => by simpa using U.M.norm_one_add_eq_one_of_lt_one₂ o
  obtain ⟨t, ht⟩ : ∃ t, t = Z - 1 := ⟨_, rfl⟩
  rw [← ht]
  have tB : t ∈ fx (Qb p) T.af B := ht ▸ sub_mem ZB (one_mem _)
  have t1 : w t ≤ 1 := ht ▸ abv_sub_le_of_le_of_le nw Z1.le w.map_one.le
  obtain ⟨Zs, hZs⟩ : ∃ Zs : _ → Prop, ∀ V, Zs V ↔ CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (x - algebraMap _ _ (ϖ ^ p ^ C' * c)) < 1 := ⟨_, fun _ => .rfl⟩
  simp only [← hZs]
  have tV : ∀ V, Zs V → ∀ d, T.af d t ∈ V := fun V z d => by
    obtain ⟨z, c, u, l⟩ := (hZs V).1 z
    obtain ⟨P, e, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap V T.KK) (p := ruP T B.toSubgroup x') ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (em _).elim (fun o => e1 i o V _ z l (by rw [norm_mul, norm_pow, hϖ, n1 u, mul_one]))
      fun o => notMem_support_iff.1 o ▸ zero_mem V⟩, rfl⟩) (ruP_monic T B.toSubgroup (a := x'))
    obtain ⟨y, o⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral V (T.af d x') from ⟨P, m, by
      rw [← eval_map (algebraMap V T.KK) (T.af d x'), show P.map _ = ruP T B.toSubgroup x' from e, ruP, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ (d : Y.Q ⧸ B.toSubgroup)) (by simp [action_quotient_out_eq co.2.1])⟩)
    rw [ht, eZ, map_sub, map_one, U.M.tower_action_smul₂, Algebra.smul_def, ← o]
    exact sub_mem (mul_mem (algebraMap_mem_of_Pl z.1 _) y.2) (one_mem _)
  have vz : ∀ V (r : Qb p), Zs V → V.valuation (t - algebraMap _ _ r) < 1 → V.valuation ((ruP T B.toSubgroup t).eval (algebraMap _ _ r)) < 1 := fun V r z l => by
    rw [ruP, eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : Y.Q) : Y.Q ⧸ B.toSubgroup))]
    exact valuation_mul_lt_one_of_lt_one_of_mem (by simpa [action_quotient_out_eq tB, V.valuation.map_sub_swap] using l) (prod_mem fun q _ => by simpa using sub_mem (algebraMap_mem_of_Pl ((hZs V).1 z).1.1 r) (tV V z _))
  have pk : ∀ κ : Qb p, ‖κ - 1‖ < 1 → ∃ s D₁ W₁, ResidueNotPthPower w (fx (Qb p) T.af ⊤) s ∧ IsDiscParameter₂ w D₁ (fx (Qb p) T.af ⊤) W₁ s ∧ (∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W₁ V ↔ Zs V) ∧ (∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.valuation (x - algebraMap _ _ (ϖ ^ p ^ C' * κ)) < 1 → V.valuation s < 1) ∧ w (t ^ p ^ C' - s) < 1 ∧
      (∀ a ∈ secondAuxiliarySubring p W₁ t, (∀ V, Zs V → ∀ d, T.af d a ∈ V) ∧ a ∈ fx (Qb p) T.af B ∧ (w a ≤ 1 → ∃ P : W₁.A[X], P.map W₁.A.subtype = ruP T B.toSubgroup a ∧ P.natDegree = p ^ C' ∧ P.Monic)) ∧
      ∃ R : W₁.A[X], (∀ i, w (R.coeff i) < 1) ∧ R.natDegree ≤ p ^ C' ∧ ∀ y, (ruP T B.toSubgroup t).eval y = y ^ p ^ C' + R.eval₂ W₁.A.subtype y - s := fun κ k => by
    have k1 := n1 k
    have k0 : κ ≠ 0 := norm_pos_iff.1 (k1 ▸ one_pos)
    have πn : ‖ϖ ^ p ^ C' * κ‖ = ‖ϖ₁‖ := by rw [norm_mul, norm_pow, hϖ, k1, mul_one, wx]
    have π1 := mul_ne_zero (pow_ne_zero (p ^ C') π0) k0
    obtain ⟨X₁, hX⟩ : ∃ X₁, (ϖ ^ p ^ C' * κ) • X₁ = x := ⟨_, smul_inv_smul₀ π1 x⟩
    obtain ⟨s1, -, W₁, d1', i1⟩ := (c1 _ π1 (πn ▸ p1)).2 w X₁ _ (πn ▸ ck) hX rfl
    have vx : ∀ V (c : Qb p), IsPlaceTrivialOnConstants (Qb p) V → V.valuation (x - algebraMap _ _ (ϖ ^ p ^ C' * (κ * c))) = V.valuation (X₁ - algebraMap _ _ c) := fun V c pl => by
      rw [← hX, ← mul_assoc, map_mul, Algebra.smul_def, ← mul_sub, map_mul, valuation_algebraMap_eq_one_of_Pl pl π1, one_mul]
    have i2 : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W₁ V ↔ Zs V := fun V => (i1 V).trans (((hZs V).trans (and_congr_right fun z => ⟨fun ⟨c, u, l⟩ => ⟨c / κ, by
      rw [div_sub_one k0, norm_div, k1, div_one]; exact (congrArg norm (sub_sub_sub_cancel_right c κ 1).symm).trans_lt (abv_sub_lt_of_lt_of_lt U.M.isNonarchimedean_toAbsoluteValue_qb u k), by rwa [← vx V _ z.1, mul_div_cancel₀ _ k0]⟩, fun ⟨c, u, l⟩ => ⟨κ * c, by
      exact (congrArg norm (show κ * c - 1 = (c - 1) * κ + (κ - 1) by ring)).trans_lt (abv_add_lt_of_lt_of_lt U.M.isNonarchimedean_toAbsoluteValue_qb (U.M.norm_mul_lt_one_of_lt_one_of_le_one u k1.le) k), vx V c z.1 ▸ l⟩⟩)).symm)
    have ts : w (t ^ p ^ C' - (X₁ - 1)) < 1 := et_tr nw (by simpa [ht] using abv_pow_sub_one_pow_prime_pow_sub_lt_one nw Y.odd (abv_prime_lt_one₂ wc) Z1.le 1 C') (by
      rw [sub_sub_sub_cancel_right]
      refine et_tr nw (b := κ • X₁) (lt_of_mul_lt_mul_left (a := w x) ?_ x0.le) (by rw [← one_smul (Qb p) X₁, smul_smul, ← sub_smul, mul_one, abv_smul_eq_norm_mul wc]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) k s1.1.2.1)
      nth_rw 1 [← hϖ]
      rw [← norm_pow, ← abv_smul_eq_norm_mul wc, smul_sub, ← _root_.smul_pow, hZ, smul_smul, hX, mul_one]
      exact e3.trans_lt (mul_lt_of_lt_one_left x0 d1))
    have bv : ∀ a ∈ secondAuxiliarySubring p W₁ t, (∀ V, Zs V → ∀ d, T.af d a ∈ V) ∧ a ∈ fx (Qb p) T.af B ∧ (w a ≤ 1 → ∃ P : W₁.A[X], P.map W₁.A.subtype = ruP T B.toSubgroup a ∧ P.natDegree = p ^ C' ∧ P.Monic) := fun a m => by
      have fL := fun a o => tower_mem_fixedField_iff₂.1 ((d1'.2.2.1 a).1 o).1
      have u : ∀ V, Zs V → ∀ d, T.af d a ∈ V := fun V z d => (Subring.closure_le (t := V.toSubring.comap (T.af d).toRingHom)).2 (by
        rintro a (rfl | o | ⟨c, rfl⟩)
        exacts [tV V z d, show T.af d a ∈ V from (fL a o d trivial).symm ▸ ((d1'.2.2.1 a).1 o).2.2 V ((i2 V).2 z), show T.af d _ ∈ V from (T.lin.1 d c).symm ▸ algebraMap_mem_of_Pl ((hZs V).1 z).1.1 c]) m
      have u' : a ∈ fx (Qb p) T.af B := (Subring.closure_le (t := (fx (Qb p) T.af B).toSubring)).2 (by
        rintro a (rfl | o | ⟨c, rfl⟩)
        exacts [tB, tower_mem_fixedField_iff₂.2 fun d _ => fL a o d trivial, (fx (Qb p) T.af B).algebraMap_mem c]) m
      exact ⟨u, u', fun l => co.1 ▸ ruP_natDegree_eq_index T B.toSubgroup (a := a) ▸ lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (d1'.2.2.1 _).2 ⟨coeff_conjugatePolynomial_mem_fixedField u' i, ruP_coeff_mem_subring T _ (integralElementsSubring₂ nw) (fun d => (cw a u' d).1.trans_le l) i,
        fun V z => ruP_coeff_mem_subring T _ V.toSubring (u V ((i2 V).1 z)) i⟩⟩, rfl⟩) (ruP_monic T _)⟩
    obtain ⟨P, P1, P2, -⟩ := (bv t (Subring.subset_closure (.inl rfl))).2.2 t1
    have eR : (P - X ^ p ^ C' + C (⟨_, d1'.2.2.2.2.2.1⟩ : W₁.A)).map W₁.A.subtype = ruP T B.toSubgroup t - X ^ p ^ C' + C (X₁ - 1) := by simp [P1]
    exact ⟨_, _, W₁, (Sm_disc_coordinate Y.odd nw wc s1 d1').1.1, d1', i2, fun V pl l => by simpa using (vx V 1 pl).symm.trans_lt (by rwa [mul_one]), ts, bv, _, fun i => (congrArg w ((coeff_map W₁.A.subtype i).symm.trans (congrArg (coeff · i) eR))).trans_lt
      (val_coeff_ruP_sub_X_pow_add_C_lt_one nw wc co.1 t1 (fun d => (cw t tB d).2 t1) ts i), natDegree_add_C.trans_le ((natDegree_sub_le _ _).trans (max_le P2.le (natDegree_X_pow_le _))), fun y => by rw [← eval_map, eR]; simp; ring⟩
  obtain ⟨V₀, z₀, v₀⟩ : ∃ V, Zs V ∧ V.valuation ((ruP T B.toSubgroup t).eval (algebraMap _ _ (0 : Qb p))) < 1 := by
    obtain ⟨s, D₁, W₁, rd, d1, i1, -, -, -, R, R1, -, R3⟩ := pk 1 (by simp)
    obtain ⟨m, l, -⟩ := c2_z3 (t := t) d1 nw wc rd q0 R1 (c := 0) (by simp) (R3 _)
    have s1 : w (-s) = 1 := by simpa using abv_sub_algebraMap_eq_one nw wc rd 0 (by simp)
    exact (c2_z1 d1 m ((abv_eq_of_abv_sub_lt₂ nw (by rwa [sub_neg_eq_add, s1])).trans s1) (by simpa using W₁.W.valuation.map_sub_lt (valuation_lt_one_of_point_of_abv_lt_one d1.1 l) d1.2.1.2.1)).imp fun V o => ⟨(i1 V).1 o.1, o.2⟩
  obtain ⟨z₁, κ, k, v₁⟩ := (hZs _).1 z₀
  obtain ⟨s₁, D₁, W₁, rd, dk₁, i1, vs, ts, bv, R, R1, R2, R3⟩ := pk κ k
  have eq : s₁ = t ^ p ^ C' + R.eval₂ W₁.A.subtype t := (sub_eq_zero.1 ((R3 t).symm.trans (eval_conjugatePolynomial_eq_zero tB))).symm
  have lA : W₁.A ≤ firstAuxiliarySubring W₁ t := fun a o => Subring.subset_closure (.inr o)
  have ctr : ∀ V (e c : Qb p), Zs V → V.valuation (s₁ - algebraMap _ _ e) < 1 → ‖c‖ < 1 → V.valuation ((ruP T B.toSubgroup t).eval (algebraMap _ _ c)) < 1 → ∃ y ∈ firstAuxiliarySubring W₁ t, s₁ - algebraMap _ _ e = (t - algebraMap _ _ c) * y := fun V e c z a l b => by
    obtain ⟨m, l, q⟩ := c2_z3 (t := t) dk₁ nw wc rd q0 R1 l (R3 _)
    obtain ⟨y, y1, y2⟩ := q eq
    obtain ⟨u, u1, u2⟩ := c2_z2 dk₁ nw wc rd m l ((i1 V).2 z) a b
    exact ⟨_, mul_mem y1 (lA u1), by rw [u2, y2, mul_assoc]⟩
  obtain ⟨y, y1, y2⟩ := ctr V₀ 0 0 z₀ (by simpa using vs _ z₁.1 v₁) (by simp) v₀
  simp only [map_zero, sub_zero] at y2 v₀
  have rt : ResidueNotPthPower w (fx (Qb p) T.af B) t := ⟨tB, t1, fun b m => not_lt.1 fun l => by
    have b2 := et_int nw l t1
    have b1 : w b ≤ 1 := (pow_le_one_iff_of_nonneg (w.nonneg _) hp.1.ne_zero).1 ((map_pow ..).symm.trans_le b2)
    have n := et_prod nw (s := Finset.univ) (f := fun _ : Y.Q ⧸ B.toSubgroup => b) fun q _ => ⟨b1, (w.map_sub _ _).trans_lt ((cw b m q.out).2 b1)⟩
    rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, co.1] at n
    have b3 : w (b ^ p ^ C') ≤ 1 := (map_pow ..).trans_le (pow_le_one₀ (w.nonneg _) b1)
    exact (rd.2.2 _ (ruN_mem_fixedField_top m)).not_gt (et_tr nw ((w.map_sub _ _).trans_lt ts) (et_tr nw ((abv_pow_sub_pow_le_abv_sub nw t1 b2 _).trans_lt l) (by rw [pow_right_comm]; exact (abv_pow_sub_pow_le_abv_sub nw b3 (et_int nw n b3) _).trans_lt n)))⟩
  have s0 := fun s o a m => (s0_holds p _ w D (fx (Qb p) T.af B) Y.odd nw wc s o).2 a m
  have dt : D t = D Z := by simp [ht]
  have sZ := (s0 s sw Z ZB).2.2 (((s0 t ((s0 s sw t tB).2.2 rt) Z ZB).2.1 Z1.le).2 (by rw [dt]))
  have d0 := sZ.2.2.2.1
  have d't : D' t ≠ 0 := by simp [hD, dt, d0]
  have al := CurveTowers.T.B.isAlgebraic_adjoin_branchedGaloisCover T (U.M.transcendental_of_derivation_ne_zero d't)
  have em := c2_em dk₁ nw wc rd (fun a o => tower_mem_fixedField_iff₂.2 fun d _ => tower_mem_fixedField_iff₂.1 o d trivial) tB (fun S hL hx a m => mem_subfield_of_generator_mem m tB (fun d e => st d (by rw [← hZ, U.M.tower_action_smul₂, ← sub_add_cancel Z 1, ← ht, map_add, map_one, e])) S hL hx)
    (fun a m => (eq_or_ne a 0).elim (fun o => ⟨0, by simp [o]⟩) fun o => let ⟨_, c, _, u, _, q⟩ := sw.2.1 {⟨a, m⟩}; ((q a (u _ (Finset.mem_singleton_self _))).1 o).elim fun n e => ⟨c ^ n, (norm_zpow c n).trans e.symm⟩) R1 eq y1 y2 (fun b a m e => by
      rw [ruP, eval_prod, map_prod] at v₀
      obtain ⟨q, l⟩ := not_forall.1 (mt (fun o => Finset.one_le_prod' fun q _ => o q) v₀.not_ge)
      have := congrArg (T.af q.out) e
      rw [map_add, map_mul, T.lin.1, map_zero, ← eq_neg_iff_add_eq_zero] at this
      exact U.M.eq_zero_of_pl_of_valuation_lt_one z₁.1 (by rw [this, Valuation.map_neg]; exact valuation_mul_lt_one_of_lt_one_of_mem (by simpa using l) ((bv a m).1 _ z₀ _))) fun a m l => by
    obtain ⟨P, P1, -, P3⟩ := (bv a m).2.2 l.le
    refine ⟨P, P3, by rw [← eval_map, P1, eval_conjugatePolynomial_eq_zero (bv a m).2.1], (congrArg w ((coeff_map W₁.A.subtype 0).symm.trans (congrArg (coeff · 0) P1))).trans ?_⟩
    simp [coeff_zero_eq_eval_zero, ruP, eval_prod, (cw a (bv a m).2.1 _).1, l]
  obtain ⟨W', dk', le⟩ := (CurveTowers.T.B.h0_of p _ w D' _ Y.odd nw wc t al d't).2 _ em
  replace le : firstAuxiliarySubring W₁ t ≤ W'.A := fun a o => le a o ((Subring.closure_le (t := integralElementsSubring₂ nw)).2 (Set.insert_subset t1 fun a o => ((dk₁.2.2.1 a).1 o).2.1) o)
  have s0' : s₁ ≠ 0 := fun o => by simpa [o] using abv_sub_algebraMap_eq_one nw wc rd 0 (by simp)
  have fw : ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V → CurveTowers.T.L.PlaceLiesInLocalDisc p W₁ V := fun V z => ⟨z.1, fun a m => (z.2 a (le (lA m))).imp fun c o => ⟨o.1, fun l => o.2 (by
    obtain ⟨b, a', u, rfl⟩ := CurveTowers.T.B.layerCount_sp dk₁ s0' m
    have := W₁.W.valuation.map_sub_lt l (valuation_mul_lt_one_of_lt_one_of_mem dk₁.2.1.2.1 (dk₁.2.2.2.1 _ u))
    rw [add_sub_cancel_right, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀] at this
    refine W'.W.valuation.map_add_lt (valuation_lt_one_of_point_of_abv_lt_one dk'.1 ((wc b).trans_lt (not_le.1 fun n => this.elim (fun o => by simp [(map_eq_zero _).1 o, not_le.2 one_pos] at n) fun o => o (dk₁.1.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ n))))) ?_
    rw [y2, mul_assoc]
    exact valuation_mul_lt_one_of_lt_one_of_mem dk'.2.1.2.1 (dk'.2.2.2.1 _ (le (mul_mem y1 (lA u)))))⟩⟩
  refine ⟨Z1, ⟨sZ.1, sZ.2.1, sZ.2.2.1, by simp [hD, d0], fun a m => ⟨hD ▸ mul_mem (inv_mem (sZ.2.2.2.2 Z ZB).1) (sZ.2.2.2.2 a m).1, ?_⟩⟩, W', dk', fun V => ⟨fun z => (i1 V).1 (fw V z), fun z => ?_⟩⟩
  · simp only [hD, Derivation.smul_apply, smul_eq_mul, map_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (sZ.2.2.2.2 a m).2 (w.nonneg _)
  clear pk np r1 r2 l3 lu ri c1 e1 s0
  have z' := (i1 V).2 z
  have tm : t ∈ V := by simpa using tV V z 1
  obtain ⟨r, hr⟩ := exists_value_of_Pl_of_isAlgebraic al z'.1 tm
  obtain ⟨e, he, -⟩ := z'.2 _ dk₁.2.2.2.2.2.1
  have r1 : ‖r‖ < 1 := not_le.1 fun n => by
    have r0 : algebraMap _ T.KK r ≠ 0 := (_root_.map_ne_zero _).2 (norm_pos_iff.1 (one_pos.trans_le n))
    have m := algebraMap_mem_discRing_of_norm_le_one₂ dk₁ wc (e := r⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ n)
    obtain ⟨c, u, u'⟩ := z'.2 _ (sub_mem (sum_mem fun i (_ : i ∈ Finset.range (p ^ C' + 1)) => mul_mem (R.coeff i).2 (pow_mem m (p ^ C' - i))) (mul_mem dk₁.2.2.2.2.2.1 (pow_mem m (p ^ C'))))
    obtain rfl : c = -1 := value_unique_of_Pl z'.1 u (by
      convert valuation_mul_lt_one_of_lt_one_of_mem (vz V r z hr) (pow_mem (algebraMap_mem_of_Pl z'.1 r⁻¹) (p ^ C')) using 2
      rw [R3, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le R2), sub_mul, add_mul, Finset.sum_mul, map_inv₀, ← mul_pow, mul_inv_cancel₀ r0, Finset.sum_congr rfl fun i o => show (R.coeff i).1 * (algebraMap _ T.KK r)⁻¹ ^ (p ^ C' - i) = (R.coeff i).1 * algebraMap _ T.KK r ^ i * (algebraMap _ T.KK r)⁻¹ ^ p ^ C' by
        rw [inv_pow_sub₀ r0 (Finset.mem_range_succ_iff.1 o), mul_assoc, mul_comm (_ ^ i), inv_pow]]
      simp; ring)
    simpa using u' (W₁.W.valuation.map_sub_lt (valuation_lt_one_of_point_of_abv_lt_one dk₁.1 (abv_sum_lt_one_of_forall_lt_one nw fun i _ => abv_mul_lt_of_lt_of_le_one (R1 i) ((dk₁.2.2.1 _).1 (pow_mem m _)).2.1)) (valuation_mul_lt_one_of_lt_one_of_mem dk₁.2.1.2.1 (dk₁.2.2.2.1 _ (pow_mem m _))))
  obtain ⟨y', y3, y4⟩ := ctr V e r z he r1 (vz V r z hr)
  have dv := secondAuxiliarySubring_exists_const_add_mul dk₁ nw wc rd z' he y3 y4
  obtain ⟨φ', k'⟩ := U.M.gs_absoluteValue_property wc (gs nw wc rt) dk'
  obtain ⟨V', z₂, hr'⟩ := dk'.2.2.2.2.2.elim fun _ ⟨_, o⟩ => o.2.2.1 r r1
  have τ0 : ∀ V : ValuationSubring T.KK, 0 < V.valuation (t - algebraMap _ _ r) := fun V => zero_lt_iff.2 (k'.pos V r)
  have cl : ∀ N : ℕ, ∀ a ∈ secondAuxiliarySubring p W₁ t, V'.valuation (t - algebraMap _ _ r) ^ N < V'.valuation a → ∃ k : ℕ, V.valuation a = V.valuation (t - algebraMap _ _ r) ^ k ∧ V'.valuation a = V'.valuation (t - algebraMap _ _ r) ^ k := fun N => N.rec
    (fun a m l => (l.not_ge ((V'.valuation_le_one_iff _).2 (secondAuxiliarySubring_le_valuationSubring (fw _ z₂) (mem_of_valuation_sub_algebraMap_lt_one z₂.1 hr') m) |>.trans_eq (pow_zero _).symm)).elim) fun N q a m l => by
      obtain ⟨_, ⟨b, rfl⟩, a', m', rfl⟩ := dv a m
      obtain rfl | b0 := eq_or_ne b 0
      · rw [map_zero, zero_add, map_mul] at l ⊢
        exact (q a' m' (lt_of_mul_lt_mul_left' ((pow_succ' _ N).symm.trans_lt l))).elim fun k o => ⟨k + 1, by rw [o.1, pow_succ'], by rw [map_mul, o.2, pow_succ']⟩
      exact ⟨0, (V.valuation.map_add_eq_of_lt_left ((valuation_mul_lt_one_of_lt_one_of_mem hr (secondAuxiliarySubring_le_valuationSubring z' tm m')).trans_eq (valuation_algebraMap_eq_one_of_Pl z'.1 b0).symm)).trans ((valuation_algebraMap_eq_one_of_Pl z'.1 b0).trans (pow_zero _).symm),
        (V'.valuation.map_add_eq_of_lt_left ((valuation_mul_lt_one_of_lt_one_of_mem hr' (secondAuxiliarySubring_le_valuationSubring (fw _ z₂) (mem_of_valuation_sub_algebraMap_lt_one z₂.1 hr') m')).trans_eq (valuation_algebraMap_eq_one_of_Pl z₂.1 b0).symm)).trans ((valuation_algebraMap_eq_one_of_Pl z₂.1 b0).trans (pow_zero _).symm)⟩
  replace cl := fun a (m : a ∈ firstAuxiliarySubring W₁ t) (o : a ≠ 0) => (k'.fac a (em.1 a m) o).elim fun f u => cl ((f r).natAbs + 1) a (c2_AB m) (by
    rw [u V' z₂ r hr', ← zpow_natCast]; exact zpow_lt_zpow_right_of_lt_one₀ (τ0 _) hr' (by omega))
  refine ⟨z'.1, fun a m => (z₂.2 a m).imp fun c o => ⟨(eq_or_ne (a - algebraMap _ _ c) 0).elim (fun n => by simp [n]) fun n => ?_, o.2⟩⟩
  obtain ⟨b, b1, b0, b2⟩ := em.2.2.1 _ (sub_mem ((dk'.2.2.1 a).1 m).1 ((fx (Qb p) T.af B).algebraMap_mem c))
  obtain ⟨i, i3, i4⟩ := cl _ b1 b0
  obtain ⟨j, j3, j4⟩ := cl _ b2 (mul_ne_zero n b0)
  rw [map_mul] at j3 j4
  refine lt_of_mul_lt_mul_right' (j3.trans_lt ((pow_lt_pow_right_of_lt_one₀ (τ0 _) hr ((pow_lt_pow_iff_right_of_lt_one₀ (τ0 _) hr').1 (j4.symm.trans_lt ?_))).trans_eq (i3.symm.trans (one_mul _).symm)))
  rw [i4]; exact mul_lt_of_lt_one_left (pow_pos (τ0 _) _) o.1
end ProPGrothendieck.CurveTowers.W
