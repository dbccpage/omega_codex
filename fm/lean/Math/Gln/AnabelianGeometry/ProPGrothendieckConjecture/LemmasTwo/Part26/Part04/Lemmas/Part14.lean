import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Filter
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_unit_isIntegral_mul_of_lo {F : Type} [Field F] {W W' : ResidueDisc₂ F} (l : Lo W W') {a : F} (h : IsIntegral W'.A a) : ∃ c ∈ W'.A, W.valuation c = 1 ∧ IsIntegral W.A (c * a) := by
  obtain ⟨f, m, e⟩ := h
  choose c c1 c2 c3 c4 using fun i => l.2.2 _ (f.coeff i).2
  refine ⟨∏ i ∈ Finset.range f.natDegree, c i, prod_mem fun i _ => c1 i, by rw [map_prod]; exact Finset.prod_eq_one fun i _ => c3 i, ?_⟩
  generalize hC : ∏ i ∈ Finset.range f.natDegree, c i = C
  have k : IsIntegral W.A C := hC ▸ IsIntegral.prod _ fun i _ => c2 i
  have m' := m.map W'.A.subtype
  refine isIntegral_trans (A := integralClosure W.A F) _ ⟨((f.map W'.A.subtype).scaleRoots C).toSubring (integralClosure W.A F).toSubring fun x o => ?_, (Polynomial.monic_toSubring _ _ _).2 ((Polynomial.monic_scaleRoots_iff _).2 m'), ?_⟩
  · obtain ⟨i, u, rfl⟩ := Polynomial.mem_coeffs_iff.1 o
    rw [Polynomial.coeff_scaleRoots]
    obtain q | rfl | q := lt_trichotomy i (f.map W'.A.subtype).natDegree
    · obtain ⟨n, r⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt q)
      rw [r, pow_succ', ← mul_assoc, Polynomial.coeff_map]
      refine IsIntegral.mul ?_ (k.pow _)
      rw [← hC, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 (q.trans_le Polynomial.natDegree_map_le)), ← mul_assoc]
      exact (c4 i).mul (IsIntegral.prod _ fun i _ => c2 i)
    · rw [m'.coeff_natDegree, one_mul]; exact k.pow _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt q, zero_mul]; exact isIntegral_zero
  rw [Polynomial.eval₂_eq_eval_map]
  exact (congrArg (Polynomial.eval (C * a)) (Polynomial.map_toSubring _ (integralClosure W.A F).toSubring _)).trans (Polynomial.eval₂_id.symm.trans (Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id F) (s := C) ((Polynomial.eval₂_map W'.A.subtype _ a).trans e)))
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem fx_antitone_subgroup {O O' : Subgroup X.P} (h : O ≤ O') : fx (Qb p) X.T.af O' ≤ fx (Qb p) X.T.af O := IntermediateField.adjoin.mono _ _ _ fun _ z d o => z d (h o)
theorem dm_of_lo_of_dk (km : Z.TowerLayersStatement) {U O : Subgroup X.P} {U' : OpenSubgroup X.P} {W W' s d} (l : Lo W W') (k : IsDiscParameter₂ X.v X.D (fx _ X.T.af U') W' s) (le : O ≤ U') (u : d ∈ U') (h : FixesPointOverDisc X U O W d) : FixesPointOverDisc X U' O W' d := ⟨u, fun a m i => by
  obtain ⟨c, c1, c2, c3⟩ := exists_unit_isIntegral_mul_of_lo l i
  have c4 := ((k.2.2.1 c).1 c1).1
  have := h.2 _ (mul_mem (fx_antitone_subgroup le c4) m) c3
  rw [map_mul, ((km p X U' _ rfl).2.2.2.2.2.1 c).1 c4 d u, ← mul_sub, map_mul, c2, one_mul] at this
  obtain ⟨V, A⟩ := W'
  obtain rfl : V = _ := l.1
  exact this⟩
theorem tower_valuation_lt_one_of_abs_lt_one {W : ValuationSubring X.T.KK} (pt : G.IsSpecialFibrePoint₂ p X.v W) {a} (h : X.v a < 1) : W.valuation a < 1 := lt_of_not_ge fun q => by
  have a0 : a ≠ 0 := fun z => by simp [z] at q
  exact (pt.1 _ ((W.valuation_le_one_iff _).1 ((map_inv₀ W.valuation _).trans_le (inv_le_one_of_one_le₀ q)))).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (X.v.pos a0)).2 h)
theorem abs_eq_one_of_valuation_eq_one {W : ValuationSubring X.T.KK} (pt : G.IsSpecialFibrePoint₂ p X.v W) {a} (h : W.valuation a = 1) : X.v a = 1 := (pt.1 _ ((W.valuation_le_one_iff _).1 h.le)).antisymm (not_lt.1 fun q => (tower_valuation_lt_one_of_abs_lt_one pt q).ne h)
theorem exists_derivedSeries_le_subgroupOf {O U : Subgroup X.P} (h : ∃ n, derivedSeries X.P n ≤ O) : ∃ n, derivedSeries U n ≤ O.subgroupOf U := h.imp fun n o _ m => o (map_derivedSeries_le_derivedSeries U.subtype n ⟨_, m, rfl⟩)
end
theorem discUnderAllSteps_of_lemmas (km : Z.TowerLayersStatement) (de : DiscLiftsToPointField) (sl : SL) (sv : SolubleTameCoveringsSplit) (rs : RadicialStep) : DiscUnderAllSteps := by
  intro p _ X ζ N W s V H A _ O τ m hζ md sm dk kb nV pV sV hH h
  have pp : p.Prime := Fact.out
  have nH : H.toSubgroup.Normal := by rw [hH]; have := Subgroup.normal_iInf_normal fun i => (O i).isNormal'; infer_instance
  obtain ⟨U, W', hU, lo, dk', kb', η, η1, f, f1, f2, f3, f4⟩ := de p X ⊤ H W s le_top (nH.subgroupOf _) dk
  have mo : ∀ {Q : Subgroup X.P} {d}, H.toSubgroup ≤ Q → d ∈ U → FixesPointOverDisc X ⊤ Q W d := fun q o => ⟨trivial, fun a u => ((hU _).1 o).2 a (fx_antitone_subgroup q u)⟩
  have uV : U ≤ V := fun d o => sv p X ⊤ V W s le_top (nV.subgroupOf _) dk (by simpa using pV) (exists_derivedSeries_le_subgroupOf sV) d (mo (hH.le.trans inf_le_left) o)
  have uO : ∀ i, ∀ d ∈ U, d ^ p ∈ O i := fun i d o => by
    obtain ⟨h1, h2, h3, ⟨e, e1, e2, e3⟩, h4, h5⟩ := h i
    obtain ⟨k, hk, k0⟩ := (e3.and (eventually_ne_atTop 0)).exists
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    have z1 := (hζ (k + 1)).1
    have zz : ∀ a b : ℕ, (p : ℤ_[p]) ^ (k + 1) ∣ (a : ℤ_[p]) - b → ζ (k + 1) ^ a = ζ (k + 1) ^ b := fun a b q => pow_eq_pow_of_modEq
      ((Nat.modEq_iff_dvd.2 (by exact_mod_cast (PadicInt.pow_p_dvd_int_iff (k + 1) (a - b)).1 (by exact_mod_cast q))).symm) z1.pow_eq_one
    have ap : ∀ x : ℤ_[p], (p : ℤ_[p]) ^ (k + 1) ∣ x - x.appr (k + 1) := fun x => Ideal.mem_span_singleton.1 (x.appr_spec _)
    obtain ⟨y, y0, hy⟩ := (km p X ⊤ _ rfl).2.2.2.2.2.2.2 ⟨⟨fun d => ζ (k + 1) ^ (e d).toAdd.appr (k + 1), (zz _ 0 (by simpa using (ap 0).neg_right)).trans (pow_zero _)⟩, fun a b => (zz _ _ (by
        have := ((ap (e a).toAdd).add (ap (e b).toAdd)).sub (ap (e (a * b)).toAdd)
        rw [map_mul, toAdd_mul] at this ⊢
        convert this using 1; push_cast; ring)).trans (pow_add ..)⟩
      ((IsLocallyConstant.iff_eventually_eq _).2 fun a => (((continuous_toAdd.comp e2).tendsto a).eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 pp.pos : (0 : ℝ) < p) (-(k + 1 : ℕ))))).mono fun b q => zz _ _ (by
        have := ((Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 q))).sub (ap (e b).toAdd)).add (ap (e a).toAdd)
        convert this using 1; simp))
    replace hk := hk y ⟨y0, hy⟩
    have z2 := z1.pow (pow_pos pp.pos _) (pow_succ p k)
    have hy' : ∀ d, X.T.af d (y ^ p ^ k) = (ζ (k + 1) ^ p ^ k) ^ (τ i d).toAdd.appr (k + 1) • y ^ p ^ k := fun d => by
      rw [map_pow, show X.T.af d y = _ from hy ⟨d, trivial⟩, smul_pow, pow_right_comm (ζ (k + 1)) (p ^ k), ← show (e ⟨d, trivial⟩).toAdd = (τ i d).toAdd from e1 _]; rfl
    let L : OpenSubgroup X.P := ⟨LevelSubgroupAt (τ i) 1, Subgroup.isOpen_mono h1 (O i).isOpen'⟩
    have mL : ∀ d, d ∈ L ↔ (p : ℤ_[p]) ∣ (τ i d).toAdd := fun d => Ideal.mem_span_singleton.trans (by rw [pow_one])
    obtain ⟨W₁, t, l1, d1⟩ := rs p X ⊤ L W s le_top ((Subgroup.normal_comap _).subgroupOf _) dk (y ^ p ^ k) sm (IntermediateField.subset_adjoin _ _ fun d _ => by
        rw [map_pow, hy', smul_pow, pow_right_comm, z2.pow_eq_one, one_pow, one_smul]) (fun d _ => by
        rw [mL, hy', Algebra.smul_def, mul_eq_right₀ (pow_ne_zero _ y0), map_eq_one_iff _ (algebraMap (Qb p) X.T.KK).injective, z2.pow_eq_one_iff_dvd, dvd_iff_dvd_of_dvd_sub ((dvd_pow_self _ k0).trans (ap _)), ← Int.natCast_dvd_natCast]
        simpa only [pow_one, Int.cast_natCast] using PadicInt.pow_p_dvd_int_iff (p := p) 1 ((τ i d).toAdd.appr (k + 1) : ℕ)) (by
        have : p * X.D (y ^ p ^ k) / y ^ p ^ k / X.D s = m i / X.D s + (p ^ (k + 1) * X.D y / y - m i) / X.D s := by
          obtain ⟨n, r⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k pp.ne_zero)
          rw [← add_div, add_sub_cancel, Derivation.leibniz_pow, pow_succ (p : X.T.KK), ← Nat.cast_pow, r]
          congr 1
          simp only [Nat.succ_sub_one, nsmul_eq_mul, smul_eq_mul, pow_succ]; field_simp
        rw [this, Valuation.map_add_eq_of_lt_left _ (h5 ▸ tower_valuation_lt_one_of_abs_lt_one dk.1 (by rwa [map_div₀, h4, div_one])), h5])
    exact sv p X L (O i).toOpenSubgroup W₁ t h1 ((O i).isNormal'.subgroupOf _) d1 h2 (exists_derivedSeries_le_subgroupOf h3) _ (dm_of_lo_of_dk km l1 d1 h1 ((mL _).2 (by simp)) (mo (hH.le.trans (inf_le_right.trans (iInf_le _ i))) (pow_mem o p)))
  have fx' := fun Q => (km p X Q _ rfl).2.2.2.2.2.1
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have := nH.subgroupOf U.toSubgroup
  have op : IsOpen (H.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup) := H.isOpen.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ op
  let ι : W.A →+* fx (Qb p) X.T.af ⊤ := W.A.subtype.codRestrict _ fun a => ((dk.2.2.1 a).1 a.2).1
  refine ⟨U, W', uV, ⟨fun d o => (hU d).2 ⟨trivial, fun a _ i => tower_valuation_lt_one_of_abs_lt_one dk.1 (o a (dk.1.1 a ((W.W.valuation_le_one_iff a).1 ?_)))⟩, ?_⟩, lo⟩
  · exact (Valuation.valuationSubring.integers W.W.valuation).mem_of_integral (i.map_of_comp_eq (W.A.subtype.codRestrict _ fun a => (W.W.valuation_le_one_iff _).2 (dk.2.2.2.1 a a.2)) (RingHom.id _) rfl)
  rw [H.toSubgroup.normalCore_eq_self]
  refine ⟨fun d o => (hU d).2 ⟨trivial, fun a u _ => by rw [(fx' H a).1 u d o, sub_self, map_zero]; exact zero_lt_one⟩, ⟨op, inferInstance, IsPGroup.iff_card.1 fun x => x.inductionOn fun u => ⟨1, (QuotientGroup.eq_one_iff (u ^ p ^ 1)).2 ?_⟩⟩,
    f1 ▸ sl p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 s η (f.map ι) sm (f2.map ι) (fun i => by rw [Polynomial.coeff_map]; exact ((dk.2.2.1 _).1 (f.coeff i).2).2.1) ((Polynomial.eval₂_map ι (algebraMap _ _) η).trans f3)
      (by rw [Polynomial.derivative_map]; exact (congrArg X.v (Polynomial.eval₂_map ι (algebraMap _ _) η)).trans (abs_eq_one_of_valuation_eq_one dk.1 f4)), dk', kb' N md kb⟩
  rw [pow_one]
  exact hH.ge ⟨pow_mem (uV u.2) p, Subgroup.mem_iInf.2 fun i => uO i u u.2⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
