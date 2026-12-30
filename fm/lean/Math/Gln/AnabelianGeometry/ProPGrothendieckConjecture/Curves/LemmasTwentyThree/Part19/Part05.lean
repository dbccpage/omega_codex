import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
theorem relIndex_inf_eq_index_of_sup_eq_top {Q : Type} [Group Q] {O U : Subgroup Q} [U.Normal] [U.FiniteIndex] (h : O ⊔ U = ⊤) : (O ⊓ U).relIndex U = O.index := by
  have a := Subgroup.relIndex_mul_index (inf_le_right : O ⊓ U ≤ U)
  rw [← Subgroup.relIndex_mul_index (inf_le_left : O ⊓ U ≤ O), Subgroup.inf_relIndex_left, ← Subgroup.relIndex_sup_right O U, h, Subgroup.relIndex_top_right, mul_comm] at a
  exact mul_left_cancel₀ Subgroup.FiniteIndex.index_ne_zero a
set_option maxHeartbeats 600000 in
theorem cl_of (bf : CuspidalFrameLemma) (ft : FT) (fn : NormFormsOnRadicialLayer) (sp : CuspidalOneStepLemma) (cg : CLg) (co : CLo) : ClustersLemma := by
  intro p hp Y T v D x₀ fl na cv m0 d0 ζ γ r S V z mk t re ki W x τ dk sz s0 b0 B s C σ j a a0 bz j2 jp
  replace sp := sp p Y T v D x₀ fl na cv m0 d0 ζ γ r S V z mk t re ki W x τ dk sz s0 b0
  replace co := co p Y T v D x₀ fl na cv m0 d0 ζ γ r S V z mk t re ki W x τ dk sz s0 b0
  obtain ⟨iso, -, gd, -⟩ := bf p Y T v D x₀ fl na cv m0 d0 ζ γ r S V z mk
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have pi := norm_sub_one_pos_and_lt_one z1
  obtain ⟨vp, p0, p1⟩ := abv_prime_eq_inv_pos_lt_one (F := T.KK) cv
  obtain ⟨pz, pl⟩ := val_prime_eq_norm_sub_one_pow_and_lt cv z1 (c := 1) (by norm_num)
  have tt q : t ((t q)⁻¹ * q) = 1 := by simp [re.2.1.2.1]
  have on {H U : Subgroup Y.Q} (h : t.range ≤ H) (k : t.ker ≤ U) : SubgroupPairCondition₂ (DistinguishedElements T v) (H ⊓ U) U := fun u m => ⟨_, ki.le (tt u), by simpa using h ⟨u, rfl⟩, U.mul_mem m (U.inv_mem (k (tt u)))⟩
  have fm {H K : Subgroup Y.Q} (l : H ≤ K) {a} (m : a ∈ fx (Qb p) T.af K) : a ∈ fx (Qb p) T.af H := (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d (l o)
  have x1 : v x ≤ 1 := dk.1.1 _ ((W.W.valuation_le_one_iff x).1 dk.2.1.2.1.le)
  have dx : v (D x) = 1 := by
    obtain ⟨-, -, -, x', ⟨-, m, c⟩, e, -⟩ := b0
    have := (cl_th (gd ⊤ (Set.subset_univ _)).1 (one_mem _) (by simp [d0]) m dk.2.1.1 ⟨x1, by simpa using c⟩).2
    simpa using (this.sy na).one na (by simpa using e)
  have sx (U : OpenSubgroup Y.Q) (h : DistinguishedElements T v ⊆ U) : IsSmoothWithCoordinate v D (fx _ T.af U) x := have k := (s0_holds p _ v D _ Y.odd na cv x₀ (gd U h).1).2 x (fm le_top dk.2.1.1); k.2.2 ((k.2.1 x1).2 (by simp [dx, d0]))
  have vx : v x = 1 := x1.antisymm (by simpa [hp.out.ne_zero] using (sx ⊤ (Set.subset_univ _)).1.2.2 0 (zero_mem _))
  have f0 (O : OpenSubgroup Y.Q) {C x'} (h : t.range ≤ O) (c : IsRootOfCoordinate O.toSubgroup T v x C x') l ξ := fn p Y T v D ζ ⊤ x na cv z (sx ⊤ (Set.subset_univ _)) O C x' τ l ξ le_top (by simpa using on h le_top) ((Subgroup.relIndex_top_right _).trans c.1) c.2.1 c.2.2
  have sj (O : OpenSubgroup Y.Q) {s : O.toSubgroup →* _} {C σ} (b : IsBaseWithClosedClass S t s T v D ζ W x C σ τ) : Function.Surjective s := by
    obtain ⟨ba, -, ⟨-, rz, -, y, ξ, k, y1, y2, e, -, q, -⟩, x', c, dx', -⟩ := b
    have sm := (f0 O ba.1 c 1 0).1
    have s0 := v.pos sm.2.2.2.1
    have := (ft p Y T v D ζ O x' na cv z sm s y ξ k y1 e (by rw [q, ← dx']; gcongr) (by rw [q, ← dx']; exact mul_lt_mul_of_pos_right (pow_lt_one₀ pi.1.le pi.2 hp.out.ne_zero) s0)).1
    obtain ⟨d, n⟩ := not_forall.1 fun o : ∀ d, (p : ℤ_[p]) ∣ (s d).toAdd => hp.out.ne_one (this.symm.trans (Subgroup.relIndex_eq_one.2 fun d m => mem_mapsIntoFinitePadicExtension_iff_exists.2 ⟨m, by simpa using o _⟩))
    exact padicHom_surjective_of_not_dvd rz.1.2.1 n
  obtain ⟨⟨O, oO⟩, rfl, s', b', ss⟩ : ∃ O : OpenSubgroup Y.Q, O.toSubgroup = CurveTowers.T.B.CharacterLevelSubgroup₂ s a ∧ ∃ s' : O.toSubgroup →* _, IsBaseWithClosedClass S t s' T v D ζ W x (C + a) (p ^ a * σ) τ ∧ ∀ (d : B.toSubgroup) d', d'.1 = d.1 → s' d' ^ p ^ a = s d := by
    clear a0
    induction a with
    | zero => exact ⟨B, Subgroup.ext fun g => by simp [mem_mapsIntoFinitePadicExtension_iff_exists], s, by simpa using bz, fun d d' e => by simp [Subtype.ext e]⟩
    | succ a ih =>
      obtain ⟨O, e, s', b, q⟩ := ih
      obtain ⟨-, s₁, _, c, -, i, k⟩ := sp O s' s' ∅ _ _ 1 (p ^ (a + 1) * σ) 1 b b.2.2.1 (.inr rfl) (pow_lt_one₀ pi.1.le pi.2 hp.out.ne_zero) (one_pow _) (by ring)
      obtain rfl := i rfl
      have u g (m : g ∈ O) (m' : g ∈ B) : (s ⟨g, m'⟩).toAdd = p ^ a * (s' ⟨g, m⟩).toAdd := by rw [← q _ ⟨g, m⟩ rfl]; simp
      refine ⟨⟨_, cl_op b.2.2.1.2.1.1.2.1⟩, Subgroup.ext fun g => mem_mapsIntoFinitePadicExtension_iff_exists.trans (.trans ⟨fun ⟨m, w⟩ => ⟨(mem_mapsIntoFinitePadicExtension_iff_exists.1 (e.le m)).1, by rw [u g m, pow_add]; exact mul_dvd_mul_left _ w⟩, fun ⟨m, w⟩ => ?_⟩ mem_mapsIntoFinitePadicExtension_iff_exists.symm), _, c, fun d d' w => by
        rw [pow_succ', pow_mul, k ⟨_, (mem_mapsIntoFinitePadicExtension_iff_exists.1 d'.2).1⟩ d' rfl, q d _ w]⟩
      have o := e.ge (mem_mapsIntoFinitePadicExtension_iff_exists.2 ⟨m, (pow_dvd_pow _ a.le_succ).trans w⟩)
      exact ⟨o, by rwa [u g o, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne _))] at w⟩
  obtain ⟨U, d, J, w, ε, e, l, E, kU, td, sd, cJ, di, rz, kl, ⟨-, ⟨wc, wa⟩, w1⟩, ew, lc, le, Ec, nm, un⟩ := cg p Y γ r S t re B τ s a j a0 j2 jp bz.1 b0.2.2.1.2.1 b0.2.2.1.2.2.1 (sj ⊤ b0) bz.2.2.1.2.1 bz.2.2.1.2.2.1 (sj B bz) bz.2.1
  refine ⟨J, e, cJ, di, rz, kl, ?_⟩
  let O : OpenSubgroup Y.Q := ⟨CurveTowers.T.B.CharacterLevelSubgroup₂ s a, oO⟩
  obtain ⟨ba, -, ⟨-, ⟨⟨-, sc, -⟩, -⟩, -, -, ξs, -, -, -, -, ls, vs, -⟩, x', c', rfl, -⟩ := bz
  obtain ⟨ba', nm', ⟨-, ⟨⟨-, sc', -⟩, -⟩, -⟩, X, cX, vX, mo⟩ := b'
  obtain ⟨-, -, ⟨-, -, -, yτ, m, kτ, -, -, em, lm, vm, -⟩, -⟩ := b0
  rw [one_mul] at vs vm
  rw [vs] at ls
  rw [vm] at lm
  have mm : m ∈ fx (Qb p) T.af ⊤ := by simpa [em] using (logDeriv_kummerRoot_mem_and_abv_le z (O := ⊤) (sx ⊤ (Set.subset_univ _)) kτ).1
  have D0 : D x ≠ 0 := v.pos_iff.1 (dx ▸ one_pos)
  have iU : DistinguishedElements T v ⊆ U := ki.ge.trans kU
  have sB := (f0 B ba.1 c' 1 0).1
  obtain ⟨sO, -, fO⟩ := f0 O ba'.1 cX s' (m / D x)
  obtain ⟨μ, mμ, lμ, cμ⟩ := fO sc' nm' (by rwa [div_mul_cancel₀ _ D0, dx])
  have OB : O.toSubgroup ≤ B.toSubgroup := Subgroup.map_subtype_le _
  have luB := K.lu_holds₂ p Y T v D ζ B x' na cv z sB
  have luO := K.lu_holds₂ p Y T v D ζ O X na cv z sO
  have X0 := v.pos sO.2.2.2.1
  have lt {s : T.KK} (h : D s ≠ 0) {n} (n0 : n ≠ 0) : v (p ^ n * D s) < v (D s) := by rw [v.map_mul, v.map_pow]; exact mul_lt_of_lt_one_left (v.pos h) (pow_lt_one₀ p0.le p1 n0)
  obtain ⟨⟨u, ku⟩, lu⟩ := luB.2.2.2 s a sc
  have vu : v (p ^ a * D u / u) = v (D x') := (abv_eq_of_abv_sub_lt₂ na ((abv_logDeriv_kummerRoot_sub_lead_lt na cv z sB ls ku (lt sB.2.2.2.1 a0)).trans_eq vs.symm)).trans vs
  have pa : v p ^ a * v (D X) = v (D x') := by rw [vX, vp, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _))]
  have fu g (m : g ∈ B) : T.af g u = u ↔ g ∈ O := by
    classical
    exact (af_eq_self_iff_pow_dvd_of_Kq z (H := B) (E := fun g => if h : g ∈ B then (s ⟨g, h⟩).toAdd else 0) ⟨ku.1, fun x m => by simpa [show x ∈ B from m] using ku.2 ⟨x, m⟩⟩ m).trans (by simp [m]; exact (mem_mapsIntoFinitePadicExtension_iff_exists.trans (by simp [m])).symm)
  have uO : u ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun g m => (fu g (OB m)).2 m
  obtain ⟨ω, hω⟩ : ∃ ω, ω = D u / u := ⟨_, rfl⟩
  rw [mul_div_assoc, ← hω] at vu
  have mω : ω ∈ fx (Qb p) T.af O := hω ▸ div_mem (sO.2.2.2.2 u uO).1 uO
  have vω : v ω = v (D X) := mul_left_cancel₀ (pow_ne_zero a p0.ne') (by rw [pa, ← vu, v.map_mul, v.map_pow])
  have cω : HasSameResidue v ((ω / D X) ^ p ^ (C + a)) (m / D x) := by
    have := abv_sub_lt_of_lead_of_lead na z ((lead_pow_prime_pow_iff cv z a).2 lμ) ((MonoidHom.ext fun g => (ss (Subgroup.inclusion OB g) g rfl).symm : s.comp (Subgroup.inclusion OB) = s' ^ p ^ a) ▸ pa.symm ▸ lead_comp_inclusion₂ na cv z OB sO (lu _ u ku (lt sB.2.2.2.1 a0)))
    rw [mul_div_assoc, ← hω, ← mul_sub, v.map_mul, v.map_pow, mul_lt_mul_iff_right₀ (pow_pos p0 a), ← div_lt_one X0, ← map_div₀, sub_div, mul_div_cancel_right₀ _ sO.2.2.2.1] at this
    exact ((HasSameResidue.sy na ⟨by simp [vω, X0.ne'], this⟩).pow na _).tr na ⟨by simp [vm, dx], cμ⟩
  let O' := O ⊓ U.toOpenSubgroup
  have := U.2
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := U.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨⟨yE, kE⟩, lE⟩ := (K.lu_holds₂ p Y T v D ζ U.toOpenSubgroup x na cv z (sx _ iU)).2.2.2 E 1 Ec
  obtain ⟨sL, fr, fL⟩ := fn p Y T v D ζ U.toOpenSubgroup x na cv z (sx _ iU) O' (C + a) X E l (p ^ 1 * D yE / yE / D x) inf_le_right (on ba'.1 kU)
    ((relIndex_inf_eq_index_of_sup_eq_top (top_unique fun q _ => by simpa using Subgroup.mul_mem_sup (ba'.1 ⟨q, rfl⟩) (kU (tt q)))).trans cX.1) (fm inf_le_left cX.2.1) cX.2.2
  obtain ⟨ν, mν, lν, cν⟩ := fL lc nm (by rw [div_mul_cancel₀ _ D0]; exact lE _ yE kE (lt D0 one_ne_zero))
  obtain ⟨mE, vE⟩ := logDeriv_kummerRoot_mem_and_abv_le z (sx _ iU) kE
  obtain ⟨o1, o2⟩ := co U E yE m iU un kE mm lm
  rw [pow_one] at cν mE vE
  have cO g (m : g ∈ O) : d.1⁻¹ * g * d ∈ O := (mem_mapsIntoFinitePadicExtension_iff_exists.1 m).elim fun h q => mem_mapsIntoFinitePadicExtension_iff_exists.2 ⟨(d⁻¹ * ⟨g, h⟩ * d).2, show _ ∣ (s (d⁻¹ * ⟨g, h⟩ * d)).toAdd by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using q⟩
  have cO' g (m : g ∈ O') : d.1⁻¹ * g * d ∈ O' := ⟨cO g m.1, U.2.conj_mem' _ m.2 _⟩
  have st b (m : b ∈ fx (Qb p) T.af O') : T.af d b ∈ fx (Qb p) T.af O' := (tower_mem_fixedField_iff T _ _).2 fun g k => by simpa using congrArg (T.af d) ((tower_mem_fixedField_iff T _ _).1 m _ (cO' g k))
  have w0 : ζ a - 1 ≠ 0 := sub_ne_zero.2 ((z a).1.ne_one (Nat.one_lt_pow a0 hp.out.one_lt))
  have wl : ‖ζ 1 - 1‖ ≤ ‖ζ a - 1‖ ∧ ‖ζ a - 1‖ < 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero a0
    refine a.rec ⟨le_rfl, pi.2⟩ fun n i => ?_
    simp only [← cv, map_sub, map_one] at i ⊢
    rw [← (z (n + 1)).2, map_pow] at i
    have k := cl_r1 na cv i.2
    exact ⟨i.1.trans (by simpa using st_pow na (HasSameResidue.le na ⟨v.map_one.le, k⟩) v.map_one.le p), k⟩
  have it {b} := iterate_difference_of_unit na cv sL (fm inf_le_left mω) vω (a := b) w0 wl.2 (fun _ _ => fieldAction_smul ..) st fun b k l => by
    simpa only [mul_div_mul_left _ _ (pow_ne_zero a (v.pos_iff.1 p0))] using hasSameResidue_action_sub_derivation na cv z (O := B ⊓ U.toOpenSubgroup) ((luB.2.2.1 _ inf_le_left).2 fun g k => ⟨k.2, iU k.1⟩) a0 (fm inf_le_left (kummerRoot_pow_mem_and_fixed_by_ker z ku).1) (ω := p ^ a * ω) (by rw [hω, mul_div_assoc]) vu
      ⟨d.2, kU td⟩ (by rw [ku.2 d, sd, (root_pow_eq_iff_prime_pow_dvd_sub z (j := 1)).2 (by simpa using (cl_ap (1 : ℤ_[p]) a).neg_right), pow_one]) (fun g o q => (tower_mem_fixedField_iff T _ _).1 k g ⟨(fu g o.1).1 q, o.2⟩) l
  obtain ⟨Y₀, k0, Y1⟩ : ∃ y, Km T ζ l 1 y ∧ v y = 1 := by
    obtain ⟨y, k⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O' l lc 1
    obtain ⟨c, q⟩ := exists_abv_smul_eq_one_of_pow_mem cv sL (pow_ne_zero 1 hp.out.ne_zero) (kummerRoot_pow_mem_and_fixed_by_ker z k).1 k.1
    exact ⟨_, ⟨v.pos_iff.1 (q ▸ one_pos), fun g => by rw [fieldAction_smul, k.2, smul_comm]⟩, q⟩
  have q0 : ClusterAuxiliaryCondition T ζ Y₀ 1 O' ε := ⟨k0.1, fun g m => (le ⟨g, m⟩).1 ▸ k0.2 ⟨g, m⟩⟩
  obtain ⟨Z, kZ⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O (.mk' (fun g => ofAdd (w g)) fun a b => congrArg ofAdd (wa _ a.2 _ b.2)) (continuous_ofAdd.comp wc.domRestrict) 2
  replace kZ : ClusterAuxiliaryCondition T ζ Z 2 O w := ⟨kZ.1, fun g m => kZ.2 ⟨g, m⟩⟩
  obtain ⟨⟨Ze, ke⟩, le'⟩ := luO.2.2.2 e 2 kl.2.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' j2
  rw [Nat.add_sub_cancel] at ew
  have qe : ClusterAuxiliaryCondition T ζ Ze 2 O fun g => (clD d.1)^[n] w g - (clD d.1)^[n] w (t g) := ⟨ke.1, fun g m => by simpa only [ew] using ke.2 ⟨g, m⟩⟩
  have qz := Kq_div_of_dvd_sub z (Kq_iterate_af_div z cO kZ n) qe (G := fun g => (clD d.1)^[n] w (t g)) fun _ _ => by simp
  have qg := Kq_div_of_dvd_sub z (H := O'.toSubgroup) ⟨(kummerRoot_pow_prime_of_succ z kZ).1, fun g m => (kummerRoot_pow_prime_of_succ z kZ).2 g m.1⟩ (Kq_iterate_af_div z cO' q0 1) (G := 0) fun g m => by simpa using (le ⟨g, m⟩).2
  have M (n : ℕ) : (∀ b c, (fun y => T.af d y / y)^[n] (b / c) = (fun y => T.af d y / y)^[n] b / (fun y => T.af d y / y)^[n] c) ∧ (∀ b, (fun y => T.af d y / y)^[n] (b ^ p) = (fun y => T.af d y / y)^[n] b ^ p) ∧
      ∀ b ∈ fx (Qb p) T.af O', (fun y => T.af d y / y)^[n] b ∈ fx (Qb p) T.af O' := n.rec ⟨fun _ _ => rfl, fun _ => rfl, fun _ => id⟩ fun n i => by
    simp only [Function.iterate_succ_apply', i.1, i.2.1, map_div₀, map_pow, div_pow]
    exact ⟨fun _ _ => div_div_div_comm .., fun _ => trivial, fun b m => div_mem (st _ (i.2.2 b m)) (i.2.2 b m)⟩
  have mg := (M · |>.2.2 _ ((tower_mem_fixedField_iff T _ _).2 fun g m => (af_eq_self_iff_pow_dvd_of_Kq z qg m).2 (dvd_zero _)))
  have g0 := (Kq_iterate_af_div z cO' qg · |>.1)
  have r0 : v p ≤ ‖ζ a - 1‖ ^ (n + 1) := pz.trans_le ((pow_le_pow_left₀ pi.1.le wl.1 _).trans (pow_le_pow_of_le_one (norm_nonneg _) wl.2.le (by omega)))
  have dg := abv_prime_mul_logDeriv_lt na cv sL (mg n) (g0 n) (ρ := ‖ζ a - 1‖ ^ (n + 1)) (by
    cases n with
    | zero => exact .inl (pl.trans_le (by simpa using wl.1))
    | succ n =>
      obtain ⟨c, q⟩ := exists_abv_smul_eq_one_of_pow_mem cv sL one_ne_zero (pow_mem (mg n) 1) (g0 n)
      have := ki.le td _ q.le
      rw [← q, fieldAction_smul, ← smul_sub, abv_smul_eq_norm_mul cv, abv_smul_eq_norm_mul cv] at this
      refine .inr ⟨r0, ?_⟩
      rw [Function.iterate_succ_apply', div_sub_one (g0 n), map_div₀, div_lt_one (v.pos (g0 n))]
      exact lt_of_mul_lt_mul_left this (norm_nonneg _))
  have mf : Y₀ ^ p ∈ fx (Qb p) T.af O' := by simpa using (kummerRoot_pow_mem_and_fixed_by_ker z (O := O') k0).1
  obtain ⟨G, mG, eG, mT, cG⟩ := it mf (by simp [Y1]) n
  obtain ⟨mT', cD⟩ := cl_th sL (fm inf_le_left mω) vω mG mT cG
  have fq (n : ℕ) : (fun c => D c / m)^[n] (p * D yE / yE / m) ∈ fx (Qb p) T.af U.toSubgroup ∧ HasSameResidue v ((fun c => D c / ω)^[n] (D (Y₀ ^ p) / ω / Y₀ ^ p) ^ p ^ (C + a)) ((fun c => D c / m)^[n] (p * D yE / yE / m)) := by
    have k {b c : T.KK} (h : HasSameResidue v ((b / D X) ^ p ^ (C + a)) (c / D x)) : HasSameResidue v ((b / ω) ^ p ^ (C + a)) (c / m) := by
      have := h.mul na (cω.inv na (by simp [vm, dx]))
      rwa [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, div_div_div_cancel_right₀ sO.2.2.2.1, div_div_div_cancel_right₀ D0] at this
    induction n with
    | zero =>
      have h := abv_logDeriv_kummerRoot_sub_lead_lt na cv z sL lν k0 (lt sO.2.2.2.1 one_ne_zero)
      rw [pow_one, ← div_lt_one X0, ← map_div₀, sub_div, mul_div_cancel_right₀ _ sO.2.2.2.1] at h
      have c : HasSameResidue v (ν ^ p ^ (C + a)) (p * D yE / yE / D x) := ⟨by rwa [map_div₀, div_le_one (v.pos D0)], cν⟩
      refine ⟨div_mem mE (fm le_top mm), ?_⟩
      rw [Function.iterate_zero_apply, div_right_comm, derivation_pow_eq_mul_logDeriv k0.1, mul_div_cancel_left₀ _ (pow_ne_zero _ k0.1)]
      exact k ((HasSameResidue.pow na ⟨(pow_le_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 (v.map_pow ν _ ▸ c.le na), h⟩ _).tr na c)
    | succ n i =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h := (sx _ iU).2.2.2.2 _ i.1
      exact ⟨div_mem h.1 (fm le_top mm), k ⟨by rw [map_div₀, div_le_iff₀ (v.pos D0)]; exact h.2.trans (mul_le_mul_of_nonneg_right i.2.1 (v.nonneg _)), fr _ i.1 _ (it mf (by simp [Y1]) n).choose_spec.2.2.1 i.2.1 i.2.2⟩⟩
  obtain ⟨-, cR⟩ := fq (n + 1)
  replace o2 := o2 (n + 1) jp
  rw [Function.iterate_succ_apply'] at cR
  generalize (fun c => D c / m)^[n + 1] _ = R at cR o2
  replace cR := (cD.pow na _).tr na cR
  have vG : v (D G / ω) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 (v.map_pow _ _ ▸ cR.one na (by simpa [vx] using (cl_w dk.1).2 o2))
  have e1 := (M n).1 (Z ^ p) ((fun y => T.af d y / y)^[1] Y₀)
  rw [(M n).2.1, ← Function.iterate_add_apply] at e1
  rw [(M _).2.1] at eG
  have Y0 := (Kq_iterate_af_div z cO' q0 (n + 1)).1
  replace mg := mg n
  replace g0 := g0 n
  generalize (fun y => T.af d y / y)^[n + 1] Y₀ = y at e1 eG Y0
  generalize (fun y => T.af d y / y)^[n] (Z ^ p / _) = g at e1 mg g0 dg
  generalize (fun y => T.af d y / y)^[n] Z = Zn at e1 qz
  obtain ⟨Z', hZ⟩ : ∃ Z', Z' = Zn / Ze := ⟨_, rfl⟩
  rw [← hZ] at qz
  have e2 : Ze ^ p = y * (g / Z' ^ p) := by have := left_ne_zero_of_mul (div_eq_mul_inv Zn Ze ▸ hZ ▸ qz.1); rw [e1, hZ, div_pow]; field_simp
  have r1 : ‖ζ a - 1‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) wl.2 n.succ_ne_zero
  have y1 : v (y ^ p - 1) ≤ ‖ζ a - 1‖ ^ (n + 1) := by rw [eG, add_sub_cancel_left, abv_smul_eq_norm_mul cv, norm_pow]; exact mul_le_of_le_one_right (by positivity) (cG.le na)
  have y2 : HasSameResidue v (y ^ p) 1 := ⟨v.map_one.le, y1.trans_lt r1⟩
  have y3 : p * D y / y = (ζ a - 1) ^ (n + 1) • (D G / ω * (ω / D X) * (y ^ p)⁻¹ * D X) := by
    have := derivation_pow_eq_mul_logDeriv (D := D) Y0 p
    rw [← inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ Y0), congrArg D eG, map_add, D.map_one_eq_zero, zero_add, D.map_smul] at this
    rw [← this, div_mul_div_cancel₀ (v.pos_iff.1 (vω ▸ X0)), mul_right_comm, div_mul_cancel₀ _ sO.2.2.2.1, mul_smul_comm, mul_comm]
  have cA : HasSameResidue v (D G / ω * (ω / D X) * (y ^ p)⁻¹) (D G / ω * (ω / D X)) := by simpa only [inv_one, mul_one] using (HasSameResidue.rf (by rw [v.map_mul, vG]; simp [vω, X0.ne'])).mul na (y2.inv na v.map_one)
  have vA := cA.one na (by rw [v.map_mul, vG]; simp [vω, X0.ne'])
  have y4 : v (p * D y / y) = ‖ζ a - 1‖ ^ (n + 1) * v (D X) := by rw [y3, abv_smul_eq_norm_mul cv, norm_pow, v.map_mul _ (D X), vA, one_mul]
  have s2 := (luO.2.2.1 (O' ⊓ m2S T Z') (inf_le_left.trans inf_le_left)).2 fun g k => ⟨⟨k.2, iU k.1⟩, (af_eq_self_iff_pow_dvd_of_Kq z qz k.2).2 (by
    rw [show t g = 1 from ki.ge k.1, show (clD d.1)^[n] w 1 = 0 from n.rec (w1 1 (one_mem _)) fun n _ => by simp [Function.iterate_succ_apply', clD]]; exact dvd_zero _)⟩
  have mZ : Z' ∈ fx (Qb p) T.af (O' ⊓ m2S T Z').toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun _ k => k.2
  obtain ⟨h, mh, h0, f1, f2, f3⟩ := exists_unit_root_same_logDeriv_leadingTerm na cv s2 Y.odd z1 pz sO (fun _ => fm (inf_le_left.trans inf_le_left)) (div_mem (fm inf_le_left mg) (pow_mem mZ p)) (div_ne_zero g0 (pow_ne_zero _ qz.1))
    (by rw [← e2, ← pow_mul, ← sq]; exact (kummerRoot_pow_mem_and_fixed_by_ker z (O := O) ke).1) r0 r1 y1 y4
  rw [← e2] at f1 f2 f3
  have kf : Km T ζ e 1 (Ze ^ p / h) := ⟨div_ne_zero (pow_ne_zero _ ke.1) h0, fun g => by rw [map_div₀, (kummerRoot_pow_prime_of_succ z qe).2 g g.2, (tower_mem_fixedField_iff T _ _).1 mh _ g.2, ew, smul_div_assoc]⟩
  have v5 := (f3.eq na).trans y4
  refine ⟨_, _, kf, f1, f2, rfl, ?_, vX ▸ v5, ?_⟩
  · have pp : v p ^ 2 * v (D X) < ‖ζ a - 1‖ ^ (n + 1) * v (D X) := mul_lt_mul_of_pos_right ((pow_lt_self_of_lt_one₀ p0 p1 one_lt_two).trans_le r0) X0
    have lg {b : T.KK} (b0 : b ≠ 0) : p * D (b ^ p) / b ^ p = p ^ 2 * D b / b := by rw [derivation_pow_eq_mul_logDeriv b0]; field_simp
    have L := le' _ Ze ke (by rwa [v.map_mul, v.map_pow])
    rw [← lg ke.1, e2, mul_logDeriv_mul Y0 (div_ne_zero g0 (pow_ne_zero _ qz.1)), m2_q g0 (pow_ne_zero _ qz.1), lg qz.1] at L
    rw [v5]
    exact ⟨L.1, L.2.mono fun i k b c => by
      convert K.absoluteValue_sub_lt_of_lt₂ na (et_alt na (k b c) (K.absoluteValue_sub_lt_of_lt₂ na dg ((kummerBound_le s2 mZ qz.1 _).trans_lt (by rwa [v.map_mul, v.map_pow])))) (f3.trans_eq y4) using 2; ring⟩
  · have mξ := (logDeriv_kummerRoot_mem_and_abv_le z sO kf).1
    rw [pow_one] at mξ
    generalize p * D (Ze ^ p / h) / (Ze ^ p / h) = ξ at f3 mξ
    have c0 := pow_ne_zero (n + 1) w0
    obtain ⟨A, rfl⟩ : ∃ A, ξ = (ζ a - 1) ^ (n + 1) • (A * D X) := ⟨((ζ a - 1) ^ (n + 1))⁻¹ • ξ / D X, by rw [div_mul_cancel₀ _ sO.2.2.2.1, smul_inv_smul₀ c0]⟩
    rw [HasSameLeadingTerm₂, y4, y3, ← smul_sub, ← sub_mul, abv_smul_eq_norm_mul cv, norm_pow, v.map_mul, mul_lt_mul_iff_right₀ (pow_pos (norm_pos_iff.2 w0) _), mul_lt_iff_lt_one_left X0] at f3
    have c1 := HasSameResidue.tr na ⟨vA.le, f3⟩ cA
    obtain ⟨b, mb, cb⟩ := cl_no na iso (O := O) (by simpa using on ba'.1 le_top) (a := A) (by
      simpa [c0, sO.2.2.2.1] using div_mem (SMulMemClass.smul_mem ((ζ a - 1) ^ (n + 1))⁻¹ mξ) (sO.2.2.2.2 X cX.2.1).1) (c1.le na)
    exact cJ ▸ hasPowerOrderAt_smul_mul na cv dk vx dx c0 mo mb (cX.1 ▸ cb) ((c1.pow na _).tr na (mul_pow (D G / ω) _ _ ▸ cR.mul na cω)) (by rw [mul_right_comm, map_mul, o1, mul_one]; exact cJ ▸ o2)
end ProPGrothendieck.CurveTowers.W
