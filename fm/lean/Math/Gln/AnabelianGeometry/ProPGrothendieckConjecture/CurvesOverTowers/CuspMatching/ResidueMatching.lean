import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A D : CurveWithCusps X} {A' D' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {V W : X.ValuationRings} {V' W' : X'.ValuationRings} {H G : Subgroup X.Au} {e : X.Au → ℤ_[p]}
theorem open_geometric_group_self (A : CurveWithCusps X) : A.IsCoveringGroup A.J := ⟨le_rfl, (go_geo A).2, fun _ _ _ _ m _ => m⟩
theorem open_inf_of_open (a : A.IsCoveringGroup H) (b : A.IsCoveringGroup G) : A.IsCoveringGroup (H ⊓ G) := ⟨inf_le_left.trans a.1, a.2.1.elim fun S c => b.2.1.elim fun T d => ⟨S ∪ T, c.1.union d.1, fun s m => ⟨c.2 s (Fx_le_Fx_of_subset (by grind) m), d.2 s (Fx_le_Fx_of_subset (by grind) m)⟩⟩,
  fun V v c s m r => ⟨a.2.2 V v c s m r, b.2.2 V v c s m r⟩⟩
theorem Op_comap_conj_of_Nm {g} (m : A.NormalisesGroupAndCusps g) (a : A.IsCoveringGroup H) : A.IsCoveringGroup (H.comap (MulAut.conj g).toMonoidHom) := ⟨fun s o => (m.1 s).1 (a.1 o), a.2.1.elim fun S c => ⟨g.symm '' S, c.1.image _, fun s o => c.2 _ (mem_Fx_iff_forall_apply_eq.2 fun x i =>
    g.eq_symm_apply.1 (mem_Fx_iff_forall_apply_eq.1 o _ (i.imp (Set.mem_image_of_mem _) fun ⟨y, r⟩ => ⟨_, (c_res_eq_apply_c g⁻¹ y).trans (congrArg _ r)⟩)))⟩,
  fun V v c s o r => a.2.2 (g • V) (Pl_smul_valuationSubring v g) (mt (m.2 V).1 c) _ ((m.1 s).2 o) (by simp [mul_smul, r])⟩
theorem exists_mem_J_forall_Op (P : Subgroup X.Au → X.Au → Prop) (a : ∀ H, D.IsCoveringGroup H → ∃ s ∈ D.J, P H s) (b : ∀ H G s, D.IsCoveringGroup H → H ≤ G → P H s → P G s) (c : ∀ H s, D.IsCoveringGroup H → ¬ P H s → PadicSimpsonCocycles.AutomorphismCondition X fun a => ¬ P H (a * s)) : ∃ s ∈ D.J, ∀ H, D.IsCoveringGroup H → P H s := by
  obtain ⟨L, -, -, _, j⟩ := exists_intermediateField_trdeg_one_range_eq_J D
  have := compactSpace_Ge L
  have : Nonempty {H // D.IsCoveringGroup H} := ⟨⟨_, open_geometric_group_self D⟩⟩
  have cl : ∀ H : {H // D.IsCoveringGroup H}, IsClosed {u | P H (restrictScalarsToAutOnGe L u)} := fun H => ⟨isOpen_iff_mem_nhds.2 fun u o => by
    obtain ⟨S, f, k⟩ := c H _ H.2 o
    exact mem_of_superset (((isOpen_comap_restrictScalarsToAutOnGe (L := L) ⟨S, f, fun _ => id⟩).preimage (continuous_mul_const u⁻¹)).mem_nhds (by simp)) fun v r => by simpa using k _ r⟩
  obtain ⟨u, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun H : {H // D.IsCoveringGroup H} => {u | P H (restrictScalarsToAutOnGe L u)}) (fun H G => ⟨⟨_, open_inf_of_open H.2 G.2⟩, fun u => b _ _ _ (open_inf_of_open H.2 G.2) inf_le_left, fun u => b _ _ _ (open_inf_of_open H.2 G.2) inf_le_right⟩)
    (fun H => (a H H.2).elim fun s o => (j.ge o.1).elim fun u r => ⟨u, show P H (restrictScalarsToAutOnGe L u) from r ▸ o.2⟩) (fun H => (cl H).isCompact) cl
  exact ⟨_, j.le ⟨u, rfl⟩, fun H o => Set.mem_iInter.1 h ⟨H, o⟩⟩
theorem exists_mem_kernel_smul_eq_of_forall_open (h : ∀ H, A.IsCoveringGroup H → ∃ s ∈ H, s • W = V) : ∃ s ∈ A.K, s • W = V :=
  (exists_mem_J_forall_Op (D := A) (fun H s => s ∈ H ∧ s • W = V) (fun H o => (h H o).imp fun _ a => ⟨o.1 a.1, a⟩) (fun _ _ _ _ l a => ⟨l a.1, a.2⟩) fun H s o a => (not_and_or.1 a).elim
    (fun a => o.2.1.imp fun _ c => ⟨c.1, fun u m b => a ((mul_mem_cancel_left (c.2 u m)).1 b.1)⟩) fun a => (not_forall.1 (mt smul_valuationSubring_eq_iff₂.2 a)).elim fun x b =>
      ⟨{s x}, Set.finite_singleton _, fun u m c => b (mem_Fx_iff_forall_apply_eq.1 m _ (.inl rfl) ▸ smul_valuationSubring_eq_iff₂.1 c.2 x)⟩).imp fun _ a => ⟨Subgroup.mem_sInf.2 fun H o => (a.2 H o).1, (a.2 _ (open_geometric_group_self A)).2⟩
def cuH (A : CurveWithCusps X) (H : Subgroup X.Au) (e : X.Au → ℤ_[p]) : Prop := A.IsCoveringGroup H ∧ (∀ s ∈ H, ∀ t ∈ H, e (s * t) = e s + e t) ∧ ∀ U ∈ 𝓝 (0 : ℤ_[p]), ∃ G, A.IsCoveringGroup G ∧ ∀ s ∈ G, e s ∈ U
def vanishesOnStabilizer (H : Subgroup X.Au) (V : X.ValuationRings) (e : X.Au → ℤ_[p]) : Prop := ∀ s ∈ H, s • V = V → e s = 0
variable (A A' R) in
def residuesMatchAtLevel (V : X.ValuationRings) (V' : X'.ValuationRings) (H' : Subgroup X'.Au) : Prop := ∀ H e e', cuH A H e → cuH A' H' e' → (∀ g ∈ R, (g.1 ∈ H ↔ g.2 ∈ H') ∧ (g.1 ∈ H → e g.1 = e' g.2)) → (vanishesOnStabilizer H V e ↔ vanishesOnStabilizer H' V' e')
theorem class_comap_conj_of_normalizes {g} (m : A.NormalisesGroupAndCusps g) (h : cuH A H e) : cuH A (H.comap (MulAut.conj g).toMonoidHom) (e ∘ MulAut.conj g) :=
  ⟨Op_comap_conj_of_Nm m h.1, fun s a t b => (congrArg e (map_mul _ s t)).trans (h.2.1 _ a _ b), fun U u => (h.2.2 U u).elim fun _ a => ⟨_, Op_comap_conj_of_Nm m a.1, fun _ b => a.2 _ b⟩⟩
theorem vanishesOnStabilizer_comap_conj_iff (g) : vanishesOnStabilizer (H.comap (MulAut.conj g).toMonoidHom) V (e ∘ MulAut.conj g) ↔ vanishesOnStabilizer H (g • V) e := by
  rw [vanishesOnStabilizer, vanishesOnStabilizer, (MulAut.conj g).surjective.forall (p := fun s => s ∈ H → _)]; simp [mul_smul]
theorem vanishesOnStabilizer_smul (h : cuH A H e) {a} (m : a ∈ H) (z : vanishesOnStabilizer H V e) : vanishesOnStabilizer H (a • V) e := fun s b r => by
  have c := mul_mem (mul_mem (inv_mem m) b) m
  have := h.2.1 a m _ c
  rw [z _ c (by simp [mul_smul, r]), show a * (a⁻¹ * s * a) = s * a by group, h.2.1 s b a m] at this
  simpa using this
theorem residuesMatchAtLevel_smul (w : A.IsClosedIsomorphismGraph₂ A' n R) {g} (m : g ∈ R) (h : ∀ H', residuesMatchAtLevel A A' R V V' H') (H') : residuesMatchAtLevel A A' R (g.1 • V) (g.2 • V') H' := fun H e e' a b c => by
  rw [← vanishesOnStabilizer_comap_conj_iff, ← vanishesOnStabilizer_comap_conj_iff]
  exact h _ _ _ _ (class_comap_conj_of_normalizes (w.1.nm g m).1 a) (class_comap_conj_of_normalizes (w.2.1.nm _ (mem_map_prodComm_iff.2 m)).1 b) fun k o => c (g * k * g⁻¹) (mul_mem (mul_mem m o) (inv_mem m))
variable (lv : LevelsRanksParameters) (p2 : p ≠ 2)
include lv p2
theorem vanishesOnStabilizer_iff_of_open_le (h : cuH A H e) (o : A.IsCoveringGroup G) (l : G ≤ H) : vanishesOnStabilizer G V e ↔ vanishesOnStabilizer H V e := ⟨fun z s m r => by
  obtain ⟨D, d, rfl⟩ := (lv p X p2 A).1 G o
  obtain ⟨k, k0, -, a⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ((lv p X p2 A).2.1 D d).2.2.2.1 (h.1.1 m)
  have : ∀ i : ℕ, e (s ^ (i + 1)) = (i + 1 : ℕ) * e s := fun i => by
    induction i with
    | zero => simp
    | succ i q => rw [pow_succ, h.2.1 _ (pow_mem m _) s m, q]; push_cast; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k0
  exact (mul_eq_zero.1 ((this k).symm.trans (z _ a.1 (pow_mem (show s ∈ MulAction.stabilizer _ V from r) _)))).resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero), fun z s m => z s (l m)⟩
theorem Hz_imp_cuH_and_cuH_imp_Hz_indicator (l : A.IsCoveringWithSameCusps D) : (D.IsPadicClass p e → cuH A D.J e) ∧ (cuH A D.J e → D.IsPadicClass p (Set.indicator D.J e)) :=
  have o := ((lv p X p2 A).2.1 D l).2.2.2.2
  ⟨fun h => ⟨l.1, h.1, fun U u => (h.2.2 U u).imp fun G a => ⟨((o G).1 a.1).1, a.2⟩⟩, fun h => ⟨fun s a t b => by simp [a, b, mul_mem a b, h.2.1 s a t b], fun s a => Set.indicator_of_notMem a _,
    fun U u => (h.2.2 U u).elim fun G a => ⟨_, (o _).2 ⟨open_inf_of_open a.1 l.1, inf_le_right⟩, fun s m => by rw [Set.indicator_of_mem (show s ∈ (D.J : Set X.Au) from m.2)]; exact a.2 s m.1⟩⟩⟩
variable (sb : TransportAlongGraphCoverings) (w : A.IsClosedIsomorphismGraph₂ A' n R)
include w
omit lv p2 in
theorem le_of_graph_image_le {H' G' : Subgroup X'.Au} (l : H ≤ A.J) (a : ∀ g ∈ R, g.1 ∈ H → g.2 ∈ H') (b : ∀ g ∈ R, g.2 ∈ G' → g.1 ∈ G) (c : H' ≤ G') : H ≤ G := fun s m => (w.1.su s (l m)).elim fun _ r => b _ r (c (a _ r m))
omit lv p2 w in
theorem fst_mem_J_iff_snd_mem_J_of_Pw {R₁ k} (b : D.IsClosedIsomorphismGraph₂ D' k R₁) (f : ∀ g ∈ R, g.1 ∈ D.J ∨ g.2 ∈ D'.J → g ∈ R₁) : ∀ g ∈ R, g.1 ∈ D.J ↔ g.2 ∈ D'.J := fun g m => ⟨fun o => (mem_geometric_iff_of_mem_graph b (f g m (.inl o))).1 o, fun o => (mem_geometric_iff_of_mem_graph b (f g m (.inr o))).2 o⟩
include sb
theorem residuesMatchAtLevel_mono {G' H'} (o : A'.IsCoveringGroup G') (l : G' ≤ H') (h : residuesMatchAtLevel A A' R V V' G') : residuesMatchAtLevel A A' R V V' H' := fun H e e' a b c => by
  obtain ⟨D', d', rfl⟩ := (lv p X' p2 A').1 G' o
  obtain ⟨D, R₁, d, u, -, -, f⟩ := exists_Pw_succ_of_Le_right lv sb p2 w d'
  have j := fst_mem_J_iff_snd_mem_J_of_Pw u f
  have le := le_of_graph_image_le w d.1.1 (fun g m => (j g m).1) (fun g m => (c g m).1.2) l
  rw [← vanishesOnStabilizer_iff_of_open_le lv p2 a d.1 le, ← vanishesOnStabilizer_iff_of_open_le lv p2 b o l]
  exact h _ e e' ⟨d.1, fun s x t y => a.2.1 s (le x) t (le y), a.2.2⟩ ⟨o, fun s x t y => b.2.1 s (l x) t (l y), b.2.2⟩ fun g m => ⟨j g m, fun q => (c g m).2 (le q)⟩
theorem exists_smul_eq_right_of_residuesMatchAtLevel (eu : EulerRankExistsUnique) (d' : A'.IsCoveringWithSameCusps D') (c : D'.C4) (v : V' ∈ A'.C) (u : W' ∈ A'.C) (a : residuesMatchAtLevel A A' R V V' D'.J) (b : residuesMatchAtLevel A A' R V W' D'.J) : ∃ s ∈ D'.J, s • W' = V' := by
  obtain ⟨D, R₁, d, q, -, -, f⟩ := exists_Pw_succ_of_Le_right lv sb p2 w d'
  refine exists_mem_J_smul_eq_of_Z0_imp_Z0 eu p2 c (d'.2.ge v) (d'.2.ge u) fun e' h => ?_
  obtain ⟨e, i, k⟩ := (sb p X p2 D X' D' _ R₁ q).2.2.1 e' h
  have r := fun g m => And.intro (fst_mem_J_iff_snd_mem_J_of_Pw q f g m) fun o => k g (f g m (.inl o)) o
  exact ((b _ e e' ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d).1 i) ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d').1 h) r).symm.trans (a _ e e' ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d).1 i) ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d').1 h) r)).1
theorem exists_smul_eq_left_of_residuesMatchAtLevel (eu : EulerRankExistsUnique) (d : A.IsCoveringWithSameCusps D) (c : D.C4) (v : V ∈ A.C) (u : W ∈ A.C) (a : ∀ H', residuesMatchAtLevel A A' R V V' H') (b : ∀ H', residuesMatchAtLevel A A' R W V' H') : ∃ s ∈ D.J, s • W = V := by
  obtain ⟨D', R₁, d', q, -, -, f⟩ := exists_Pw_succ_of_Le_left lv sb p2 w d
  refine exists_mem_J_smul_eq_of_Z0_imp_Z0 eu p2 c (d.2.ge v) (d.2.ge u) fun e i => ?_
  obtain ⟨e', ⟨h, k⟩, -⟩ := (sb p X p2 D X' D' _ R₁ q).2.1 _ _ e nhds_neBot.ne i fun _ => Hz_apply_eq_zero_of_mem_K i
  have r := fun g m => And.intro (fst_mem_J_iff_snd_mem_J_of_Pw q f g m) fun o => k g (f g m (.inl o)) o
  exact ((b _ _ e e' ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d).1 i) ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d').1 h) r).trans (a _ _ e e' ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d).1 i) ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d').1 h) r).symm).1
omit sb w in
theorem exists_level_four_cusps_le_open (hy : A.IsHyperbolic₂) (v : V ∈ A.C) (o : A.IsCoveringGroup H) : ∃ D, A.IsCoveringWithSameCusps D ∧ D.C4 ∧ D.J ≤ H := by
  obtain ⟨D, d, rfl⟩ := (lv p X p2 A).1 H o
  obtain ⟨-, a, -, -, b⟩ := (lv p X p2 A).2.1 D d
  exact ((lv p X p2 D).2.2.2.2 (a hy) ⟨V, d.2.ge v⟩).imp fun E c => ⟨⟨((b _).1 c.1.1).1, c.1.2.trans d.2⟩, c.2, c.1.1.1⟩
omit lv p2 sb in
theorem map_res_snd_ne_bot : R.map (X'.res.comp (.snd _ _)) ≠ ⊥ := fun z => by
  obtain ⟨⟨s, s'⟩, m, k, y, -, -, r⟩ := w.2.2.2
  have a : X'.res s' = 1 := Subgroup.mem_bot.1 (z.le ⟨_, m, rfl⟩)
  have b : X.res s = 1 := res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 a).2)
  exact r (DFunLike.congr_fun b y)
omit sb in
theorem Io_map_res_snd_of_Io_map {R₁ : Subgroup (X.Au × X'.Au)} (h : HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) {Q : Type} [Group Q] [TopologicalSpace Q] {K : HyperbolicCurves.Cu X' Q} (y : HasInfiniteOuterImage₃ K (R.map (X'.res.comp (.snd _ _)))) :
    HasInfiniteOuterImage₃ K (R₁.map (X'.res.comp (.snd _ _))) := fun T t => by
  obtain ⟨S, s1, s2⟩ := h
  obtain ⟨Z, z1, z2⟩ := nearOne_inter (Nr_exists_pair_of_res_mem_map lv p2 w (open_geometric_group_self A) (X.PointwiseFixingSubgroup S) ⟨S, s1, fun g m => ⟨1, one_mem _, by rwa [one_mul]⟩⟩) (R' := (· ∈ X'.PointwiseFixingSubgroup T)) ⟨T, t, fun _ => id⟩
  obtain ⟨κ, ⟨s', t1, t2, t3⟩, k⟩ := y Z z1
  obtain ⟨s, u1, -, a, u2, u3⟩ := (z2 s' t1).1 t2
  obtain ⟨a', u4⟩ := w.1.su a u2
  have e : X'.res (a' * s') = X'.res s' := by rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((go_geo A').1 ((mem_geometric_iff_of_mem_graph w u4).1 u2)), one_mul]
  exact ⟨κ, ⟨s', (z2 s' t1).2, ⟨(a * s, a' * s'), s2 _ u3 _ (mul_mem u4 u1), e⟩, t3⟩, k⟩
theorem exists_cusp_residuesMatchAtLevel (im : InfiniteImageCovering) (ch : CuspResiduesMatched) (v : V ∈ A.C) {H'} (o : A'.IsCoveringGroup H') : ∃ V' ∈ A'.C, residuesMatchAtLevel A A' R V V' H' := by
  have sn := Sn_map_res_snd_of_Pw w
  obtain ⟨B, b, dp⟩ := im p X' p2 A' w.2.1.hy n _ sn (map_res_snd_ne_bot w)
  obtain ⟨E', e', j⟩ := (lv p X' p2 A').1 _ (open_inf_of_open o b.1)
  obtain ⟨E, R₀, e, q₀, -, -, f₀⟩ := exists_Pw_succ_of_Le_right lv sb p2 w e'
  obtain ⟨D, d, c4, le⟩ := exists_level_four_cusps_le_open lv p2 w.1.hy v e.1
  obtain ⟨D', R₁, d', q, r1, nr, f⟩ := exists_Pw_succ_of_Le_left lv sb p2 w d
  have l : D'.J ≤ H' ⊓ B.J := fun s m => (w.2.1.su s (d'.1.1 m)).elim fun t r => j.le ((fst_mem_J_iff_snd_mem_J_of_Pw q₀ f₀ _ (mem_map_prodComm_iff.1 r)).1 (le ((fst_mem_J_iff_snd_mem_J_of_Pw q f _ (mem_map_prodComm_iff.1 r)).2 m)))
  obtain ⟨V', a, h⟩ := ch p X p2 D X' D' _ R₁ q (fun F i => by
    obtain ⟨Y, S, K, y1, y2⟩ := dp F (i.trans (l.trans inf_le_right))
    exact ⟨Y, S, K, y1, Io_map_res_snd_of_Io_map lv p2 w nr y2⟩) c4 V (d.2.ge v)
  refine ⟨V', d'.2.le a, residuesMatchAtLevel_mono lv p2 sb w d'.1 (l.trans inf_le_left) fun H x x' y y' c => ?_⟩
  obtain rfl : H = D.J := le_antisymm (le_of_graph_image_le w y.1.1 (fun g m => (c g m).1.1) (fun g m => (fst_mem_J_iff_snd_mem_J_of_Pw q f g m).2) le_rfl) (le_of_graph_image_le w d.1.1 (fun g m => (fst_mem_J_iff_snd_mem_J_of_Pw q f g m).1) (fun g m => (c g m).1.2) le_rfl)
  simpa +contextual [CurveWithCusps.Z0, vanishesOnStabilizer] using h _ _ ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d).2 y) ((Hz_imp_cuH_and_cuH_imp_Hz_indicator lv p2 d').2 y') fun g m i => by simp [i, (c g (r1 m)).1.1 i, (c g (r1 m)).2 i]
theorem exists_cusp_forall_residuesMatchAtLevel (eu : EulerRankExistsUnique) (im : InfiniteImageCovering) (ch : CuspResiduesMatched) (v : V ∈ A.C) : ∃ V' ∈ A'.C, ∀ H', residuesMatchAtLevel A A' R V V' H' := by
  obtain ⟨U, u, -⟩ := exists_cusp_residuesMatchAtLevel lv p2 sb w im ch v (open_geometric_group_self A')
  obtain ⟨D', d', c4, -⟩ := exists_level_four_cusps_le_open lv p2 w.2.1.hy u (open_geometric_group_self A')
  obtain ⟨W', a, b⟩ := exists_cusp_residuesMatchAtLevel lv p2 sb w im ch v d'.1
  have o := ((lv p X' p2 A').2.1 D' d').2.2.2.2
  obtain ⟨s, m, h⟩ := exists_mem_J_forall_Op (D := D') (fun H s => residuesMatchAtLevel A A' R V (s • W') H) (fun H i => by
      obtain ⟨V', c, d⟩ := exists_cusp_residuesMatchAtLevel lv p2 sb w im ch v ((o H).1 i).1
      exact (exists_smul_eq_right_of_residuesMatchAtLevel lv p2 sb w eu d' c4 c a (residuesMatchAtLevel_mono lv p2 sb w ((o H).1 i).1 i.1 d) b).elim fun s r => ⟨s, r.1, r.2 ▸ d⟩)
    (fun H G s i l => residuesMatchAtLevel_mono lv p2 sb w ((o H).1 i).1 l) fun H s i k => i.2.1.imp fun S c => ⟨c.1, fun t m r => k fun G x x' y y' z => (r G x x' y y' z).trans
      ⟨fun q => by simpa [mul_smul] using vanishesOnStabilizer_smul y' (inv_mem (c.2 t m)) q, fun q => mul_smul t s W' ▸ vanishesOnStabilizer_smul y' (c.2 t m) q⟩⟩
  exact ⟨_, (A'.st _ a).2 s (d'.1.1 m), fun H' H x x' y y' => residuesMatchAtLevel_mono lv p2 sb w (open_inf_of_open y'.1 d'.1) inf_le_left (h _ ((o _).2 ⟨open_inf_of_open y'.1 d'.1, inf_le_right⟩)) H x x' y y'⟩
omit p2 w in
theorem cuspsPreserved_of_infiniteImageCovering (eu : EulerRankExistsUnique) (im : InfiniteImageCovering) (ch : CuspResiduesMatched) : CuspsPreserved₂ := by
  intro p _ X p2 A X' A' n R w
  choose! f f1 f2 using fun V (v : V ∈ A.C) => exists_cusp_forall_residuesMatchAtLevel lv p2 sb w eu im ch v
  refine ⟨fun V v => ⟨f V, f1 V v, fun g m => ⟨fun ⟨k, a, b⟩ => ?_, fun ⟨k, a, b⟩ => ?_⟩⟩, fun c4 => c4.elim fun U h => ⟨f ∘ U, fun i => ⟨f1 _ (h i).1, fun j s' a b => ?_⟩⟩⟩
  · have := residuesMatchAtLevel_smul w (mul_mem ((w.1.k k).2 a) m) (f2 V v)
    simp only [Prod.fst_mul, Prod.snd_mul, b, one_mul] at this
    simpa only [CurveWithCusps.KeepsUniversalPoint, mul_smul] using exists_mem_kernel_smul_eq_of_forall_open fun H o => (exists_level_four_cusps_le_open lv p2 w.2.1.hy (f1 V v) o).elim fun D d =>
      (exists_smul_eq_right_of_residuesMatchAtLevel lv p2 sb w eu d.1 d.2.1 (f1 V v) (((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).1.2 _).2 (f1 V v)) (f2 V v _) (this _)).imp fun s r => ⟨d.2.2 r.1, r.2⟩
  · have := residuesMatchAtLevel_smul w (mul_mem (mem_map_prodComm_iff.1 ((w.2.1.k k).2 a)) m) (f2 V v)
    simp only [Prod.fst_mul, Prod.snd_mul, b, one_mul] at this
    simpa only [CurveWithCusps.KeepsUniversalPoint, mul_smul] using exists_mem_kernel_smul_eq_of_forall_open fun H o => (exists_level_four_cusps_le_open lv p2 w.1.hy v o).elim fun D d =>
      (exists_smul_eq_left_of_residuesMatchAtLevel lv p2 sb w eu d.1 d.2.1 v (((w.1.nm g m).1.2 _).2 v) (f2 V v) this).imp fun s r => ⟨d.2.2 r.1, r.2⟩
  obtain ⟨s, r⟩ := w.2.1.su s' a
  rw [mem_map_prodComm_iff] at r
  have m := (mem_geometric_iff_of_mem_graph w r).2 a
  obtain ⟨t, c, d⟩ := exists_smul_eq_left_of_residuesMatchAtLevel lv p2 sb w eu ⟨open_geometric_group_self A, rfl⟩ c4 (h j).1 ((A.st _ (h i).1).2 s m) (f2 _ (h j).1) ((show s' • f (U i) = f (U j) from b) ▸ residuesMatchAtLevel_smul w r (f2 _ (h i).1))
  exact (h i).2 j _ (mul_mem c m) ((mul_smul _ _ _).trans d)
end ProPGrothendieck.CurvesOverTowers
