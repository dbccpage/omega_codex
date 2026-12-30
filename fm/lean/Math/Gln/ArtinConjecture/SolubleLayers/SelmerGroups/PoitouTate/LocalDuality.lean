import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.HomomorphismsFromLimitFields
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {p : ℕ} [Fact p.Prime] {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {K : LimitField p} {w : Place p} {ρ : 𝔾 p → M →+ M} {R : Idx p → GQ → M →+ M} {c : 𝔾 p → 𝔾 p → M} {C : Idx p → GQ → GQ → M}

theorem of_eventually_approximationUltrafilter {P : Prop} (p : ℕ) (h : ∀ᶠ _ in (ApproximationUltrafilter p : Filter (Idx p)), P) : P := eventually_const.1 h

theorem ev_inv (t : IsTorsionKilledByPow p M) (z : Z2 (tw (epsL p) M) (w.D ⊓ K) c) (a : ApproximatesTwoCochain (fun i => (pl w i).D ⊓ fld K i) c C) :
    ∀ᶠ i in ApproximationUltrafilter p, numberFieldLocalInvariant p (fld K.toSubgroup i) (pl w i) M (C i) = limitLocalInvariant K w M c := by
  have z₀ := (tr_z2 (sub_loc K w) app_tw z.1.app).1 z
  have := t.finite_closure z.1.finite
  obtain ⟨x, hx⟩ : ∃ x : AddSubgroup.closure (Set.range fun x : 𝔾 p × 𝔾 p => c x.1 x.2),
      ∀ᶠ i in ApproximationUltrafilter p, numberFieldLocalInvariant p (fld K.toSubgroup i) (pl w i) M (fun x y => c (sec i x) (sec i y)) = x :=
    Ultrafilter.eventually_exists_iff.1 <| z₀.mono fun i z =>
      ⟨⟨_, (localDuality_numberField K.toSubgroup w i).mem t z _ fun a b => AddSubgroup.subset_closure ⟨(sec i a, sec i b), rfl⟩⟩, rfl⟩
  have := Classical.epsilon_spec (p := fun x : M =>
    ∀ᶠ i in ApproximationUltrafilter p, numberFieldLocalInvariant p (fld K.toSubgroup i) (pl w i) M (fun x y => c (sec i x) (sec i y)) = x) ⟨x, hx⟩
  filter_upwards [this, z₀, (tr_z2 (sub_loc K w) app_tw a).1 z, a.2] with i h z₀ z a
  exact ((localDuality_numberField K.toSubgroup w i).congr t z z₀ a.2).trans h

attribute [local irreducible] ApproximationUltrafilter sec fld pl numberFieldLocalInvariant limitLocalInvariant

theorem tr_bd2 (m : IsMod ρ (w.D ⊓ K) p) (r : ApproximatesOneCochain (fun i => (pl w i).D ⊓ fld K i) ρ R)
    (a : ApproximatesTwoCochain (fun i => (pl w i).D ⊓ fld K i) c C) :
    IsContinuousCoboundary2 ρ (w.D ⊓ K) c ↔ ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCoboundary2 (R i) ((pl w i).D ⊓ fld K i) (C i) := by
  refine ⟨ev_bd2 (sub_loc K w) r a, fun h => ?_⟩
  obtain ⟨F, h⟩ := h.choice
  obtain ⟨f, b⟩ := (bdd_local K w).up (F := F) m r a (h.mono fun _ h => ⟨h.1, fun _ _ _ h => h.elim, h.2⟩)
  exact ⟨f, b.1, (tr_eq2 (sub_loc K w) a (b.d1 r)).2 (h.mono fun _ h => h.2)⟩

theorem isMod_tw [Finite M] (t : IsTorsionKilledByPow p M) (H : Subgroup (𝔾 p)) : IsMod (tw (epsL p) M) H p :=
  ⟨‹_›, t, isContinuousCochain1_twist, fun m => by simpa [tw] using pmul_one t m, fun a _ b _ m => by simpa [tw] using pmul_mul t _ _ m⟩

theorem exists_unr (K : LimitField p) (w : Place p) (n : ℕ) : ∃ χ : 𝔾 p → ZMod (p ^ n), Z1 (triv _ _) (w.D ⊓ K) χ ∧
    (∀ j ∈ w.I, j ∈ K → χ j = 0) ∧ ∀ φ, w.IsFrob K φ → ∀ k : ℕ, χ (φ ^ k) = k := by
  obtain ⟨f, h1, h2⟩ := w.exists_unramChar K
  let g := fun x => PadicInt.toZModPow n (f x).toAdd
  have gm : ∀ x y, g (x * y) = g x + g y := by simp [g]
  obtain ⟨s, o, e⟩ := isOpen_induced_iff.1
    (((Qb.isLocallyConstant_toZModPow n).comp_continuous (continuous_toAdd.comp f.continuous)).isOpen_fiber 0)
  have e' : ∀ x : ↥(w.D ⊓ K), ↑x ∈ s ↔ g x = 0 := Set.ext_iff.1 e
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o ((e' 1).2 (by simp [g]))
  obtain ⟨r, rf, rH, re⟩ := exists_rep (w.D ⊓ K) N
  obtain ⟨χ, sm, hχ⟩ : ∃ χ : 𝔾 p → ZMod (p ^ n), IsContinuousCochain1 χ ∧ ∀ x : ↥(w.D ⊓ K), χ x = g x :=
    ⟨fun a => g ⟨r a, rH a⟩, ⟨N, rightInvariantOneCochain_of_quotient fun _ _ e => by simp only [rf.eq e]⟩, fun x => by
      have := gm x (x⁻¹ * ⟨r x, rH x⟩)
      rwa [mul_inv_cancel_left, (e' (x⁻¹ * ⟨r x, rH x⟩)).1 (hN (QuotientGroup.eq.1 (re x x.2).symm)), add_zero] at this⟩
  refine ⟨χ, ⟨sm, fun a ha b hb => ?_⟩, fun j hj hK => ?_, fun φ hφ k => ?_⟩
  · have := gm ⟨a, ha⟩ ⟨b, hb⟩
    simp only [← hχ] at this; exact this
  · exact (hχ ⟨j, w.I_le_D hj, hK⟩).trans (by simp only [g]; rw [h1 _ hj]; simp)
  · obtain ⟨x, rfl⟩ : ∃ x : ↥(w.D ⊓ K), (x : 𝔾 p) = φ := ⟨⟨φ, hφ.mem_D, hφ.mem⟩, rfl⟩
    rw [← Subgroup.coe_pow, hχ]; simp [g, h2 _ hφ]

theorem ev_degree (K : LimitField p) (w : Place p) (n : ℕ) : ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, p ^ n ∣ N.toSubgroup.relIndex (w.D ⊓ K) := by
  obtain ⟨χ, z, h1, h2⟩ := exists_unr K w n
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  filter_upwards [z.1.ev] with N h
  have := h 1 _ (N.toSubgroup.pow_relIndex_mem (K := w.D ⊓ K) ⟨hφ.mem_D, hφ.mem⟩)
  rwa [one_mul, h2 φ hφ, h1 1 (one_mem _) (one_mem _), ZMod.natCast_eq_zero_iff] at this

theorem up2 (m : IsMod ρ (w.D ⊓ K) p) (r : ApproximatesOneCochain (fun i => (pl w i).D ⊓ fld K i) ρ R)
    (z : ∀ᶠ i in ApproximationUltrafilter p, Z2 (R i) ((pl w i).D ⊓ fld K i) (C i)) : ∃ c C', ApproximatesTwoCochain (fun i => (pl w i).D ⊓ fld K i) c C' ∧
      ∀ᶠ i in ApproximationUltrafilter p, Z2 (R i) ((pl w i).D ⊓ fld K i) (C' i) ∧ IsContinuousCoboundary2 (R i) ((pl w i).D ⊓ fld K i) (C i - C' i) := by
  have := m.1
  obtain ⟨n, hn⟩ := m.2
  obtain ⟨N₀, l₀, t1, t2⟩ := ((ev_le K).and ((r.triv m.act.one).and
    ((app_tw (U := fun _ => ⊤)).triv (isMod_tw m.2 ⊤).act.one))).exists
  obtain ⟨N, ⟨N', l', k⟩, l, d, hd⟩ := ((bdd_local K w M m.2).and_eventually
    ((eventually_le_atBot N₀).and (ev_degree N₀.toOpenSubgroup w n))).exists
  have : ∀ᶠ i in ApproximationUltrafilter p, ∃ e, (Z2 (R i) ((pl w i).D ⊓ fld K i) e ∧ IsContinuousCoboundary2 (R i) ((pl w i).D ⊓ fld K i) (C i - e)) ∧
      IsRightInvariantTwoCochainOn ((pl w i).D ⊓ fld K i) ↑((pl w i).D ⊓ fld K i ⊓ fld N'.toSubgroup i) e := by
    filter_upwards [z, t1, t2, k, (sub_loc N₀.toOpenSubgroup w).relIndex N.toOpenSubgroup, ev_isMod (sub_loc K w) r m]
      with i z t1 t2 k e m
    have a := fld_mono l₀ i
    have b := fld_mono (K := N.toSubgroup) (L := N₀.toSubgroup) l i
    have z₀ : Z2 (tw (ratCyclotomicCharacter p) M) ((pl w i).D ⊓ fld N₀.toSubgroup i) (C i) := (z.mono (inf_le_inf_left _ a)).map (.id M)
      fun g hg x => (t1 g ⟨⟨hg.1, a hg.2⟩, hg.2⟩ x).trans (t2 g ⟨trivial, hg.2⟩ x).symm
    obtain ⟨u, s, hu⟩ := ((localDuality_numberField N.toSubgroup w i).eq_zero m.2 (z₀.mono (inf_le_inf_left _ b))).1 <| by
      rw [(sys p).res (isOpen_fld _ i) b _ m.2 z₀, e, hd, mul_smul, hn]
    obtain ⟨β, sβ, -, h⟩ := Kills.two (N := approxOpenNormalSubgroup N i) k m (fun g hg => t1 g ⟨hg.1, b hg.2⟩) (fun _ _ h => h) z
      (fun _ _ _ _ _ h => h.1.elim) s (fun _ _ _ h => h.1.elim) fun x hx y hy => by
        rw [hu x ⟨hx.1.1, hx.2⟩ y ⟨hy.1.1, hy.2⟩, d1, t2 x ⟨trivial, b hx.2⟩]
    exact ⟨_, ⟨z.sub (z2_d1 m.sm m.act sβ), β, sβ, fun _ _ _ _ => by rw [sub_sub_cancel]⟩,
      fun x hx y hy j hj => h x hx y hy j ⟨⟨hj.1, fld_mono l' i hj.2⟩, hj.2⟩⟩
  obtain ⟨C', h⟩ := this.choice
  obtain ⟨c, a⟩ := exists_approximatesTwoCochain (U := fun i => (pl w i).D ⊓ fld K i) (C := C') N' <| h.mono fun i h => ⟨h.1.1.1, h.2⟩
  exact ⟨c, C', a, h.mono fun _ h => h.1⟩

theorem limitLocalInvariant_map (t : IsTorsionKilledByPow p M) (t' : IsTorsionKilledByPow p A) (f : M →+ A) (z : Z2 (tw (epsL p) M) (w.D ⊓ K) c) :
    limitLocalInvariant K w A (fun a b => f (c a b)) = f (limitLocalInvariant K w M c) := of_eventually_approximationUltrafilter p <| by
  filter_upwards [ev_inv t z z.1.app, ev_inv t' (z.map f fun _ _ => map_pmul t t' f _) (z.1.app.comp f),
    (tr_z2 (sub_loc K w) app_tw z.1.app).1 z] with i a b z
  rw [← a, ← b, (localDuality_numberField K.toSubgroup w i).map t t' f z]

theorem isInvL (K : LimitField p) (w : Place p) : IsInv (epsL p) (w.D ⊓ K) (limitLocalInvariant K w) where
  map t t' f _ z := limitLocalInvariant_map t t' f z
  eq_zero {A} _ t c z := by
    constructor
    · intro h
      obtain ⟨S, _, c, rfl⟩ : ∃ S : AddSubgroup A, Finite S ∧ ∃ e : 𝔾 p → 𝔾 p → S, c = fun a b => S.subtype (e a b) :=
        ⟨_, t.finite_closure z.1.finite, fun a b => ⟨c a b, AddSubgroup.subset_closure ⟨(a, b), rfl⟩⟩, rfl⟩
      have e : ∀ g x, S.subtype (tw (epsL p) S g x) = tw (epsL p) A g (S.subtype x) := fun _ => map_pmul (t.sub S) t _ _
      have z : Z2 (tw (epsL p) S) (w.D ⊓ K) c := ⟨z.1.imp fun N h => rightInvariantTwoCochain_of_quotient fun _ _ _ _ a b => Subtype.ext (h.eq a b),
        fun a ha b hb g hg => S.subtype_injective (by simpa only [d2, map_add, map_sub, map_zero, e] using z.2 a ha b hb g hg)⟩
      rw [limitLocalInvariant_map (t.sub S) t _ z] at h
      refine IsContinuousCoboundary2.map ((tr_bd2 (isMod_tw (t.sub S) _) app_tw z.1.app).2 ?_) _ fun g _ => e g
      filter_upwards [ev_inv (t.sub S) z z.1.app, (tr_z2 (sub_loc K w) app_tw z.1.app).1 z] with i a z
      exact ((localDuality_numberField K.toSubgroup w i).eq_zero (t.sub S) z).1 (a.trans (Subtype.ext h))
    · refine fun h => of_eventually_approximationUltrafilter p ?_
      filter_upwards [ev_inv t z z.1.app, (tr_z2 (sub_loc K w) app_tw z.1.app).1 z, ev_bd2 (sub_loc K w) app_tw z.1.app h] with i a z b
      exact a.symm.trans (((localDuality_numberField K.toSubgroup w i).eq_zero t z).2 b)
  surj {A} _ t x := by
    obtain ⟨S, _, x, rfl⟩ : ∃ S : AddSubgroup A, Finite S ∧ ∃ e : S, x = S.subtype e :=
      ⟨_, t.finite_closure (Set.finite_singleton x), ⟨x, AddSubgroup.subset_closure rfl⟩, rfl⟩
    choose C z e using fun i => (localDuality_numberField K.toSubgroup w i).surj (t.sub S) x
    obtain ⟨c, C', a, h⟩ := up2 (isMod_tw (t.sub S) (w.D ⊓ K)) app_tw (.of_forall z)
    have zc := (tr_z2 (sub_loc K w) app_tw a).2 (h.mono fun _ h => h.1)
    refine ⟨_, zc.map S.subtype fun _ _ => map_pmul (t.sub S) t _ _, of_eventually_approximationUltrafilter p ?_⟩
    filter_upwards [h, ev_inv (t.sub S) zc a] with i h a
    rw [limitLocalInvariant_map (t.sub S) t _ zc, ← a, ← (localDuality_numberField K.toSubgroup w i).eq_of_bd (t.sub S) (z i) h.1 h.2, e]

theorem localDuality_limitField (K : LimitField p) (w : Place p) : LocalDuality (epsL p) (w.D ⊓ K) (limitLocalInvariant K w) where
  toIsInv := isInvL K w
  one {M M' A} _ _ _ ρ ρ' B d h z h0 := by
    have s := sub_loc K w
    have : ∀ᶠ i in ApproximationUltrafilter p, ∀ h', Z1 (fun x => ρ' (sec i x)) ((pl w i).D ⊓ fld K i) h' →
        numberFieldLocalInvariant p (fld K.toSubgroup i) (pl w i) A (cupOneOne B (fun x => h (sec i x)) h') = 0 := by
      refine los fun F => Ultrafilter.eventually_imp.2 fun z' => ?_
      obtain ⟨f, a⟩ := (bdd_local K w).up_z1 s d.2 d.2.sm.app z' (.of_forall fun _ _ h => h.elim)
      have zf := (tr_z1 s d.2.sm.app a).2 z'
      exact (ev_inv d.tors (z.cup zf d.equiv) (z.1.app.cup a B)).mono fun _ e => e.trans (h0 f zf)
    refine (oneCoboundary_iff_eventually s d.1.sm.app z.1.app).2 ?_
    filter_upwards [this, ev_isDual s d.1.sm.app d.2.sm.app d, (tr_z1 s d.1.sm.app z.1.app).1 z] with i h d z
    exact (localDuality_numberField K.toSubgroup w i).one d z h
  two {M M' A} _ _ _ ρ ρ' B d c z h0 := by
    have s := sub_loc K w
    have := d.2.1
    refine (tr_bd2 d.1 d.1.sm.app z.1.app).2 ?_
    filter_upwards [(Set.toFinite (H0 ρ' (w.D ⊓ K))).eventually_all.2 fun y hy => ev_inv d.tors (d.z2 hy z) (d.z2 hy z).1.app,
      ev_isDual s d.1.sm.app d.2.sm.app d, (tr_z2 s d.1.sm.app z.1.app).1 z, ev_H0 s d.2.sm.app] with i h d z e
    exact (localDuality_numberField K.toSubgroup w i).two d z fun y hy => (h y (e.le hy)).trans (h0 y (e.le hy))
  zero {M M' A} _ _ _ ρ ρ' B d y hy h0 := by
    have s := sub_loc K w
    have : ∀ᶠ i in ApproximationUltrafilter p, ∀ c, Z2 (fun x => ρ (sec i x)) ((pl w i).D ⊓ fld K i) c →
        numberFieldLocalInvariant p (fld K.toSubgroup i) (pl w i) A (fun a b => B (c a b) y) = 0 := by
      refine los fun C => Ultrafilter.eventually_imp.2 fun z => ?_
      obtain ⟨c, C', a, h⟩ := up2 d.1 d.1.sm.app z
      have zc := (tr_z2 s d.1.sm.app a).2 (h.mono fun _ h => h.1)
      filter_upwards [z, h, ev_inv d.tors (d.z2 hy zc) (a.comp (B · y)), ev_isDual s d.1.sm.app d.2.sm.app d,
        ev_H0 s d.2.sm.app] with i z h a d e
      rw [← h0 c zc, ← a]
      exact (localDuality_numberField K.toSubgroup w i).eq_of_bd d.tors (d.z2 (e.ge hy) z) (d.z2 (e.ge hy) h.1)
        ((h.2.map _ (d.equiv_inv (e.ge hy))).congr fun _ _ _ _ => by simp)
    refine of_eventually_approximationUltrafilter p ?_
    filter_upwards [this, ev_isDual s d.1.sm.app d.2.sm.app d, ev_H0 s d.2.sm.app] with i h d e
    exact (localDuality_numberField K.toSubgroup w i).zero d y (e.ge hy) h

theorem limitLocalInvariant_res {L : LimitField p} (l : L.toSubgroup ≤ K.toSubgroup) (t : IsTorsionKilledByPow p M) (z : Z2 (tw (epsL p) M) (w.D ⊓ K) c) :
    limitLocalInvariant L w M c = L.toSubgroup.relIndex (w.D ⊓ K) • limitLocalInvariant K w M c := of_eventually_approximationUltrafilter p <| by
  filter_upwards [ev_inv t z z.1.app, ev_inv t (z.mono (inf_le_inf_left _ l)) z.1.app,
    (tr_z2 (sub_loc K w) app_tw z.1.app).1 z, (sub_loc K w).relIndex L] with i a b z e
  rw [← a, ← b, ← e, (sys p).res (isOpen_fld _ i) (fld_mono l i) _ t z]

theorem limitLocalInvariant_tame (hw : w ∉ pPlaces p) {n : ℕ} {χ : 𝔾 p → ZMod (p ^ n)} (z : Z1 (triv _ _) w.D χ) (u : ∀ j ∈ w.I, χ j = 0)
    (f : ∀ φ, w.IsFrobQ φ → χ φ = 1) :
    Z2 (tw (epsL p) _) (w.D ⊓ (⊤ : LimitField p)) (fun a b => PadicInt.toZModPow n (w.tame a) * χ b) ∧
      limitLocalInvariant (⊤ : LimitField p) w _ (fun a b => PadicInt.toZModPow n (w.tame a) * χ b) = 1 := by
  have s : IsContinuousCochain1 fun a => PadicInt.toZModPow n (w.tame a) :=
    isContinuousCochain1_of_isLocallyConstant ((Qb.isLocallyConstant_toZModPow n).comp_continuous w.continuous_tame)
  have zc : Z2 (tw (epsL p) _) (w.D ⊓ (⊤ : LimitField p)) (fun a b => PadicInt.toZModPow n (w.tame a) * χ b) :=
    ⟨s.fst.comp₂ z.1.snd (· * ·), fun a _ b hb g hg => by
      simp only [d2, tw, pmul_zmod, z.2 b hb.1 g hg.1, w.tame_mul, map_add, map_mul, AddMonoidHom.id_apply,
        show epsL p a = eps p a from rfl]
      ring⟩
  refine ⟨zc, of_eventually_approximationUltrafilter p ?_⟩
  have k := ev_sec s (F := fun m x => PadicInt.toZModPow n (Qb.kummer p (Quot.out w.char m) x)) fun x => by
    obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
    rw [Place.tame_smul, Place.tame_ofSeq, Place.char_smul]
    filter_upwards [Germ.coe_eq.1 ((Quot.out_eq _).trans (Place.char_ofSeq (p := p) v)),
      eventually_apply_ultralimit (Qb.isLocallyConstant_toZModPow n) fun m => Qb.kummer p (v m).char (x m)] with m a b
    exact (congrArg (fun l => PadicInt.toZModPow n (Qb.kummer p l (x m))) a).trans b
  obtain ⟨N, hN⟩ := z.1
  filter_upwards [ev_inv (.zmod n) zc zc.1.app, k, eventually_char_pl_eq w, eventually_char_pl_eq_iff_mem_pPlaces w, (tr_z1 (sub_D w) (IsContinuousCochain1.const _).app z.1.app).1 z,
    (tr_all (U := fun _ => ⊤) (sub_I w) (fun _ _ _ => trivial) z.1.app (· = 0)).1 u, ev_frob w N]
    with i a k c c' z u ⟨φ, x, h1, h2, r⟩
  have := (sys p).tame _ (mt c'.1 hw) n _ z u x h2
  simp only [c, k, ← hN.eq r.2, f φ h1] at this
  rw [← a, ← this, OpenSubgroup.toSubgroup_top, fld_top]

theorem limitLocalInvariant_of_isDeep {q : Marked p} (hq : q.IsDeep K) (hu : q.w.I ≤ K) (t : IsTorsionKilledByPow p M) (z : Z2 (tw (epsL p) M) (q.w.D ⊓ K) c) :
    pmul (q.w.tame q.τ) (limitLocalInvariant K q.w M c) = c q.τ q.φ - c q.φ q.τ := by
  have I := isInvL K q.w
  have ⟨n, hn⟩ := t
  have hτ : q.τ ∈ q.w.D ⊓ K := ⟨q.w.I_le_D hq.isTau.1.1, hq.isTau.1.2⟩
  have hφ : q.φ ∈ q.w.D ⊓ K := ⟨hq.isFrob.mem_D, hq.isFrob.mem⟩
  have f0 : (q.w.resDeg K : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (q.w.resDeg_pos K).ne'
  obtain ⟨k, hk⟩ : ∃ k, (q.w.resDeg K : ℤ_[p]) ∣ (p : ℤ_[p]) ^ k :=
    ⟨_, (dvd_of_eq (PadicInt.unitCoeff_spec f0)).trans (Units.mul_left_dvd.2 dvd_rfl)⟩
  obtain ⟨e, ze, he⟩ := I.surj (.zmod (k + n)) 1
  obtain ⟨u, hu'⟩ := ZMod.natCast_zmod_surjective (e q.τ q.φ - e q.φ q.τ)
  have key : ∀ (A : Type) [AddCommGroup A], (∀ a : A, p ^ (k + n) • a = 0) → ∀ c, Z2 (tw (epsL p) A) (q.w.D ⊓ K) c →
      c q.τ q.φ - c q.φ q.τ = u • limitLocalInvariant K q.w A c := fun A _ h c z => by
    have t : IsTorsionKilledByPow p A := ⟨_, h⟩
    obtain ⟨f, hf⟩ : ∃ f : ZMod (p ^ (k + n)) →+ A, f 1 = - limitLocalInvariant K q.w A c :=
      ⟨ZMod.lift _ ⟨zmultiplesHom A (- limitLocalInvariant K q.w A c), (natCast_zsmul _ _).trans (h _)⟩, by
        rw [← Int.cast_one, ZMod.lift_coe]; exact one_zsmul _⟩
    have z' : Z2 (tw (epsL p) A) _ _ := ze.map f fun _ _ => map_pmul (.zmod _) t f _
    obtain ⟨b, -, hb⟩ := (I.eq_zero t (z.add z')).1 (by rw [I.add t z z', I.map (.zmod _) t f ze, he, hf, add_neg_cancel])
    have tr : ∀ g ∈ q.w.D ⊓ K, ∀ a, tw (epsL p) A g a = a := fun g hg a => by
      rw [tw, show epsL p g = 1 from hq.deep.2 hg]; exact pmul_one t a
    have h1 := hb _ hτ _ hφ; have h2 := hb _ hφ _ hτ
    have h3 := congrArg f hu'
    rw [← nsmul_one, map_nsmul, hf, map_sub, smul_neg] at h3
    simp only [Pi.add_apply, d1, tr _ hτ, tr _ hφ, (hq.deep.commute hτ hφ).eq] at h1 h2
    linear_combination (norm := abel) h1 - h2 + h3
  rw [key M (fun a => by rw [pow_add, mul_smul, hn, smul_zero]) c z]
  refine pmul_eq_of_cast hn ?_ _
  obtain ⟨χ, zχ, h1, h2⟩ := exists_unr ⊤ q.w (k + n)
  obtain ⟨zc, hc⟩ := limitLocalInvariant_tame hq.moving.not_mem_pPlaces (zχ.mono fun _ h => ⟨h, trivial⟩) (fun j h => h1 j h trivial)
    fun φ h => by simpa using h2 φ (Place.isFrob_top.2 h) 1
  have := key _ (fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) _ (zc.mono fun _ h => ⟨h.1, trivial⟩)
  have hf : K.toSubgroup.relIndex (q.w.D ⊓ (⊤ : LimitField p)) = q.w.resDeg K := by
    rw [Place.resDeg, sup_of_le_left (le_inf q.w.I_le_D hu), Subgroup.inf_relIndex_left, OpenSubgroup.toSubgroup_top, inf_top_eq]
  have hχ : χ q.φ = q.w.resDeg K := by
    obtain ⟨φ, a, b⟩ := hq.isFrob.2
    have a := Place.isFrob_top.2 a
    simpa [h1 _ b trivial, h2 φ a] using zχ.2 (φ ^ q.w.resDeg K) ⟨pow_mem a.mem_D _, trivial⟩ _ ⟨q.w.I_le_D b, trivial⟩
  rw [limitLocalInvariant_res (K := ⊤) le_top (.zmod _) zc, hc, hf, hχ, h1 _ hq.isTau.1.1 trivial] at this
  have ker : ∀ (m : ℕ) (x : ℤ_[p]), PadicInt.toZModPow m x = 0 ↔ (p : ℤ_[p]) ^ m ∣ x := fun m x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow n), ← map_sub, ker, ← mul_dvd_mul_iff_left f0]
  refine (mul_dvd_mul_right hk _).trans ?_
  rw [← pow_add, ← ker]
  simp only [map_mul, map_sub, map_natCast, nsmul_eq_mul] at this ⊢
  linear_combination this

end ArtinSoluble.PoitouTate₃
