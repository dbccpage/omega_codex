import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.Common
open IsLocalRing ArtinSoluble CA Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O A R C : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [CommRing C] [IsLocalRing A] [IsLocalRing R] [IsLocalRing C] {D : Ends E O}

theorem near {x : Pt O (S.Tor N) R} (h : S.IsStalkPt x) : S.Near x := have := h.stalk.cnl; .of_complete h.seed

section
variable [IsArtinianRing C] {x : Pt O (S.Tor N) R} (h : S.Near x) (q : R →+* C) [IsLocalHom q]
include h
theorem nil_map : S.Nil (x.map q) := by
  have s : S.IsSeedPt (x.map q).centre := x.centre_map q ▸ h.seed
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := C)
  refine ⟨s, k, Ideal.le_comap_of_map_le ?_⟩
  rw [Ideal.map_pow]
  exact (Ideal.pow_right_mono ((Ideal.map_le_of_le_comap s.eis_le).trans (maximalIdeal_le_jacobson ⊥)) k).trans hk.le
theorem near_map : S.Near (x.map q) := .of_nilpotent (nil_map h q).seed (nil_map h q).nil.choose_spec
end

section
variable {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R} {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰}

omit [IsLocalRing R] in
theorem fst_divTw : ((x.germ S.LevelClassGroup).pull (S.divTw S N)).fst = (x.pull (S.trunc N)).map (algebraMap R _) := by
  rw [← Pt.map_pull, ← Pt.germ_fst, Pt.fst, Pt.fst, Pt.pull_pull, Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun t => by simp [divTw])

omit [IsLocalRing R] in
theorem mulTw_divTw (i : Fin N) : (((x.germ S.LevelClassGroup).pull (S.divTw S N)).pull (mulTw le_rfl i)).zp = (ratio x i).taylor := by
  rw [ratio, ← Sheet.taylor_padicIntPoint, ← Pt.germ_pull_prod, Pt.pull_pull]
  suffices e : (S.divTw S N).comp (mulTw le_rfl i) = (S.glob i.castSucc / S.glob (Fin.last N)).prod (.id _) by rw [e]
  refine ContinuousMonoidHom.ext fun t => ?_
  have : lower (le_refl S) t = t := by rw [← S.toCl_out t]; exact Sd.lower_toCl ..
  refine Prod.ext ?_ rfl
  change S.trunc N (S.toTor S N le_rfl (S.emb i (S.sec (lower le_rfl t)))) * (S.emb _ (S.sec t))⁻¹ = (S.glob i.castSucc / S.glob (Fin.last N)) t
  simp [this, Sheet.glob_div]

theorem near_divTw (h : S.Near x) : haveI := h.pComplete; S.Near ((x.germ S.LevelClassGroup).pull (S.divTw S N)).fst ∧
    ((x.germ S.LevelClassGroup).pull (S.divTw S N)).fst.centre = (x.pull (S.trunc N)).centre := by
  have := h.pComplete
  rw [fst_divTw]
  exact ⟨h.trunc.iwasawa _, Pt.centre_map _ _⟩

theorem L_map [IsArtinianRing C] (h : S.Near x) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) (q : R →+* C) [IsLocalHom q] :
    θ.L (x.map q) = mapCoeff _ q (θ.L x) := by
  have := h.pComplete
  have := (near_map h q).pComplete
  have k := near_divTw (near_map h q)
  replace k := k.1.over ((k.2.trans ((x.pull _).centre_map q)).le.trans le)
  unfold BoundedMeasures.L
  rw [Pt.germ_map, Pt.map_pull] at k ⊢
  exact θ.val_map S _ (mapCoeff _ q) ((near_divTw h).1.over ((near_divTw h).2.le.trans le)) k

theorem Lower.katz_reduce (h : Lower x y g) (P : D.AtLevel S N) (on : D.hat D.e₀ y ≤ maximalIdeal A) (hθ : D.IsKatz θ)
    (le : (x.pull (S.trunc N)).centre ≤ 𝔰) :
    ∃ c, IsUnit c ∧ θ.L x - c * ∏ i, (ratio x i).taylor S.zeta ∈ (fibre x g).map (algebraMap R _) := by
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have := (near h.up).pComplete
  obtain ⟨c, hc⟩ := hθ.reduce S (.refl S)
  obtain ⟨n, ce⟩ := near_divTw (near h.up)
  have f := fst_divTw (x := x)
  simp only [← mulTw_divTw, BoundedMeasures.L]
  generalize (x.germ S.LevelClassGroup).pull (S.divTw S N) = z at n ce f
  refine ⟨z c, c.isUnit.map z, AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ hq => ?_⟩
  have le' := ((z.fst.centre_map q).trans ce).le.trans le
  have e : (z.map q).fst = y.map (q.comp ((algebraMap R _).comp g)) := by
    rw [Pt.fst, Pt.map_pull, ← Pt.fst, f, h.eq]; rfl
  have k : maximalIdeal A ≤ RingHom.ker (q.comp ((algebraMap R _).comp g)) := fun a ha =>
    hq (Ideal.mem_map_of_mem (algebraMap R _) (Ideal.mem_sup_right (Ideal.mem_map_of_mem g ha)))
  rw [map_sub, sub_eq_zero, map_mul, map_prod, ← θ.val_map S z q (n.over (ce.le.trans le)) ((near_map n q).over le')]
  refine hc (z.map q) ?_ le' fun i => ?_ <;> rw [e]
  · exact (P.on_iff _ (near h.down) (e ▸ nil_map n q)).2 (on.trans k)
  · exact fun a ha => k (map_globalCharacterIdeal_le_maximalIdeal h.down.seed i (Ideal.mem_map_of_mem y ha))

theorem katz_mem [IsNoetherianRing R] (hS : S.Large) (h : S.Near x) (P₀ : D.AtLevel S N) (P : D.AtLevel S (N + 1)) (hθ : D.IsKatz θ)
    (le : (x.pull (S.trunc N)).centre ≤ 𝔰) :
    S.endLValue (D.e₀ N) (θ.L x) ∈ D.hat₀ D.e₀ x ⊔ (D.hat D.e₀ (x.pull (S.trunc N)) ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x) ∧ ∀ a ∈ S.U,
      x (S.u O N a) * S.int (θ.L x) F.dε ∈ D.hat₀ D.e₀ x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x ^ 2 ∧ ∀ b ∈ S.U,
      x (S.u O N a) * S.der (θ.L x) (S.kummerClass b) - x (S.u O N b) * S.der (θ.L x) (S.kummerClass a) ∈
        D.hat₀ D.e₀ x ⊔ (Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x) * (S.GlobalCharacterIdeal O (Fin.last N)).map x := by
  have := h.pComplete
  refine ⟨?_, fun a ha => ⟨?_, fun b hb => ?_⟩⟩
  all_goals
    refine AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ hq => ?_
    have := (near_map h q).pComplete
    have h0 := sup_le_iff.1 (sup_le_iff.1 hq).1
    have on := (P.on_iff _ h (nil_map h q)).2 h0.1
    have le' := ((x.pull _).centre_map q).le.trans le
    replace hq := (sup_le_iff.1 hq).2
  · have on' := (P₀.on_iff _ h.trunc (nil_map h.trunc q)).2 (sup_le_iff.1 hq).1
    have := hθ.cut S (.refl S) hS _ on.nil (fun _ m => hq (Ideal.mem_sup_right (Ideal.mem_map_of_mem x m))) _ rfl ((x.pull (S.trunc N)).map q)
      (by rw [toTor_self, Pt.pull_id]; rfl) on' (fun w hw g _ i => by simp [S.loc_of_not_mem hw]) on' le' (.inl rfl)
    rw [on.eq_bot, eq_comm, Ideal.span_singleton_eq_bot, L_map h le] at this
    rw [← this]
    cases D.e₀ N <;> simp [endLValue, aug_mapCoeff, map_int _ isFn_dε]
  · have := hθ.ann _ on le' (fun _ m => h0.2 (Ideal.mem_map_of_mem x m)) a ha
    rw [Sheet.map_pt, ← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker q).2 hq, L_map h le] at this
    rw [map_mul, map_int _ isFn_dε]
    exact this
  · have := hθ.law _ on le' a ha b hb
    have f := fun a ha => isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (a := a) (BaseChange₃.hypU_of_full hS.toFull) ha).1
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_mul, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hq
    rw [Sheet.map_pt, hq, L_map h le] at this
    rw [map_sub, map_mul, map_mul, der, der, map_int _ (f a ha), map_int _ (f b hb)]
    exact this
end

variable (D) in
abbrev Sh (x : Pt O (S.Tor N) R) (X : Ideal R) : Prop := IsSheet (D.hat₀ D.e₀ x) (⨆ e, D.hat₀ e x) ((S.bdry O N).map x) X

theorem Sh.eq {x : Pt O (S.Tor N) R} {X Y : Ideal R} (h : Sh D x X)
    (hY : ∀ r, r ∈ Y ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O N ^ k, x b * r ∈ D.hat₀ D.e₀ x) : X = Y := Ideal.ext fun r => by
  rw [h.mem_iff, hY]
  refine exists_congr fun k => ?_
  simpa [SetLike.le_def, Ideal.map_pow] using Ideal.map_le_iff_le_comap (f := x) (I := S.bdry O N ^ k) (K := (D.hat₀ D.e₀ x).colon {r})

theorem agree (P : D.AtLevel S N) {x : Pt O (S.Tor N) R} (h : S.IsStalkPt x) :
    ∃ k : ℕ, (S.bdry O N).map x ^ k * ⨆ e, D.hat₀ e x ≤ D.hat₀ D.e₀ x :=
  have := h.stalk.cnl
  agree_iSup fun e => (P.agree e D.e₀ x h).imp fun k hk => by
    rw [Ends.hat₀, Ideal.mul_sup]
    exact sup_le_sup hk (Ideal.mul_le_inf.trans inf_le_right)

theorem map_hat_artinian [IsNoetherianRing R] [IsArtinianRing C] (P : D.AtLevel S N) {x : Pt O (S.Tor N) R} (h : S.Near x) (e) (q : R →+* C)
    [IsLocalHom q] : (D.hat e x).map q = D.T e (x.map q) := by
  rw [← P.hat_map e h (near_map h q), P.hat_eq e (nil_map h q)]

theorem sh_one (P : D.PartI) (hS : S.Large) {x : Pt O (S.Tor 1) R} (hx : S.IsStalkPt x) : Sh D x (D.hat₀ D.e₀ x) := by
  obtain ⟨A, _, _, y, g, h⟩ := exists_lower hx
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have := h.down.closed
  have e : D.hat D.e₀ x = (S.GlobalCharacterIdeal O (Fin.last 0)).map x := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by
    rw [map_hat_artinian (P.atLevel hS 0) (near hx), (P.one hS _ (nil_map (near hx) q)).1, Sheet.map_pt]; rfl
  have reg : IsRegularLocalRing (R ⧸ D.hat₀ D.e₀ x) := by
    obtain ⟨V, sm, hV⟩ := h.smooth (BaseChange₃.hypU_of_full hS.toFull)
    rw [Ends.hat₀, e, ← hV]
    refine sm.regular ?_
    rw [(Ideal.map_eq_bot_iff_le_ker y).2 (show tors O _ ≤ _ from y.augIdeal_le_ker.2 fun a _ => by rw [Subsingleton.elim a 1, map_one])]
    have := FFinite.of_completeNoetherianLocal p A
    let f : MvPolynomial Empty ℤ ≃+* MonoidAlgebra ℤ (S.Tor 0) := (MvPolynomial.isEmptyRingEquiv ℤ Empty).trans (MonoidAlgebra.uniqueRingEquiv _).symm
    have k := PEtale.comp (isPatch h.down.stalk.etale) (.of_bijective (f := f.toRingHom) f.bijective)
    rw [← Sheet.ev_eq (RingHom.comp _ _)] at k
    have := Sheet.IsCoord.regular ⟨k⟩ (p_mem h.down.seed)
    exact .of_ringEquiv (RingEquiv.quotientBot A).symm
  refine ⟨le_rfl, reg, agree (P.atLevel hS 0) hx, ?_, fun a ha _ => ha⟩
  rw [bdry, Finset.filter_eq_empty_iff.2 (by decide), Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, top_le_iff]
  exact (isPrime_of_regular reg).ne_top

omit [IsLocalRing R] in
theorem endL_eq_aug_add (b : Bool) (μ : Iwasawa R S.LevelClassGroup) : S.endLValue b μ = aug R _ μ + (if b then (F.q : R) else 0) * S.int μ F.dε := by simp [endLValue]

variable {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R} {Y : Ideal A}

theorem Lower.step (h : Lower x y g) (hU : S.HasSplitArtinAndInjectiveUnits) (hN : 0 < N) (P₀ : D.AtLevel S N) (P : D.AtLevel S (N + 1)) (H : Sh D y Y) {t : R}
    (t1 : t ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x) (t2 : (S.GlobalCharacterIdeal O (Fin.last N)).map x ≤ D.hat₀ D.e₀ x ⊔ Ideal.span {t}) :
    ∃ X, Sh D x X ∧ t ∉ X ∧ ∃ M ∈ maximalIdeal R, ∃ M' ∈ maximalIdeal R,
      X ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ Y.map g ⊔ Ideal.span {M, M'} := by
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  obtain ⟨V, sm, hV⟩ := h.smooth hU
  have hV : ∀ I : Ideal A, (tors O _).map y ≤ I → V ⊔ I.map g = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ I.map g := fun I le => by
    rw [← hV, sup_assoc, sup_of_le_right (Ideal.map_mono (f := g) le)]
  have ht : ∀ {I : Ideal R}, D.hat₀ D.e₀ x ≤ I → I ⊔ Ideal.span {t} = I ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x := fun le =>
    le_antisymm (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 t1) _) (sup_le le_sup_left (t2.trans (sup_le_sup_right le _)))
  have cut : ∀ {e μ}, D.Step e x μ →
      D.hat₀ e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x = V ⊔ Ideal.span {S.endLValue (e N) μ} ⊔ (D.hat₀ e y).map g := fun {e μ} s => by
    rw [Ends.hat₀, sup_right_comm, s.cut, h.eq, P₀.hat_map e (near h.down) (h.eq ▸ (near h.up).trunc), Ends.hat₀, Ideal.map_sup,
      sup_comm _ (((tors O _).map y).map g), sup_sup_sup_comm V, ‹V ⊔ _ = _›]
    ac_rfl
  have hK : ∀ {e μ}, D.Step e x μ → V ⊔ Ideal.span {S.endLValue (e N) μ} ⊔ (D.hat₀ e y).map g ≤ (⨆ e, D.hat₀ e x) ⊔ Ideal.span {t} := fun s => by
    rw [← cut s, ht (le_iSup (D.hat₀ · x) _)]
    exact sup_le_sup_right (le_iSup (D.hat₀ · x) _) _
  obtain ⟨μ, hμ⟩ := P₀.step D.e₀ x h.up
  have s : D.Step D.e₀ x μ := by simpa using hμ (D.e₀ N)
  obtain ⟨c, hc⟩ := s.reduce
  have pair : IsPair (V ⊔ (maximalIdeal A).map g) (S.endLValue (D.e₀ N) μ) (S.int μ F.dε) := by
    rw [hV _ (tors_le h.down.seed), endL_eq_aug_add]
    exact (h.isPair hU hN c.isUnit (Ideal.map_mono h.eis_le hc)).1.add_mul _
  refine (IsSheet.step H sm pair (q := F.q) ((ht le_rfl).trans (cut s)) ?_ s.cm ?_ ?_ ?_ (agree P h.up) ?_).imp fun X k =>
    ⟨k.1, k.2.1, _, pair.mem, _, pair.mem', by rw [← ht k.1.le, k.2.2, hV _ (le_sup_right.trans H.le)]⟩
  · rw [ht le_rfl, ← s.ann, ht Ideal.le_colon]
    refine congrArg (· ⊔ _) (Ideal.ext fun r => ?_)
    rw [Submodule.mem_colon_singleton, Submodule.mem_colon]
    refine ⟨fun k u hu => ?_, fun k => k t t1⟩
    obtain ⟨a, ha⟩ := mem_sup_span.1 (t2 hu)
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ r ha) (Ideal.mul_mem_left _ a k) using 1
    simp only [smul_eq_mul]; ring
  · obtain ⟨n, -, e⟩ := F.q_spec
    rw [e, Nat.cast_pow]
    clear e
    induction n with
    | zero => simp
    | succ n ih => exact fun r k => s.flat r (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  · rw [Ideal.map_iSup]
    refine iSup_le fun e => ?_
    obtain ⟨ν, hν⟩ := P₀.step e x h.up
    exact le_sup_right.trans (hK (e := e) (μ := ν) (by simpa using hν (e N)))
  · have := fun b => hK (hμ b) (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    simpa [endLValue] using Ideal.sub_mem _ (this true) (this false)
  · intro Q Q' _ _ le le' n _ hb
    have e : ∀ {N} (I : Ideal (S.𝔸 O N)) (x : Pt O (S.Tor N) R), I ≤ RingHom.ker (x.map (Ideal.Quotient.mk Q)) ↔ I.map x ≤ Q := fun I x => by
      rw [Pt.map, ← RingHom.comap_ker, Ideal.mk_ker, Ideal.map_le_iff_le_comap]
    rw [← Sheet.map_pt, ← h.eq]
    refine ((e _ _).1 (bdry_trunc (x := x.map (Ideal.Quotient.mk Q)) (fun a ha => ?_) (fun k => n ((e _ _).1 k t1)) ((e _ _).2 hb))).trans le'
    rw [Units.ext_iff, Pt.coe_chr_map, Units.val_one, Ideal.Quotient.mk_eq_one_iff_sub_mem]
    refine le (Ideal.mem_sup_left (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ hq => ?_))
    rw [map_sub, ← Pt.coe_chr_map, P.central _ ((P.on_iff _ (near h.up) (nil_map (near h.up) q)).2 hq) a ha]
    simp

theorem Lower.step_katz (h : Lower x y g) (hS : S.Large) (hN : 0 < N) (P₀ : D.AtLevel S N) (P : D.AtLevel S (N + 1)) (H : Sh D y Y)
    {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} (hθ : D.IsKatz θ) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) :
    ∃ X, Sh D x X ∧ X ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x =
      (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ Y.map g ⊔ Ideal.span {aug R _ (θ.L x), S.int (θ.L x) F.dε} := by
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have hU := BaseChange₃.hypU_of_full hS.toFull
  have Ym := le_maximalIdeal (isPrime_of_regular H.regular).ne_top
  obtain ⟨c, hc, e⟩ := h.katz_reduce P₀ (le_sup_left.trans (H.le.trans Ym)) hθ le
  obtain ⟨pair, η, hη, u⟩ := h.isPair hU hN hc e
  obtain ⟨a, ha, rfl⟩ := BaseChange₃.kummerClass_surjective_of_hypU hU hη
  obtain ⟨k1, k2⟩ := katz_mem hS (near h.up) P₀ P hθ le
  have t2 : (S.GlobalCharacterIdeal O (Fin.last N)).map x ≤ D.hat₀ D.e₀ x ⊔ Ideal.span {x (S.u O N a)} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) ((sup_le ((Ideal.span_singleton_le_iff_mem _).2
      (p_mem h.up.seed)) (map_globalCharacterIdeal_le_maximalIdeal h.up.seed (Fin.last N))).trans (maximalIdeal_le_jacobson _)) (Sheet.map_globalCharacterIdeal_le_iff.2 fun b hb => ?_)
    rw [sup_right_comm, ← Ideal.mul_unit_mem_iff_mem _ u, ← Sheet.apply_u]
    exact mem_sup_span.2 ⟨_, (k2 b hb).2 a ha⟩
  have t1 : x (S.u O N a) ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x := Sheet.apply_u x a ▸ Sheet.map_globalCharacterIdeal_le_iff.1 le_rfl a ha
  obtain ⟨X, sh, n, M, m, M', m', e⟩ := h.step hU hN P₀ P H t1 t2
  replace k2 := (k2 a ha).1
  generalize x (S.u O N a) = t at *
  have h2 : S.int (θ.L x) F.dε ∈ X ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x := by
    have : (S.GlobalCharacterIdeal O (Fin.last N)).map x ^ 2 ≤ X ⊔ Ideal.span {t * t} := by
      rw [sq, Ideal.mul_le]
      intro u hu v hv
      obtain ⟨r, hr⟩ := mem_sup_span.1 (t2 hu)
      obtain ⟨s, hs⟩ := mem_sup_span.1 (t2 hv)
      exact mem_sup_span.2 ⟨r * s, by convert X.add_mem (X.mul_mem_left v (sh.le hr)) (X.mul_mem_left (t * r) (sh.le hs)) using 1; ring⟩
    obtain ⟨r, hr⟩ := mem_sup_span.1 (sup_le (le_sup_of_le_left sh.le) this k2)
    rw [mul_assoc, ← mul_sub] at hr
    exact Submodule.mem_sup.2 ⟨_, ((isPrime_of_regular sh.regular).mem_or_mem hr).resolve_left n, _, Ideal.mul_mem_right r _ t1, by ring⟩
  have h1 : aug R _ (θ.L x) ∈ X ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x := by
    rw [endL_eq_aug_add, h.eq, P₀.hat_map _ (near h.down) (h.eq ▸ (near h.up).trunc)] at k1
    refine (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ h2)).1 (sup_le (le_sup_of_le_left sh.le) (sup_le ?_ le_sup_right) k1)
    rw [e]
    exact le_sup_of_le_left (le_sup_of_le_right (Ideal.map_mono (le_sup_left.trans H.le)))
  exact ⟨X, sh, e.trans (pair.sup_eq (sup_le_sup_left (Ideal.map_mono Ym) _) m m' (e ▸ h1) (e ▸ h2))⟩

theorem exists_sh (P : D.PartI) (hS : S.Large) (hx : S.IsStalkPt x) : ∃ X, Sh D x X := by
  induction N generalizing R with
  | zero => exact ⟨_, sh_one P hS hx⟩
  | succ n ih =>
    obtain ⟨A, _, _, y, g, h⟩ := exists_lower hx
    obtain ⟨Y, H⟩ := ih h.down
    obtain ⟨θ, hθ⟩ := (P.atLevel hS n).exists_katz _ (near hx).trunc.seed
    exact (h.step_katz hS n.succ_pos (P.atLevel hS _) (P.atLevel hS _) H hθ le_rfl).imp fun _ k => k.1

end ArtinAllFields.Common
