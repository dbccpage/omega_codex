import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part04
noncomputable section
section
set_option maxHeartbeats 800000
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
theorem fFinite_of_isWeakStalkPoint [IsLocalRing R] {x : Pt O (S.Tor N) R} (h : S.IsWeakStalkPoint x) : FFinite p R := by
  have := h.stalk.cnl
  have := h.closed
  exact Stalk.isFFinite p h.stalk.surj

variable (H : Pa.Imports) (hS : S.Large)
include H hS
section
variable [IsLocalRing R] {x : Pt O (S.Tor (n + 1)) R} (h : S.NilpotentAtWeakSeed x)
include h
theorem isWeakAdapted_of_nilpotentAtWeakSeed [IsLocalRing R'] {g : R →+* R'} (h' : S.NilpotentAtWeakSeed (x.map g)) : IsWeakAdapted Pa (.id _) (Pa.weakSeedWord x.centre) (x.map g) := by
  simpa only [pushWord_id] using isWeakAdapted_of_isWeakSeedWord (isWeakSeedWord_push (x := x.map g) (isWeakSeedWord_weakSeedWord H hS.polar h.1) par_id (by rw [Pt.pull_id]; exact h'.1)
    (by rw [Pt.pull_id]; exact x.centre_map_le g))

end
end ArtinAllFields.CyclicPatchedModules.Sd
end

section
namespace ArtinAllFields.Common
open IsLocalRing ArtinSoluble CA Iwasawa Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O A R C : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [CommRing C] [IsLocalRing A] [IsLocalRing R] [IsLocalRing C] {D : Ends E O}
theorem nearWk {x : Pt O (S.Tor N) R} (h : S.IsWeakStalkPoint x) : S.NearWeakSeed x := have := h.stalk.cnl; .of_complete h.seed

section
variable [IsArtinianRing C] {x : Pt O (S.Tor N) R} (h : S.NearWeakSeed x) (q : R →+* C) [IsLocalHom q]
include h
theorem nil_weakMap : S.NilpotentAtWeakSeed (x.map q) := by
  have s : S.IsWeakSeedPoint (x.map q).centre := x.centre_map q ▸ h.seed
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := C)
  refine ⟨s, k, Ideal.le_comap_of_map_le ?_⟩
  rw [Ideal.map_pow]
  exact (Ideal.pow_right_mono ((Ideal.map_le_of_le_comap s.eis_le).trans (maximalIdeal_le_jacobson ⊥)) k).trans hk.le

theorem nearWeakSeed_map : S.NearWeakSeed (x.map q) := .of_nilpotent (nil_weakMap h q).seed (nil_weakMap h q).nil.choose_spec

end
variable (D) in
abbrev WeakSheet (x : Pt O (S.Tor N) R) (X : Ideal R) : Prop := IsSheet (D.weakHatIdealZero D.e₀ x) (⨆ e, D.weakHatIdealZero e x) ((S.bdry O N).map x) X

theorem exists_bdry_pow_mul_hat_le_weak (P : D.WeakAtLevel S N) {x : Pt O (S.Tor N) R} (h : S.IsWeakStalkPoint x) :
    ∃ k : ℕ, (S.bdry O N).map x ^ k * ⨆ e, D.weakHatIdealZero e x ≤ D.weakHatIdealZero D.e₀ x :=
  have := h.stalk.cnl
  agree_iSup fun e => (P.agree e D.e₀ x h).imp fun k hk => by
    rw [Ends.weakHatIdealZero, Ideal.mul_sup]
    exact sup_le_sup hk (Ideal.mul_le_inf.trans inf_le_right)

theorem map_hat_eq_of_nearWeakSeed_artinian [IsNoetherianRing R] [IsArtinianRing C] (P : D.WeakAtLevel S N) {x : Pt O (S.Tor N) R} (h : S.NearWeakSeed x) (e) (q : R →+* C)
    [IsLocalHom q] : (D.weakLinkIdeal e x).map q = D.T e (x.map q) := by
  rw [← P.hat_map e h (nearWeakSeed_map h q), P.hat_eq e (nil_weakMap h q)]

theorem weakSheet_rank_one (P : D.PartOneWeakLinkStatement) (hS : S.Large) {x : Pt O (S.Tor 1) R} (hx : S.IsWeakStalkPoint x) : WeakSheet D x (D.weakHatIdealZero D.e₀ x) := by
  obtain ⟨A, _, _, y, g, h⟩ := exists_weakLowering hx
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have := h.down.closed
  have e : D.weakLinkIdeal D.e₀ x = (S.GlobalCharacterIdeal O (Fin.last 0)).map x := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by
    rw [map_hat_eq_of_nearWeakSeed_artinian (P.atLevel hS 0) (nearWk hx), (P.one hS _ (nil_weakMap (nearWk hx) q)).1, Sheet.map_pt]; rfl
  have reg : IsRegularLocalRing (R ⧸ D.weakHatIdealZero D.e₀ x) := by
    obtain ⟨V, sm, hV⟩ := h.smooth (BaseChange₃.hypU_of_full hS.toFull)
    rw [Ends.weakHatIdealZero, e, ← hV]
    refine sm.regular ?_
    rw [(Ideal.map_eq_bot_iff_le_ker y).2 (show tors O _ ≤ _ from y.augIdeal_le_ker.2 fun a _ => by rw [Subsingleton.elim a 1, map_one])]
    have := FFinite.of_completeNoetherianLocal p A
    let f : MvPolynomial Empty ℤ ≃+* MonoidAlgebra ℤ (S.Tor 0) := (MvPolynomial.isEmptyRingEquiv ℤ Empty).trans (MonoidAlgebra.uniqueRingEquiv _).symm
    have k := PEtale.comp (isPatch h.down.stalk.etale) (.of_bijective (f := f.toRingHom) f.bijective)
    rw [← Sheet.ev_eq (RingHom.comp _ _)] at k
    have := Sheet.IsCoord.regular ⟨k⟩ (prime_mem_maximalIdeal_of_weakSeed h.down.seed)
    exact .of_ringEquiv (RingEquiv.quotientBot A).symm
  refine ⟨le_rfl, reg, exists_bdry_pow_mul_hat_le_weak (P.atLevel hS 0) hx, ?_, fun a ha _ => ha⟩
  rw [bdry, Finset.filter_eq_empty_iff.2 (by decide), Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top, top_le_iff]
  exact (isPrime_of_regular reg).ne_top

variable {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R} {Y : Ideal A}
theorem WeakLowering.step (h : WeakLowering x y g) (hU : S.HasSplitArtinAndInjectiveUnits) (hN : 0 < N) (P₀ : D.WeakAtLevel S N) (P : D.WeakAtLevel S (N + 1)) (H : WeakSheet D y Y) {t : R}
    (t1 : t ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x) (t2 : (S.GlobalCharacterIdeal O (Fin.last N)).map x ≤ D.weakHatIdealZero D.e₀ x ⊔ Ideal.span {t}) :
    ∃ X, WeakSheet D x X ∧ ∃ V, Smooth g V ∧ X ≤ V ⊔ Y.map g := by
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  obtain ⟨V, sm, hV⟩ := h.smooth hU
  have hV : ∀ I : Ideal A, (tors O _).map y ≤ I → V ⊔ I.map g = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ I.map g := fun I le => by
    rw [← hV, sup_assoc, sup_of_le_right (Ideal.map_mono (f := g) le)]
  have ht : ∀ {I : Ideal R}, D.weakHatIdealZero D.e₀ x ≤ I → I ⊔ Ideal.span {t} = I ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x := fun le =>
    le_antisymm (sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).2 t1) _) (sup_le le_sup_left (t2.trans (sup_le_sup_right le _)))
  have cut : ∀ {e μ}, D.InductionStepAtWeakSeed e x μ →
      D.weakHatIdealZero e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x = V ⊔ Ideal.span {S.endLValue (e N) μ} ⊔ (D.weakHatIdealZero e y).map g := fun {e μ} s => by
    rw [Ends.weakHatIdealZero, sup_right_comm, s.cut, h.eq, P₀.hat_map e (nearWk h.down) (h.eq ▸ (nearWk h.up).trunc), Ends.weakHatIdealZero, Ideal.map_sup,
      sup_comm _ (((tors O _).map y).map g), sup_sup_sup_comm V, ‹V ⊔ _ = _›]
    ac_rfl
  have hK : ∀ {e μ}, D.InductionStepAtWeakSeed e x μ → V ⊔ Ideal.span {S.endLValue (e N) μ} ⊔ (D.weakHatIdealZero e y).map g ≤ (⨆ e, D.weakHatIdealZero e x) ⊔ Ideal.span {t} := fun s => by
    rw [← cut s, ht (le_iSup (D.weakHatIdealZero · x) _)]
    exact sup_le_sup_right (le_iSup (D.weakHatIdealZero · x) _) _
  obtain ⟨μ, hμ⟩ := P₀.step D.e₀ x h.up
  have s : D.InductionStepAtWeakSeed D.e₀ x μ := by simpa using hμ (D.e₀ N)
  obtain ⟨c, hc⟩ := s.reduce
  have pair : IsPair (V ⊔ (maximalIdeal A).map g) (S.endLValue (D.e₀ N) μ) (S.int μ F.dε) := by
    rw [hV _ (torsion_map_le_maximalIdeal_of_weakSeed h.down.seed), endL_eq_aug_add]
    exact (h.isPair hU hN c.isUnit (Ideal.map_mono h.eis_le hc)).1.add_mul _
  obtain ⟨s2, -⟩ := (sm.cut pair.mem fun h => (pair.indep 1 0 (by simpa using h)).1 isUnit_one).1.cut pair.mem' fun h => by
    rw [sup_right_comm V, sup_right_comm, mem_sup_span] at h
    obtain ⟨r, hr⟩ := h
    exact (pair.indep (-r) 1 (by convert hr using 1; ring)).2 isUnit_one
  refine (IsSheet.step H sm pair (q := F.q) ((ht le_rfl).trans (cut s)) ?_ s.cm ?_ ?_ ?_ (exists_bdry_pow_mul_hat_le_weak P h.up) ?_).imp fun X k =>
    ⟨k.1, _, s2, le_sup_left.trans_eq (k.2.2.trans (by rw [Ideal.span_insert]; ac_rfl))⟩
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
    rw [map_sub, ← Pt.coe_chr_map, P.central _ ((P.on_iff _ (nearWk h.up) (nil_weakMap (nearWk h.up) q)).2 hq) a ha]
    simp

end ArtinAllFields.Common
end
