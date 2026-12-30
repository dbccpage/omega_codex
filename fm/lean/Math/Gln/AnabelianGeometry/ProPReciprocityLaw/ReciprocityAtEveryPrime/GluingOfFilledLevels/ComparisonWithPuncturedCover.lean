import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Gluing
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Profinite
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCoverDefs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Cusps

open AnabelianReciprocityLaw (Extension surfaceWord)

open scoped Pointwise

variable {p : ℕ} {K k : Type} [Field K] [Field k] {X : Extension K}

namespace Comparison

variable {g n : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] {a b : Fin g → G} {c : Fin n → G}
  {a' b' : Fin g → H} {c' : Fin n → H}

theorem exists_lift (h : IsProSurfacePresentation p a b c) (h' : IsProSurfacePresentation p a' b' c') :
    ∃ f : G →ₜ* H, (∀ i, f (a i) = a' i) ∧ (∀ i, f (b i) = b' i) ∧ ∀ i, f (c i) = c' i := by
  choose f hf unique using fun N : OpenNormalSubgroup H =>
    h.2.2 _ _ _ _ (h'.1 N) (h'.surfaceWord_comp (QuotientGroup.mk' N.toSubgroup))
  obtain ⟨φ, hφ⟩ := exists_hom_of_compatible f (fun N => (hf N).1) fun {N N'} le x y hy => by
    let q := QuotientGroup.map N.toSubgroup N'.toSubgroup (.id H) le
    obtain ⟨constant, ha, hb, hc⟩ := hf N
    rw [← unique N' (q.comp (f N)) ⟨constant.comp q, congrArg (q ∘ ·) ha, congrArg (q ∘ ·) hb, congrArg (q ∘ ·) hc⟩]
    exact congrArg q hy
  exact ⟨φ, fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.1 i),
    fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.2.1 i),
    fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.2.2 i)⟩

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem apply_eq_self (h : IsProSurfacePresentation p a b c) (f : G →ₜ* G) (ha : ∀ i, f (a i) = a i)
    (hb : ∀ i, f (b i) = b i) (hc : ∀ i, f (c i) = c i) (x : G) : f x = x :=
  (isClosed_eq (map_continuous f) continuous_id).closure_subset <|
    h.dense_of_mem (H := f.toMonoidHom.eqLocus (.id G)) ha hb hc x

theorem exists_equiv (h : IsProSurfacePresentation p a b c) (h' : IsProSurfacePresentation p a' b' c') :
    ∃ e : G ≃* H, Continuous e ∧ ∀ i, e (c i) = c' i := by
  obtain ⟨f, ha, hb, hc⟩ := exists_lift h h'
  obtain ⟨f', ha', hb', hc'⟩ := exists_lift h' h
  refine ⟨⟨⟨f, f', apply_eq_self h (f'.comp f) ?_ ?_ ?_, apply_eq_self h' (f.comp f') ?_ ?_ ?_⟩, map_mul f⟩,
    f.continuous, hc⟩ <;> simp [*]

theorem eq_one_of_mem_closure [hp : Fact p.Prime] (hG : IsProPGroup p G) {x y : G} (hx : ¬IsOfFinOrder x)
    (hy : IsOfFinOrder y) (mem : y ∈ (Subgroup.zpowers x).topologicalClosure) : y = 1 := by
  refine eq_of_forall_mk_eq fun N => ?_
  obtain ⟨s, hs⟩ := hG N x
  obtain ⟨m, hm, one⟩ := hy.exists_pow_eq_one
  have ne : 1 ≠ (x ^ m) ^ p ^ s := fun e => hx (((e ▸ .one : IsOfFinOrder _).of_pow (NeZero.ne (p ^ s))).of_pow hm.ne')
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N.isOpen.inter isOpen_ne) ⟨N.one_mem, ne⟩
  obtain ⟨_, near, j, rfl⟩ := mem_closure_iff_nhds.1 mem _ ((isLocallyConstant_mk M).eventually_eq y)
  replace near : ((x ^ j : G) : G ⧸ M.toSubgroup) = y := near
  obtain ⟨t, ht⟩ := IsPGroup.iff_orderOf.1 (hG M) (x ^ m : G)
  have le : s ≤ t := le_of_not_ge fun le => (hM <| (QuotientGroup.eq_one_iff ((x ^ m) ^ p ^ s)).1 <|
    orderOf_dvd_iff_pow_eq_one.1 (ht.dvd.trans (pow_dvd_pow p le))).2 rfl
  obtain ⟨i, rfl⟩ : ((p ^ s : ℕ) : ℤ) ∣ j := (Int.natCast_dvd_natCast.2 (pow_dvd_pow p le)).trans <| by
    rw [← ht, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow, ← zpow_natCast, zpow_comm, zpow_natCast,
      QuotientGroup.mk_pow, near, ← QuotientGroup.mk_pow, one, QuotientGroup.mk_one]
  rw [← (QuotientGroup.eq (s := N.toSubgroup)).2 (hM (QuotientGroup.eq.1 near)).1, QuotientGroup.mk_zpow, zpow_mul,
    zpow_natCast, hs, one_zpow, QuotientGroup.mk_one]

theorem closure_zpowers_coe (x : X.Δ) :
    (Subgroup.zpowers x.1).topologicalClosure = (Subgroup.zpowers x).topologicalClosure.map X.Δ.subtype :=
  (ProPQuotient.map_closure_zpowers (f := X.Δ.subtype) continuous_subtype_val x).symm

theorem nonempty_puncturedCover {K' : Type} [Field K'] {X' : Extension K'} (type : HasProType p X g n)
    (type' : HasProType p X' g n) (Y : PuncturedCover p X' k) : Nonempty (PuncturedCover p X k) := by
  obtain ⟨a, b, c, h, cusps⟩ := type
  obtain ⟨a', b', c', h', cusps'⟩ := type'
  obtain ⟨e, continuous, hc⟩ := exists_equiv h h'
  simp only [closure_zpowers_coe] at cusps cusps'
  let _ := MulSemiringAction.compHom Y.E e.toMonoidHom
  have : SMulCommClass X.Δ k Y.E := ⟨fun γ => smul_comm (e γ)⟩
  have : FaithfulSMul X.Δ Y.E := ⟨fun h => e.injective (Y.faithful.1 h)⟩
  have stabilizer_eq (w : Place k Y.E) : stabilizer X'.Δ w.ring = (stabilizer X.Δ w.ring).map e.toMonoidHom :=
    (Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective _).symm
  have inj := Subgroup.map_injective (f := e.toMonoidHom) e.injective
  have bot (J : Subgroup X.Δ) := J.map_eq_bot_iff_of_injective (f := e.toMonoidHom) e.injective
  have same (J : Subgroup X.Δ) :
      J.map X.Δ.subtype ∈ X.cuspGroups ↔ (J.map e.toMonoidHom).map X'.Δ.subtype ∈ X'.cuspGroups := by
    rw [cusps, cusps']
    refine exists_congr fun i => e.toEquiv.exists_congr fun d => ?_
    rw [Subgroup.map_subtype_inj, Subgroup.map_subtype_inj, ← inj.eq_iff,
      ProPQuotient.map_closure_zpowers (f := e.toMonoidHom) continuous]
    simp [hc]
  refine ⟨Y.E, fun y => (Y.isOpen y).preimage continuous, Y.trdeg, ?_, fun I => ?_,
    fun f hf => Y.exists_root f fun w hw => hf w (by rwa [stabilizer_eq, bot] at hw)⟩
  · convert Y.fg using 1
    exact SetLike.ext fun y => (e.surjective.forall (p := (· • y = y))).symm
  by_cases le : ∃ J : Subgroup X.Δ, I = J.map X.Δ.subtype
  · obtain ⟨J, rfl⟩ := le
    simp only [same, Y.mem_cuspGroups, stabilizer_eq, Subgroup.map_subtype_inj, inj.eq_iff, ne_eq, bot,
      Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)]
  · exact iff_of_false (fun mem => let ⟨_, _, h⟩ := cusps.subset mem; le ⟨_, h⟩) fun ⟨_, _, h⟩ => le ⟨_, h.symm⟩

end Comparison

variable [Fact p.Prime]

theorem exists_puncturedCover (examples : ProfiniteExamples) (hX : IsProHyperbolic p X) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K'), Nonempty (PuncturedCover p X (AlgebraicClosure K')) := by
  obtain ⟨g, n, hgn, type⟩ := hX.type
  obtain ⟨K', _, _, X', hX', type', ⟨M⟩⟩ := exists_puncturedModel_of_type examples p hgn
  obtain ⟨Y, -⟩ := M.exists_cover hX' ⟨M.θ, M.θ_algebraMap⟩
  exact ⟨K', ‹_›, ‹_›, Comparison.nonempty_puncturedCover type type' Y⟩

theorem eq_one_of_isOfFinOrder (hX : IsProHyperbolic p X) {γ : X.Δ} (h : γ.1 ∈ X.cuspidal) (finite : IsOfFinOrder γ) :
    γ = 1 := by
  obtain ⟨I, hI, h⟩ := h
  obtain ⟨g, n, hgn, a, b, c, presentation, cusps⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := cusps.subset hI
  rw [Comparison.closure_zpowers_coe] at h
  exact Comparison.eq_one_of_mem_closure hX.isProPGroup
    (mt (isConj_iff.2 ⟨d, rfl⟩).symm.isOfFinOrder (presentation.not_isOfFinOrder hgn i)) finite
    ((Subgroup.mem_map_iff_mem X.Δ.subtype_injective).1 h)

variable [RiemannExistence] [IsAlgClosed k] [CharZero k]

theorem eventually_mem_of_commutator (Y : PuncturedCover p X k) (hX : IsProHyperbolic p X) :
    ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∀ γ : X.Δ,
      (∀ x : X.Δ, x.1 ∈ N → (γ * x * γ⁻¹ * x⁻¹).1 ∈ cuspidalPart N) → γ.1 ∈ cuspidalPart N := by
  filter_upwards [Y.eventually_exists_filling hX] with N ⟨A, g, hg, hP⟩ γ central
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨ε, hε, const, deck⟩ := ((Y.isSymmetry_deck γ).isIsoOn hX N).exists_ringEquiv hφ hφ
  have conj : ∀ x, A.conj γ x = x := A.surjective_q.forall.2 fun x => (A.conj_q γ x).trans <|
    div_eq_one.1 <| (map_div A.q _ x).symm.trans <| A.q_eq_one.2 <| by
      rw [div_eq_mul_inv]
      exact central x x.2
  refine Y.mem_of_smul_eq (U := (cuspidalPart N).subgroupOf X.Δ) (γ := γ)
    (isClosed_closure.preimage continuous_subtype_val) fun y hy => ?_
  obtain ⟨y, rfl⟩ := hφ.exists_eq hy
  exact (hε y).symm.trans (congrArg φ (Z.apply_eq_of_commute hg hP (.ofRingEquiv (f := ε) const)
    (fun x y => (deck x y).trans (congrArg (· • ε y) (conj x))) y))

theorem exists_not_commute (Y : PuncturedCover p X k) (hX : IsProHyperbolic p X) (U : OpenSubgroup X.Δ) :
    ∃ x ∈ U, ∃ y ∈ U, ¬Commute x y := by
  obtain ⟨g, n, hgn, a, b, c, presentation, -⟩ := hX.type
  obtain ⟨z, hz⟩ := presentation.exists_not_isOfFinOrder hgn
  obtain ⟨m, hm, -, mem⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite z
  have ne : 1 ≠ z ^ m := fun e => hz (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, e.symm⟩)
  obtain ⟨N, central, small⟩ := ((eventually_mem_of_commutator Y hX).and
    (eventually_geometricPart_subset (inter_mem U.mem_nhds_one (isOpen_ne.mem_nhds ne)))).exists
  by_contra! abelian
  refine (small _ (cuspidalPart_le_self (central (z ^ m) fun x hx => ?_))).2 rfl
  rw [(abelian _ mem x (small x hx).1).mul_inv_cancel, mul_inv_cancel]
  exact one_mem _

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
