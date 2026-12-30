import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cs_nbhd {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (U : Set H0)
    (hU : IsOpen U) (h1 : (1 : H0) ∈ U) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → σ ∈ U := by
  have hV : IsOpen (Subtype.val '' U) := hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h1, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen', fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := hH hσ
    exact τ.2
  · obtain ⟨τ, hτ, h⟩ := hH hσ
    rwa [← Subtype.ext h]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem cs_e_mem (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (u a : ℤ_[p]) :
    e (Multiplicative.ofAdd (a * u)) ∈ Cyc (e (Multiplicative.ofAdd u)) := by
  have hcl : IsClosed {a : ℤ_[p] | e (Multiplicative.ofAdd (a * u)) ∈ Cyc (e (Multiplicative.ofAdd u))} :=
    (Subgroup.isClosed_topologicalClosure _).preimage
      (he.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))
  refine PadicInt.denseRange_natCast.induction_on a hcl fun m => ?_
  rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  exact (Cyc _).pow_mem (grp_self _) m

theorem cs_lin {W : Subgroup F} (hW : IsClosed (W : Set F)) {l : F → ℤ_[p]} (hl : IsHom p W l)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p]) (ha : e (Multiplicative.ofAdd a) ∈ W)
    (u : ℤ_[p]) : e (Multiplicative.ofAdd (u * a)) ∈ W ∧
      l (e (Multiplicative.ofAdd (u * a))) = u * l (e (Multiplicative.ofAdd a)) := by
  have hm : ∀ b, e (Multiplicative.ofAdd (b * a)) ∈ W := fun b =>
    AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ hW ha (cs_e_mem p e he a b)
  refine ⟨hm u, ?_⟩
  have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_lin p (fun b => l (e (Multiplicative.ofAdd (b * a))))
    (hl.1.comp_continuous (he.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))) hm)
    (fun b b' => by rw [add_mul, ofAdd_add, map_mul, hl.2 _ (hm b) _ (hm b')]) u
  simpa using this

theorem cs_conj {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {s y : F} (hs : s ∈ W) (hy : y ∈ W) :
    l (s * y * s⁻¹) = l y := by
  have h1 := hl.2 (s * y * s⁻¹) (W.mul_mem (W.mul_mem hs hy) (W.inv_mem hs)) s hs
  rw [inv_mul_cancel_right, hl.2 s hs y hy] at h1
  linear_combination -h1

theorem cs_keeps {N V : Subgroup F} (hNV : N ≤ V) (T : MulAut F) (h : ∀ z, z⁻¹ * T z ∈ N) (u : F) :
    T u ∈ V ↔ u ∈ V := by
  have h1 := hNV (h u)
  constructor
  · intro h2
    have := V.mul_mem h2 (V.inv_mem h1)
    rwa [show T u * (u⁻¹ * T u)⁻¹ = u by group] at this
  · intro h2
    have := V.mul_mem h2 h1
    rwa [mul_inv_cancel_left] at this

theorem cs_loc (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) {c0 : F}
    (hc0 : e (Multiplicative.ofAdd 1) ∈ Cyc c0)
    (hK : ∀ s a, e (Multiplicative.ofAdd 1) = s * e (Multiplicative.ofAdd a) * s⁻¹ → s ∈ Cyc c0)
    (N : Subgroup F) (hN : N.Normal) (hNo : IsOpen (N : Set F)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
      (∀ z, z⁻¹ * ρ σ z ∈ N) ∧ ∀ t u, ρ σ (e (Multiplicative.ofAdd 1)) = t * e (Multiplicative.ofAdd u) * t⁻¹ →
        ∃ s ∈ N, ρ σ (e (Multiplicative.ofAdd 1)) = s * e (Multiplicative.ofAdd u) * s⁻¹ := by
  obtain ⟨U0, hU0o, hU01, hU0⟩ := grp_loc_triv p ρ hA N hNo
  have hKo : IsOpen ((N ⊔ Cyc c0 : Subgroup F) : Set F) := Subgroup.isOpen_mono le_sup_left hNo
  let Z : Set (H0 × (F × ℤ_[p])) :=
    {q | ρ q.1 (e (Multiplicative.ofAdd 1)) = q.2.1 * e (Multiplicative.ofAdd q.2.2) * q.2.1⁻¹} ∩
      {q | q.2.1 ∉ (N ⊔ Cyc c0)}
  have hZc : IsClosed Z := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) ?_
    · exact hA.comp (continuous_fst.prodMk continuous_const)
    · exact (continuous_snd.fst.mul (he.comp (continuous_ofAdd.comp continuous_snd.snd))).mul
        continuous_snd.fst.inv
    · exact hKo.isClosed_compl.preimage continuous_snd.fst
  obtain ⟨H, hHo, hH, hHU⟩ := cs_nbhd p hH0 (U0 ∩ (Prod.fst '' Z)ᶜ)
    (hU0o.inter (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl) ⟨hU01, by
      rintro ⟨⟨σ, s, a⟩, ⟨hq1, hq2⟩, h1⟩
      have h1' : σ = 1 := h1
      subst h1'
      have hq : ρ 1 (e (Multiplicative.ofAdd 1)) = s * e (Multiplicative.ofAdd a) * s⁻¹ := hq1
      rw [map_one, MulAut.one_apply] at hq
      exact hq2 (Subgroup.mem_sup_right (hK s a hq))⟩
  refine ⟨H, hHo, hH, fun σ hσ => ⟨hU0 σ (hHU σ hσ).1, fun t u ht => ?_⟩⟩
  have htK : t ∈ ((N ⊔ Cyc c0 : Subgroup F) : Set F) := by
    by_contra hn
    exact (hHU σ hσ).2 ⟨(σ, t, u), ⟨ht, hn⟩, rfl⟩
  rw [Subgroup.normal_mul] at htK
  obtain ⟨m, hm, y, hy, rfl⟩ := htK
  refine ⟨m, hm, ?_⟩
  rw [ht, mul_inv_rev, mul_assoc m y, grp_cyc_comm (x := c0) hy (grp_le_of_mem hc0 (padicInt_hom_mem_cyc p e he _))]
  group

theorem mem_cyc_of_conj_mem_cyc_of_maxCyc {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {c0 s z : F} (hm : MaxCyc c0) (hz : z ≠ 1) (h1 : z ∈ Cyc c0) (h2 : s * z * s⁻¹ ∈ Cyc c0) :
    s ∈ Cyc c0 := by
  by_contra hn
  have h3 := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.2.2.1 F g a b hP hS c0 s hm hn
  have h4 : s * z * s⁻¹ ∈ Cyc (s * c0 * s⁻¹) :=
    grp_map_mem (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h1
  have h5 : s * z * s⁻¹ ∈ Cyc c0 ⊓ Cyc (s * c0 * s⁻¹) := ⟨h2, h4⟩
  rw [h3, Subgroup.mem_bot] at h5
  apply hz
  have : z = s⁻¹ * (s * z * s⁻¹) * s := by group
  rw [this, h5]; group

theorem cs_norm {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) {c0 : F} (hm : MaxCyc c0)
    (h1 : e (Multiplicative.ofAdd 1) ≠ 1) (hc0 : e (Multiplicative.ofAdd 1) ∈ Cyc c0) (s : F) (a' : ℤ_[p])
    (h : e (Multiplicative.ofAdd 1) = s * e (Multiplicative.ofAdd a') * s⁻¹) : s ∈ Cyc c0 := by
  refine mem_cyc_of_conj_mem_cyc_of_maxCyc p hP hS hm (z := e (Multiplicative.ofAdd a')) (fun h0 => h1 ?_)
    (grp_le_of_mem hc0 (padicInt_hom_mem_cyc p e he _)) (h ▸ hc0)
  rw [h, h0]; group

theorem cs_core (V : Subgroup F) (hV : IsOpen (V : Set F)) : IsOpen (V.normalCore : Set F) := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
end

theorem stableClassMemClosed_holds : StableClassMemClosed p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hM c _ ⟨H, hHo, hH, hk⟩ V hV hcV
  have hP : ProP p F := hM.1.2.2.1
  by_cases hc1 : c = 1
  · obtain ⟨H', h1, h2, h3, -⟩ := hM.1.2.2.2.2.2 V hV
    exact ⟨H', h1, h2, h3, fun σ _ => ⟨1, fun l _ => by rw [hc1, map_one, one_mul]⟩⟩
  obtain ⟨c0, hc0, hm⟩ := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.1 F g a b hP hM.2.1 c hc1
  obtain ⟨e, he, rfl, -⟩ := exists_padicInt_hom_range_cyc p hP c
  obtain ⟨H', h1, h2, h3⟩ := cs_loc p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he hc0
    (cs_norm p hP hM.2.1 e he hm hc1 hc0) V.normalCore V.normalCore_normal (cs_core V hV)
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => cs_keeps V.normalCore_le _ (h3 σ hσ.2).1, fun σ hσ => ?_⟩
  obtain ⟨t, ht⟩ := hk σ hσ.1
  obtain ⟨u, hu⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.cyc_range p e he t _ (ht ▸ grp_self _)
  obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t u hu
  refine ⟨u, fun l hl => ?_⟩
  have := cs_lin p (V.isClosed_of_isOpen hV) hl e he 1 hcV u
  rw [mul_one] at this
  rw [hu, cs_conj p hl (V.normalCore_le hs) this.1, this.2]

theorem cyclotomicActionWeightOne_holds₂ : CyclotomicActionWeightOne p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hM c hm ⟨e, he, he1, H, hHo, hH, hχ⟩ W hWn hWo y ⟨t, hy⟩
  have hP : ProP p F := hM.1.2.2.1
  subst he1
  obtain ⟨H', h1, h2, h3⟩ := cs_loc p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he (grp_self _)
    (cs_norm p hP hM.2.1 e he hm hm.1 (grp_self _)) W hWn hWo
  have hyy : y ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ⊓ W := hy ▸ grp_self y
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.cyc_range p e he t y hyy.1
  refine ⟨H ⊓ H', 1, by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => cs_keeps le_rfl _ (h3 σ hσ.2).1, one_ne_zero, fun σ hσ =>
      ⟨inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p), ?_, fun l hl => ?_⟩⟩
  · rw [zpow_one]
    congr 1
    exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p))).symm
  · obtain ⟨t', ht'⟩ := hχ σ hσ.1
    obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t' _ ht'
    have h4 := grp_loc_ext p (ρ σ) (hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)) e he _ s hu a
    have h5 := cs_lin p (W.isClosed_of_isOpen hWo) hl ((MulAut.conj t).toMonoidHom.comp e)
      ((continuous_const.mul he).mul continuous_const) a (by
        change t * e _ * t⁻¹ ∈ W
        rw [← ha]; exact hyy.2) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    change t * e _ * t⁻¹ ∈ W ∧ l (t * e _ * t⁻¹) = _ * l (t * e _ * t⁻¹) at h5
    have hw : t * (t⁻¹ * ρ σ t * s) * t⁻¹ ∈ W := hWn.conj_mem _ (W.mul_mem ((h3 σ hσ.2).1 t) hs) t
    rw [ha, ← h5.2, ← cs_conj p hl hw h5.1, map_mul, map_mul, map_inv, h4]
    congr 1
    group
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.StableClasses
