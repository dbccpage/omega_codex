import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.MaximalProcyclicSubgroups

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_openSubgroup_inertia_subset {H0 : Subgroup (padicInertiaSubgroup p)} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (U : Set H0)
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

theorem hom_padicPower_mul {W : Subgroup F} (hW : IsClosed (W : Set F)) {l : F → ℤ_[p]} (hl : IsHom p W l)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p]) (ha : e (Multiplicative.ofAdd a) ∈ W)
    (u : ℤ_[p]) : e (Multiplicative.ofAdd (u * a)) ∈ W ∧
      l (e (Multiplicative.ofAdd (u * a))) = u * l (e (Multiplicative.ofAdd a)) := by
  have hm : ∀ b, e (Multiplicative.ofAdd (b * a)) ∈ W := fun b =>
    MalnormalProcyclic.cyc_le_of_isClosed₂ hW ha (Top.padicPower_mul_mem_cyc p e he a b)
  refine ⟨hm u, ?_⟩
  have := WeightOfLifts.sc_lin p (fun b => l (e (Multiplicative.ofAdd (b * a))))
    (hl.1.comp_continuous (he.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))) hm)
    (fun b b' => by rw [add_mul, ofAdd_add, map_mul, hl.2 _ (hm b) _ (hm b')]) u
  simpa using this

theorem isHom_conj_eq {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {s y : F} (hs : s ∈ W) (hy : y ∈ W) :
    l (s * y * s⁻¹) = l y := by
  have h1 := hl.2 (s * y * s⁻¹) (W.mul_mem (W.mul_mem hs hy) (W.inv_mem hs)) s hs
  rw [inv_mul_cancel_right, hl.2 s hs y hy] at h1
  linear_combination -h1

theorem mulAut_mem_iff_of_inv_mul_mem {N V : Subgroup F} (hNV : N ≤ V) (T : MulAut F) (h : ∀ z, z⁻¹ * T z ∈ N) (u : F) :
    T u ∈ V ↔ u ∈ V := by
  have h1 := hNV (h u)
  constructor
  · intro h2
    have := V.mul_mem h2 (V.inv_mem h1)
    rwa [show T u * (u⁻¹ * T u)⁻¹ = u by group] at this
  · intro h2
    have := V.mul_mem h2 h1
    rwa [mul_inv_cancel_left] at this

theorem exists_conjugator_mem_near_one (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ)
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
  obtain ⟨H, hHo, hH, hHU⟩ := exists_openSubgroup_inertia_subset p hH0 (U0 ∩ (Prod.fst '' Z)ᶜ)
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

theorem mem_procyclic_of_conj_eq {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hP : ProP p F) (hM : MarkSys p α β x)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) {c0 : F} (hm : MaxCyc c0)
    (h1 : e (Multiplicative.ofAdd 1) ≠ 1) (hc0 : e (Multiplicative.ofAdd 1) ∈ Cyc c0) (s : F) (a : ℤ_[p])
    (h : e (Multiplicative.ofAdd 1) = s * e (Multiplicative.ofAdd a) * s⁻¹) : s ∈ Cyc c0 := by
  refine (DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.1 c0 s (e (Multiplicative.ofAdd a)) hm (fun h0 => h1 ?_)
    (grp_le_of_mem hc0 (padicInt_hom_mem_cyc p e he _)) (h ▸ hc0)
  rw [h, h0]; group

theorem isOpen_normalCore_of_isOpen₄ (V : Subgroup F) (hV : IsOpen (V : Set F)) : IsOpen (V.normalCore : Set F) := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
end

theorem stab_main : StabilityStep p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM c H hHo hH hk V hV hcV
  have hP : ProP p F := hM.1.2.2.1
  by_cases hc1 : c = 1
  · obtain ⟨H', h1, h2, h3, -⟩ := hM.1.2.2.2.2.2 V hV
    exact ⟨H', h1, h2, h3, fun σ _ => ⟨1, fun l _ => by rw [hc1, map_one, one_mul]⟩⟩
  obtain ⟨c0, hm, hc0⟩ := (DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM.2.1).1 c hc1
  obtain ⟨e, he, rfl, -⟩ := exists_padicInt_hom_range_cyc p hP c
  obtain ⟨H', h1, h2, h3⟩ := exists_conjugator_mem_near_one p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he hc0
    (mem_procyclic_of_conj_eq p hP hM.2.1 e he hm hc1 hc0) V.normalCore V.normalCore_normal (isOpen_normalCore_of_isOpen₄ V hV)
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => mulAut_mem_iff_of_inv_mul_mem V.normalCore_le _ (h3 σ hσ.2).1, fun σ hσ => ?_⟩
  obtain ⟨t, ht⟩ := hk σ hσ.1
  obtain ⟨u, hu⟩ := CuspWeights.cyc_range p e he t _ (ht ▸ grp_self _)
  obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t u hu
  refine ⟨u, fun l hl => ?_⟩
  have := hom_padicPower_mul p (V.isClosed_of_isOpen hV) hl e he 1 hcV u
  rw [mul_one] at this
  rw [hu, isHom_conj_eq p hl (V.normalCore_le hs) this.1, this.2]

theorem cyclotomicActionWeightOne_holds : CyclotomicActionWeightOne₂ p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM c hm ⟨e, he, he1, H, hHo, hH, hχ⟩ W hWn hWo y ⟨t, hy⟩
  have hP : ProP p F := hM.1.2.2.1
  subst he1
  obtain ⟨H', h1, h2, h3⟩ := exists_conjugator_mem_near_one p ρ hM.1.2.1 hM.1.2.2.2.2.1 e he (grp_self _)
    (mem_procyclic_of_conj_eq p hP hM.2.1 e he hm hm.1 (grp_self _)) W hWn hWo
  have hyy : y ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ⊓ W := hy ▸ grp_self y
  obtain ⟨a, ha⟩ := CuspWeights.cyc_range p e he t y hyy.1
  refine ⟨H ⊓ H', 1, by rw [Subgroup.coe_inf]; exact hHo.inter h1, inf_le_left.trans hH,
    fun σ hσ => mulAut_mem_iff_of_inv_mul_mem le_rfl _ (h3 σ hσ.2).1, one_ne_zero, fun σ hσ =>
      ⟨inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p), ?_, fun l hl => ?_⟩⟩
  · rw [zpow_one]
    congr 1
    exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p))).symm
  · obtain ⟨t', ht'⟩ := hχ σ hσ.1
    obtain ⟨s, hs, hu⟩ := (h3 σ hσ.2).2 t' _ ht'
    have h4 := grp_loc_ext p (ρ σ) (hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)) e he _ s hu a
    have h5 := hom_padicPower_mul p (W.isClosed_of_isOpen hWo) hl ((MulAut.conj t).toMonoidHom.comp e)
      ((continuous_const.mul he).mul continuous_const) a (by
        change t * e _ * t⁻¹ ∈ W
        rw [← ha]; exact hyy.2) (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    change t * e _ * t⁻¹ ∈ W ∧ l (t * e _ * t⁻¹) = _ * l (t * e _ * t⁻¹) at h5
    have hw : t * (t⁻¹ * ρ σ t * s) * t⁻¹ ∈ W := hWn.conj_mem _ (W.mul_mem ((h3 σ hσ.2).1 t) hs) t
    rw [ha, ← h5.2, ← isHom_conj_eq p hl hw h5.1, map_mul, map_mul, map_inv, h4]
    congr 1
    group
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
