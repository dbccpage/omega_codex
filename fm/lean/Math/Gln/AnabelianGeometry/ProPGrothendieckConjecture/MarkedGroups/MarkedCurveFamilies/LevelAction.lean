import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.LevelActionLemmas

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.OpenSubgroupCriterionThirdCase (lift_over_comp_mul lift_over_id_conj exists_eq_mul_conj_of_eqOn_generators)
theorem levelAction_of_modelWithMarks (cn : DoubleOfMapProperties) (md : ModelWithMarks) : SmallConstantMapsActOnLevels := by
  classical
  rintro p _ M E E' _ _ _ _ _ _ _ _ _ _ _ j' κ' W j κ m - ji' jk' ⟨-, ⟨jc, ji, mc, jk, mj, cκ, ms, -⟩, -⟩ ι Z V _ i y E₂ _ _ _ _ _ j₂ κ₂ m₂ T Φ ⟨-, -, -, b0⟩ ⟨-, -, -, jk₂, -, c₂, ms₂, k₂⟩
    ty sb kx ⟨h0, h4⟩ h3 l R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ ko ⟨-, -, -, -, -, -, -, lv⟩ ⟨N, hN⟩
  replace h3 : ∀ d, Φ (j₂ d) = T.af d := DFunLike.congr_fun h3
  replace h0 : ∀ e c, Φ e (algebraMap _ _ c) = algebraMap _ _ (V.π (m₂ e) c) := h0
  have h2 : ∀ e d z, Φ e (T.af d z) = T.af (κ₂ e d) (Φ e z) := fun e d z => by
    rw [← h3, ← h3, jk₂, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have H := (TowerLevels₃.lv_of_f0 TowerLevels₃.curveTower_F0 p V.Ω M.Q M.Y.odd (m_emb V) _ T ty).2
  rw [sb] at H
  obtain ⟨T1, i1, qu, f1⟩ := H l
  obtain ⟨B, g0, -⟩ := liftsDifferByInner_holds p V.Ω M.Q (tp M.a) (tp M.b) T
  obtain ⟨B1, g5, -⟩ := liftsDifferByInner_holds p V.Ω l.Y.Q (tp l.Y.a) (tp l.Y.b) T1
  have mB : ∀ z ∈ B, z ∈ fx V.Ω T.af ⊤ := fun z m => g0 ▸ subset_adjoin _ _ m
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ji (by rw [jk]; simp)
  have kj' : ∀ q, κ' (j' q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ji' (by rw [jk']; simp)
  have b4 : ∀ g, ∃ a, (∀ z, V.π (m₂ g) (i z) = i (W.Φ (m a) z)) ∧ κ₂ g = κ a := fun g => by
    obtain ⟨a, a1, a2⟩ := b0 (m₂ g)
    obtain ⟨d, a, rfl⟩ := ms a
    obtain ⟨q, hq⟩ := exists_eq_conj_mul_of_double_eq cn (c₂ g) (cκ a) (by rw [a2, map_mul, kj'])
    refine ⟨j q * a, fun z => ?_, by rw [map_mul, kj, hq]⟩
    rw [a1, map_mul m, show m (j q) = j' (M.i q) from DFunLike.congr_fun mj q, map_mul, map_mul, W.trivialOnSurfaceGroup, W.trivialOnSurfaceGroup]
  have po : ∀ z, IsOpen {e | V.π (m₂ e) z = z} := fun z => by
    convert h4 (algebraMap _ _ z) using 3
    rw [h0, (algebraMap V.Ω T.KK).injective.eq_iff]
  obtain ⟨C1, h1⟩ := OpenSubgroupCriterionFirstCase.exists_finset_stabilizer_subset_of_ker (V.π.comp m₂) po (fun e => ∀ z ∈ B, Φ e z = z) (by
      refine IsOpen.isClosed_compl (s := {e | ∀ z ∈ B, Φ e z = z}) ?_
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun z _ => h4 z) fun e h z m => by
    obtain ⟨d, rfl⟩ := k₂.le (V.con.2.2.le (show m₂ e ∈ V.π.ker from AlgEquiv.ext h))
    rw [h3, (tower_mem_fixedField_top_iff T z).1 (mB z m)]
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup E₂, ∀ e ∈ U, ∀ z ∈ C1, V.π (m₂ e) z = z :=
    ⟨⟨(fixingSubgroup _ (C1 : Set V.Ω)).comap (V.π.comp m₂), by
      convert isOpen_biInter_finset (s := C1) fun z _ => po z
      exact Set.ext fun e => (_root_.mem_fixingSubgroup_iff _).trans (by rw [Set.mem_iInter₂]; rfl)⟩, fun e a => (_root_.mem_fixingSubgroup_iff _).1 a⟩
  have kc : Continuous fun z : E × M.Q => κ z.1 z.2 := by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    exact (show Continuous fun z : E × M.Q => z.1 * j z.2 * z.1⁻¹ by fun_prop).congr fun z => (jk _ _).symm
  have un : ∀ e, (∀ z, W.Φ (m e) z = z) → ∃ q, κ e = MulAut.conj q := fun e h => by
    obtain ⟨d, hd⟩ := W.un ⊥ bot_ne_top (m e) fun a b n => by
      rw [show b = a from Subtype.ext (n.trans (h _)), sub_self]; rfl
    exact ((((cn p M).2 _ _).2 _ (cκ e)).2.2.2.1 d hd).imp fun _ a => a.2
  have : CompactSpace R.toSubgroup := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  obtain ⟨D, hD⟩ := OpenSubgroupCriterionFirstCase.exists_finset_stabilizer_subset_of_ker (E := R.toSubgroup) (W.Φ.comp (m.comp R.toSubgroup.subtype)) (fun z => (W.opn z).preimage (mc.comp continuous_subtype_val))
    (fun e => ∃ q : l.O.toSubgroup, ∀ y, y⁻¹ * κ e (q * y * q.1⁻¹) ∈ N) (by
      simp only [not_exists, Set.ofPred_forall]
      refine isClosed_iInter fun q => ?_
      convert isClosedMap_fst_of_compactSpace _ (N.isOpen.isClosed_compl.preimage (show Continuous fun z : R.toSubgroup × M.Q => z.2⁻¹ * κ z.1 (q * z.2 * q.1⁻¹) from
        continuous_snd.inv.mul (kc.comp (show Continuous fun z : R.toSubgroup × M.Q => (z.1.1, q * z.2 * q.1⁻¹) by fun_prop))))
      ext e
      simp) fun e h => by
    obtain ⟨q, hq⟩ := un e h
    exact ⟨(⟨q, (lv e).2.2.2 q hq⟩ : l.O.toSubgroup)⁻¹, fun y => by simp [hq, mul_assoc]⟩
  obtain ⟨B', hB'⟩ := OpenSubgroupCriterionFirstCase.exists_finset_lifts_act_near_identity T (N ⊓ l.O.toOpenSubgroup)
  obtain ⟨C2, h5⟩ := md p M V.Ω T (B ∪ B1.image i1 ∪ B') sb kx
  refine ⟨T1, B1, C1 ∪ C2 ∪ (Finset.univ.image V.t ∪ V.S) ∪ D.image i, f1, g5, ?_⟩
  rintro s e ⟨σ, hσ⟩ hs he
  obtain ⟨τ, μ, v, t, o, hμ⟩ := h5 s fun z m => hs z (by simp [m])
  have oB : T.LiesOverWithActionFixing s τ μ B := ⟨o.1, o.2.1, fun z m => o.2.2 z (by simp [m])⟩
  replace hB' := hB' _ _ _ _ Finset.subset_union_right o
  obtain ⟨w, hw⟩ := hD e fun z m => i.injective ((he z).symm.trans (hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))))
  obtain ⟨v', t', hc⟩ := exists_actsOnSecondHomologyBy_inv_mul_mul_conj cn hμ (cκ e) w
  refine (hN U _ _ _ hc (fun g n => ?_) fun x => ?_).elim fun d hd => ?_
  rotate_right
  · obtain ⟨τ1, o1⟩ := exists_restriction_to_level_tower qu l.sur o (fun x => (l.O.toSubgroup.inv_mem_iff.symm.trans ⟨fun a => (l.O.toSubgroup.mul_mem_cancel_left a).1 (hB' x).2, fun a => (l.O.toSubgroup.mul_mem_cancel_right a).1 (hB' x).2⟩))
      (level_action_eq_mul_conj w d (fun x a => show x ∈ l.O by simpa using ko e⁻¹ _ a) (lv e).1 hd) (B1 := B1) fun z a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a))
    have := lift_over_comp_mul o1 (lift_over_id_conj (l.q w * d⁻¹)⁻¹ fun z m => g5 ▸ subset_adjoin _ _ m)
    rw [map_inv MulAut.conj, mul_inv_cancel_right] at this
    exact ⟨_, this⟩
  · have fx : ∀ z, s z = z → V.π (m₂ g) z = z → s (V.π (m₂ g) (s.symm z)) = z := fun z a b => by rw [s.symm_apply_eq.2 a.symm, b, a]
    obtain ⟨g', g1, -⟩ := m_lift V { (s * (V.π (m₂ g)).toRingEquiv * s⁻¹ : RingAut V.Ω) with
        commutes' := fun a => by
          obtain ⟨a, rfl⟩ := σ.surjective a
          show s (V.π (m₂ g) (s.symm _)) = _
          rw [← hσ, s.symm_apply_apply, V.pr, show Z.pr (m₂ g) = 1 from n.1]; rfl }
      (fun z n => fx z (hs z (by simp [n])) (by
        obtain ⟨a, rfl⟩ : z ∈ (algebraMap V.F V.Ω).fieldRange := V.gen ▸ Subfield.subset_closure (.inl (.inr n))
        exact (V.π (m₂ g)).commutes a)) fun l => fx _ (hs _ (by simp)) (m_t V _ l)
    obtain ⟨d, g', rfl⟩ := ms₂ g'
    rw [map_mul, show V.π (Z.j d) = 1 from V.con.2.2.ge ⟨d, rfl⟩, one_mul] at g1
    have g3 : ∀ z, V.π (m₂ g') z = s (V.π (m₂ g) (s.symm z)) := congrFun g1
    have g4 := hU g n.2
    have o1 := lift_over_comp_mul oB ⟨h0 g, h2 g, h1 g g4⟩
    have o2 := lift_over_comp_mul ⟨h0 g', h2 g', h1 g' fun z n => (g3 z).trans (fx z (hs z (by simp [n])) (g4 z n))⟩ oB
    rw [show V.π (m₂ g') ∘ s = s ∘ V.π (m₂ g) from funext fun z => by simp [g3]] at o2
    obtain ⟨u, hu⟩ := exists_eq_mul_conj_of_eqOn_generators g0.symm ⟨o1.1, o1.2.1, by simp⟩ ⟨o2.1, o2.2.1, by simp⟩ fun z n => (o1.2.2 z n).trans (o2.2.2 z n).symm
    obtain ⟨a, a1, a2⟩ := b4 g
    obtain ⟨a', a3, a4⟩ := b4 g'
    obtain ⟨v, hv⟩ := un ((e * a)⁻¹ * (a' * e)) fun z => by
      rw [map_mul, map_inv, map_mul, map_inv, AlgEquiv.mul_apply]
      refine (W.Φ (m (e * a))).symm_apply_eq.2 (i.injective ?_)
      simp only [map_mul, AlgEquiv.mul_apply]
      rw [← a3, ← he, ← he, ← a1, g3, s.symm_apply_apply]
    refine OpenSubgroupCriterionFirstCase.exists_commute_up_to_inner_conj hu (v := v) ?_ w
    rw [← hv, a2, a4, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · have := N.toSubgroup.inv_mem (N.toSubgroup.mul_mem (hw x) (by simpa using (hB' (μ⁻¹ (κ e (w * x * w.1⁻¹)))).1))
    simpa [mul_assoc] using this
end ProPGrothendieck.MarkedSurfaceGroups
