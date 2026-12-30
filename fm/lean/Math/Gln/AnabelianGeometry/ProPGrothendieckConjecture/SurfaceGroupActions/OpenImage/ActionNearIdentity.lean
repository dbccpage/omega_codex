import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
theorem exists_finset_stabilizer_subset_of_ker {E G X : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group G] [MulAction G X] (Φ : E →* G) (h : ∀ z : X, IsOpen {e | Φ e • z = z})
    (R : E → Prop) (o : IsClosed {e | ¬ R e}) (k : ∀ e, (∀ z : X, Φ e • z = z) → R e) : ∃ D : Finset X, ∀ e, (∀ z ∈ D, Φ e • z = z) → R e := by
  obtain ⟨D, hD⟩ := o.isCompact.elim_finite_subcover (fun z : X => {e | Φ e • z = z}ᶜ)
    (fun z => (((MulAction.stabilizer G z).comap Φ).isClosed_of_isOpen (h z)).isOpen_compl) fun e m => by
      by_contra c
      exact m (k e fun z => by_contra fun n => c (Set.mem_iUnion.2 ⟨z, n⟩))
  refine ⟨D, fun e m => by_contra fun n => ?_⟩
  obtain ⟨z, hz, c⟩ := Set.mem_iUnion₂.1 (hD n)
  exact c (m z hz)
theorem exists_commute_up_to_inner_conj {Q : Type} [Group Q] {a b k k' : MulAut Q} {u v : Q} (h1 : k' * a = a * k * MulAut.conj u) (h2 : k' * b = b * k * MulAut.conj v) (w : Q) :
    ∃ q, a⁻¹ * b * MulAut.conj w * k = k * (a⁻¹ * b * MulAut.conj w) * MulAut.conj q := by
  have : (MulAut.conj (G := Q)).range.Normal := ⟨by
    rintro _ ⟨q, rfl⟩ c
    exact ⟨c q, MulEquiv.ext fun y => by simp⟩⟩
  let m := QuotientGroup.mk' (MulAut.conj (G := Q)).range
  have z : ∀ q, m (MulAut.conj q) = 1 := fun q => (QuotientGroup.eq_one_iff _).2 ⟨q, rfl⟩
  replace h1 := congrArg m h1
  replace h2 := congrArg m h2
  simp only [map_mul, z, mul_one] at h1 h2
  obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).1 (show m ((k * (a⁻¹ * b * MulAut.conj w))⁻¹ * (a⁻¹ * b * MulAut.conj w * k)) = 1 by
    simp only [map_mul, map_inv, z, mul_one]
    rw [mul_assoc (m a)⁻¹, ← h2, eq_mul_inv_of_mul_eq h1]
    group)
  exact ⟨q, by rw [hq, mul_inv_cancel_left]⟩
theorem exists_finset_lifts_act_near_identity {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) (N : OpenSubgroup Q) :
    ∃ B : Finset T.KK, ∀ σ τ κ B', B ⊆ B' → T.LiesOverWithActionFixing σ τ κ B' → ∀ d, (κ d)⁻¹ * d ∈ N := by
  obtain ⟨D, hD⟩ := exists_finset_stabilizer_subset_of_ker T.af T.lin.2 (· ∈ N) N.isOpen.isClosed_compl fun d h => by
    rw [show d = 1 from T.inj ((RingEquiv.ext h).trans (map_one _).symm)]; exact N.one_mem
  have f := D.finite_toSet.biUnion fun z _ => (isLocallyConstant_orbit_map₂ T.lin.2 z).range_finite
  refine ⟨f.toFinset, fun σ τ κ B' s o d => hD _ fun z hz => ?_⟩
  have m : ∀ d, τ (T.af d z) = T.af d z := fun d => o.2.2 _ (s (f.mem_toFinset.2 (Set.mem_biUnion hz ⟨d, rfl⟩)))
  have m1 := m 1
  rw [map_one, RingAut.one_apply] at m1
  show T.af _ z = z
  rw [map_mul, RingAut.mul_apply, ← m d, o.2.1, m1, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
theorem rl_of_g2_m2 : OpenSubgroupCriterionThirdCase.G2 → M2 → DiscreteCentraliserCurveProperty := by
  classical
  rintro g2 m2 p _ Y E _ _ _ _ _ _ j κ W jc ji jk ι Z V _ i y ⟨-, -, -, b4⟩ hG ⟨N, hN⟩
  have em := m_emb V
  obtain ⟨T, f1, f2⟩ := g2 p Y V.Ω V.F Z.E Z.j V.π Z.κ (sg_tp_generators Y) Y.sf em Z.con.1 Z.con.2.1 V.con.1 V.con.2.1 V.con.2.2 (fun e q => (Z.inn e q).1) hG
  obtain ⟨Φ, h2, h3, h4⟩ := SurfaceActionLimitTower.C.allTowerAction_holds p V.Ω Y.Q _ _ V.F Z.E Z.j V.π Z.κ (sg_tp_generators Y) Y.sf em Z.con.1 Z.con.2.1 V.con.1 V.con.2.1 V.con.2.2 (fun e q => (Z.inn e q).1) T f1 f2
  obtain ⟨B, g0, -⟩ := liftsDifferByInner_holds p V.Ω Y.Q (tp Y.a) (tp Y.b) T
  have mB : ∀ z ∈ B, z ∈ fx V.Ω T.af ⊤ := fun z m => g0 ▸ subset_adjoin _ _ m
  have po : ∀ z, IsOpen {e | V.π e z = z} := fun z => by
    convert h4 (algebraMap _ _ z) using 3
    rw [(h2 _).1, (algebraMap V.Ω T.KK).injective.eq_iff]
  obtain ⟨C1, h1⟩ := exists_finset_stabilizer_subset_of_ker V.π po (fun e => ∀ z ∈ B, Φ e z = z) (by
      refine IsOpen.isClosed_compl (s := {e | ∀ z ∈ B, Φ e z = z}) ?_
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun z _ => h4 z) fun e h z m => by
    obtain ⟨d, rfl⟩ := V.con.2.2.le (show e ∈ V.π.ker from AlgEquiv.ext h)
    rw [h3, (tower_mem_fixedField_top_iff T z).1 (mB z m)]
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_biInter_finset (s := C1) fun z _ => po z) (by simp)
  have kc : Continuous fun z : E × Y.Q => κ z.1 z.2 := by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    exact (show Continuous fun z : E × Y.Q => z.1 * j z.2 * z.1⁻¹ by fun_prop).congr fun z => (jk _ _).symm
  have un : ∀ e, (∀ z, W.Φ e z = z) → ∃ q, κ e = MulAut.conj q := fun e h => W.un ⊥ bot_ne_top e fun a b n => by
    rw [show b = a from Subtype.ext (n.trans (h _)), sub_self]; rfl
  obtain ⟨D, hD⟩ := exists_finset_stabilizer_subset_of_ker W.Φ W.opn (fun e => ∃ q, ∀ y, y⁻¹ * κ e (q * y * q⁻¹) ∈ N) (by
      simp only [not_exists, Set.ofPred_forall]
      refine isClosed_iInter fun q => ?_
      convert isClosedMap_fst_of_compactSpace _ (N.isOpen.isClosed_compl.preimage (show Continuous fun z : E × Y.Q => z.2⁻¹ * κ z.1 (q * z.2 * q⁻¹) from
        continuous_snd.inv.mul (kc.comp (show Continuous fun z : E × Y.Q => (z.1, q * z.2 * q⁻¹) by fun_prop))))
      ext e
      simp) fun e h => by
    obtain ⟨q, hq⟩ := un e h
    exact ⟨q⁻¹, fun y => by simp [hq, mul_assoc]⟩
  obtain ⟨B', hB'⟩ := exists_finset_lifts_act_near_identity T N
  obtain ⟨C2, h5⟩ := m2 p Y V.Ω T f1 em (B ∪ B')
  refine ⟨T, B, C1 ∪ C2 ∪ (Finset.univ.image V.t ∪ V.S) ∪ D.image i, f1, g0, ?_⟩
  rintro s e ⟨σ, hσ⟩ hs he
  obtain ⟨τ, μ, o⟩ := h5 s fun z m => hs z (by simp [m])
  have oB : T.LiesOverWithActionFixing s τ μ B := ⟨o.1, o.2.1, fun z m => o.2.2 z (by simp [m])⟩
  obtain ⟨w, hw⟩ := hD e fun z m => i.injective ((he z).symm.trans (hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))))
  refine (hN U (μ⁻¹ * κ e * MulAut.conj w)
    ((Continuous.continuous_symm_of_equiv_compact_to_t2 (f := μ.toEquiv) ((ga_holds₂ _ _ T).2.2.1 _ _ _ _ o)).comp (kc.comp (show Continuous fun z : Y.Q => (e, w * z * w⁻¹) by fun_prop)))
    (fun g m => ?_) fun x => ?_).elim fun q hq => ?_
  rotate_right
  · have := lift_over_comp_mul oB (lift_over_id_conj (q * w⁻¹) mB)
    rw [map_mul MulAut.conj, ← hq, map_inv, mul_inv_cancel_right, mul_inv_cancel_left] at this
    exact ⟨_, this⟩
  · have fx : ∀ z, s z = z → V.π g z = z → s (V.π g (s.symm z)) = z := fun z a b => by rw [s.symm_apply_eq.2 a.symm, b, a]
    obtain ⟨g', g1, -⟩ := m_lift V { (s * (V.π g).toRingEquiv * s⁻¹ : RingAut V.Ω) with
        commutes' := fun a => by
          obtain ⟨a, rfl⟩ := σ.surjective a
          show s (V.π g (s.symm _)) = _
          rw [← hσ, s.symm_apply_apply, V.pr, MonoidHom.mem_ker.1 m.1]; rfl }
      (fun z n => fx z (hs z (by simp [n])) (by
        obtain ⟨a, rfl⟩ : z ∈ (algebraMap V.F V.Ω).fieldRange := V.gen ▸ Subfield.subset_closure (.inl (.inr n))
        exact (V.π g).commutes a)) fun l => fx _ (hs _ (by simp)) (m_t V _ l)
    have g3 : ∀ z, V.π g' z = s (V.π g (s.symm z)) := congrFun g1
    have g4 : ∀ z ∈ C1, V.π g z = z := fun z n => Set.mem_iInter₂.1 (hU m.2) z n
    have o1 := lift_over_comp_mul oB ⟨(h2 g).1, (h2 g).2.1, h1 g g4⟩
    have o2 := lift_over_comp_mul ⟨(h2 g').1, (h2 g').2.1, h1 g' fun z n => (g3 z).trans (fx z (hs z (by simp [n])) (g4 z n))⟩ oB
    rw [show V.π g' ∘ s = s ∘ V.π g from funext fun z => by simp [g3]] at o2
    obtain ⟨u, hu⟩ := exists_eq_mul_conj_of_eqOn_generators g0.symm ⟨o1.1, o1.2.1, by simp⟩ ⟨o2.1, o2.2.1, by simp⟩ fun z n => (o1.2.2 z n).trans (o2.2.2 z n).symm
    obtain ⟨a, a1, a2⟩ := b4 g
    obtain ⟨a', a3, a4⟩ := b4 g'
    obtain ⟨v, hv⟩ := un ((e * a)⁻¹ * (a' * e)) fun z => by
      rw [map_mul, map_inv, AlgEquiv.mul_apply]
      refine (W.Φ (e * a)).symm_apply_eq.2 (i.injective ?_)
      rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← a3, ← he, ← he, ← a1, g3, s.symm_apply_apply]
    refine exists_commute_up_to_inner_conj hu (v := v) ?_ w
    rw [← hv, a2, a4, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  · have := N.toSubgroup.inv_mem (N.toSubgroup.mul_mem (hw x) (by simpa using hB' _ _ _ _ Finset.subset_union_right o (μ⁻¹ (κ e (w * x * w⁻¹)))))
    simpa [mul_assoc] using this
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
