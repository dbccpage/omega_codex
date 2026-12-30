import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p)
theorem Gs_v_x : H.LiesOverDiscBoundary p X.v X.x := ⟨⟨X.gd.1, X.gd.2.1⟩, fun c => by
  obtain ⟨-, x1, h⟩ := X.gd.2.2.2.1.1
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have k := h _ (IntermediateField.algebraMap_mem _ b)
  rw [← map_pow] at k
  refine le_antisymm ((H.val_sub_le_max ⟨X.gd.1, X.gd.2.1⟩ _ _).trans (max_le_max x1 (X.gd.2.1 _).le)) (max_le k ?_)
  simpa only [sub_sub_cancel, X.gd.2.1, max_eq_right (x1.trans k)] using H.val_sub_le_max ⟨X.gd.1, X.gd.2.1⟩ X.x (X.x - algebraMap _ _ (b ^ p))⟩
theorem inertia_tendsto_pow_prime_pow_one {d} (m : d ∈ X.TowerInertiaSet X.v) : Tendsto (fun k => d ^ p ^ k) atTop (𝓝 1) := tendsto_nhds.2 fun U o u => by
  obtain ⟨A, a⟩ := H.exists_finset_stabilizer_subset_of_isOpen₂ X.T.lin X.T.inj U o u
  obtain ⟨k, b⟩ := H.aux_value_lemma_of_constant_values X (Gs_v_x X).1 (H.hasValueOfConstant_tower X (Gs_v_x X)) m A
  refine (eventually_ge_atTop k).mono fun j l => a _ fun y q => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [pow_add, pow_mul]
  exact H.action_pow_fixed_of_fixed (b y q) _
theorem exists_orbit_representatives_permuted {U O : Subgroup X.P} (o : IsOpen (U : Set X.P)) : ∃ g : Fin (U.relIndex O) → O, (∀ i j, (g i).1⁻¹ * g j ∈ U → i = j) ∧ (∃ i, (g i).1 ∈ U) ∧
    ∀ d ∈ O, ∃ e : Equiv.Perm _, ∀ i, ∀ b ∈ fx (Qb p) X.T.af U, X.T.af d (X.T.af (g i) b) = X.T.af (g (e i)) b := by
  have := Subgroup.quotient_finite_of_isOpen _ o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let q : Fin (U.relIndex O) ≃ O ⧸ U.subgroupOf O := (Finite.equivFin _).symm
  refine ⟨fun i => (q i).out, fun i j m => q.injective ?_, ⟨q.symm (1 : O), ?_⟩, fun d m => ⟨(q.trans (MulAction.toPerm (⟨d, m⟩ : O))).trans q.symm, fun i b k => ?_⟩⟩
  · rw [← (q i).out_eq', ← (q j).out_eq']
    exact QuotientGroup.eq.2 m
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf O) 1
    simpa [e] using Subgroup.mem_subgroupOf.1 u.2
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf O) (⟨d, m⟩ * (q i).out)
    have e' : q (((q.trans (MulAction.toPerm (⟨d, m⟩ : O))).trans q.symm) i) = (⟨d, m⟩ * (q i).out : O) := by
      rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
      simp
    simp only [e', e, Subgroup.coe_mul, map_mul, RingAut.mul_apply]
    rw [(tower_mem_fixedField_iff X.T U b).1 k _ (Subgroup.mem_subgroupOf.1 u.2)]
variable {X} {V : OpenNormalSubgroup X.P} (n : ¬ p ∣ V.toSubgroup.index)
include n
theorem mem_tame_subgroup_of_mem_inertia {d} (m : d ∈ X.TowerInertiaSet X.v) : d ∈ V.toSubgroup := by
  obtain ⟨k, a⟩ := ((inertia_tendsto_pow_prime_pow_one X m).eventually (V.isOpen.mem_nhds (one_mem V))).exists
  rw [← QuotientGroup.eq_one_iff, ← pow_eq_one_iff_of_coprime (((Nat.Prime.coprime_iff_not_dvd hp.out).2 n).pow_left k)]
  exact ⟨(QuotientGroup.eq_one_iff (d ^ p ^ k)).2 a, (QuotientGroup.eq_one_iff (d ^ _)).2 (V.toSubgroup.pow_index_mem d)⟩
theorem mem_of_inertial_on_fixedField {O : Subgroup X.P} (le : V.toSubgroup ≤ O) {d} (h : ∀ a ∈ fx (Qb p) X.T.af O, X.v a ≤ 1 → X.v (X.T.af d a - a) < 1) : d ∈ O :=
  let ⟨c, a, b⟩ := T.L.section12_lemma10 (H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) X.v X.gd.1 O (Subgroup.isOpen_mono le V.isOpen) d h
  mul_inv_cancel_left c d ▸ mul_mem (le (mem_tame_subgroup_of_mem_inertia n a)) b
theorem Gd_and_Fe_of_KM_LY_UG (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) : Gd X.v X.D (fx _ X.T.af V.toSubgroup) X.x ∧ CurvesPositiveChar.MapsFixNoPoint X.v (fx (Qb p) X.T.af ⊤) (fx _ X.T.af V.toSubgroup) := by
  obtain ⟨-, -, a1, a2, a3, -⟩ := km p X ⊤ (fx _ X.T.af ⊤) rfl
  refine ug p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x a1 a2 X.gd.2.2.1 X.gd.2.2.2 _ _ (tower_fixedField_top_le X.T _) (km p X V.toOpenSubgroup _ rfl).2.2.1 ?_ fun σ => ?_
  · rw [(ly p X ⊤ 1 (fx _ X.T.af ⊤) one_ne_zero rfl).2.2.2.2.2 V.toOpenSubgroup le_top]
    simp
  obtain ⟨d, -, e⟩ := a3 σ
  simp only [e]
  refine ⟨fun a m => (tower_mem_fixedField_iff X.T _ _).2 fun u o => ?_, fun h a m => (tower_mem_fixedField_iff X.T _ _).1 m d (mem_of_inertial_on_fixedField n le_rfl h)⟩
  rw [← RingAut.mul_apply, ← map_mul, ← mul_inv_cancel_left d (u * d), map_mul, RingAut.mul_apply, ← mul_assoc, (tower_mem_fixedField_iff X.T _ _).1 m _ (V.isNormal'.conj_mem' u o d)]
omit n
theorem towerAction_mem_and_valuation_eq {L'} (h : CurvesPositiveChar.MapsFixNoPoint X.v (fx (Qb p) X.T.af ⊤) L') (d : X.P) : ∀ a ∈ L', X.T.af d a ∈ L' ∧ X.v (X.T.af d a) = X.v a :=
  (h.2 (AlgEquiv.ofRingEquiv (f := X.T.af d) fun m => (tower_mem_fixedField_top_iff X.T _).1 m.2 d)).1
theorem layersOverTameLayer_of_layerLevelsStatement (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (_ : CurvesPositiveChar.U0) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) : LayersOverTameLayer := by
  intro p _ X _ V _ n
  refine ⟨fun d => mem_tame_subgroup_of_mem_inertia n, fun O le => ?_⟩
  obtain ⟨⟨⟨s1, -, s3, s4, s5⟩, g2, g3⟩, fe⟩ := Gd_and_Fe_of_KM_LY_UG n km ly ug
  have o := Subgroup.isOpen_mono le V.isOpen
  have l : fx (Qb p) X.T.af O ≤ fx (Qb p) X.T.af V.toSubgroup := adjoin.mono _ _ _ fun _ m d k => m d (le k)
  have xO := tower_fixedField_top_le X.T O X.gd.2.2.2.1.1.1
  refine ⟨⟨⟨⟨xO, s1.2.1, fun b m => s1.2.2 b (l m)⟩, ?_, fun a k h => s3 a k fun j => (h j).imp fun b m => ⟨l m.1, m.2⟩, s4, fun a m => ⟨(tower_mem_fixedField_iff X.T _ _).2 fun d k => ?_, (s5 a (l m)).2⟩⟩,
    fun y e a m c k => ⟨smul_mem _ m.1, (g2 y e a ⟨l m.1, m.2⟩ c k).2⟩, fun W pt a m k => ?_⟩, l, fun σ => fe.2 (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun m => σ.commutes ⟨m.1, tower_fixedField_top_le X.T O m.2⟩)⟩
  · obtain ⟨g, g1, -⟩ := exists_orbit_representatives_permuted X (O := ⊤) o
    have := (tower_finrank_level_eq_index X.T O o).1
    refine discrete_subfield_step_of_separated_conjugates (Gs_v_x X).1 X.odd (tower_fixedField_top_le X.T O) ((tower_finrank_level_eq_index X.T O o).2.trans O.relIndex_top_right.symm).le (fun i => X.T.af (g i)) (fun i a m => (tower_mem_fixedField_top_iff X.T _).1 m _) (fun i a m => (towerAction_mem_and_valuation_eq fe _ a (l m)).2) (fun i j e => ?_) X.gd.2.2.2.1
    by_contra! c
    refine e (g1 j i (mem_of_inertial_on_fixedField n le fun a m k => ?_)).symm
    rw [← (towerAction_mem_and_valuation_eq fe (g j) _ (sub_mem (towerAction_mem_and_valuation_eq fe _ a (l m)).1 (l m))).2, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    exact c a m k
  · rw [← H.derivation_action_comm₂, (tower_mem_fixedField_iff X.T _ _).1 m d k]
  · obtain ⟨g, -, ⟨i, g1⟩, g4⟩ := exists_orbit_representatives_permuted X (O := O) V.isOpen
    obtain ⟨b, b1, b2⟩ := g3 W pt a (l m) k
    exact local_function_descends_tame_step (Gs_v_x X).1 (fun h => n (h.trans (Subgroup.relIndex_dvd_index_of_le le))) (fun i => X.T.af (g i)) (fun i a m => (tower_mem_fixedField_iff X.T _ _).1 m _ (g i).2) (fun i => towerAction_mem_and_valuation_eq fe _) l i
      (fun a m => (tower_mem_fixedField_iff X.T _ _).1 m _ g1) (fun t h => (tower_mem_fixedField_iff X.T _ _).2 fun d k => let ⟨e, u⟩ := g4 d k; h _ e u) xO pt m b1 b2
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
