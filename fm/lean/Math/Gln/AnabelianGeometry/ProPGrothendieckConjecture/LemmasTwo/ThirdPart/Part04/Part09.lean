import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Topology Filter Multiplicative
theorem exists_norm_prime_pow_smul_lt {l : ℕ} [h : Fact l.Prime] (c : ℂ_[l]) {ε : ℝ} (e : 0 < ε) : ∃ n : ℕ, ‖l ^ n • c‖ < ε := by
  have : ‖(l : ℂ_[l])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']; exact Padic.norm_p_lt_one
  simpa using (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul_const c).norm.eventually_lt_const (by simpa)).exists
theorem liftingStatement_holds : ClassesExtendFromDenseGroup := by
  intro G _ _ _ D O l hl w fg dn ex ad
  have := (Group.fg_iff_subgroup_fg D).2 fg
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  let V := O.toSubgroup.subgroupOf D
  let f : V →* Multiplicative ℂ_[l] := .mk' (fun x => ofAdd (w x)) fun x y => ad _ ⟨x.1.2, x.2⟩ _ ⟨y.1.2, y.2⟩
  have k ε (e : 0 < ε) (x : O) : ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ {y | y.1 ∈ D}, ∀ z ∈ U ∩ {y | y.1 ∈ D}, dist (w y) (w z) < ε := by
    let B := (IsUltrametricDist.ball_openAddSubgroup ℂ_[l] e).toAddSubgroup.toSubgroup
    let q := (QuotientGroup.mk' B).comp f
    have : Finite q.range := CommGroup.finite_of_fg_torsion _ fun ⟨_, x, rfl⟩ => (exists_norm_prime_pow_smul_lt (w x) e).elim fun n o => isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hl.1.pos n, Subtype.ext ((QuotientGroup.eq_one_iff (f x ^ _)).2 (mem_ball_zero_iff.2 o :))⟩
    have : (q.ker.map V.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
    obtain ⟨t, a, b⟩ := ex _ (QuotientGroup.mk' (q.ker.map V.subtype).normalCore)
    refine ⟨_, (a.comp_continuous continuous_subtype_val).eventually_eq x, fun y u z v => ?_⟩
    have := (Subgroup.mem_map_iff_mem (x := ⟨⟨y, u.2⟩, y.2⟩ / ⟨⟨z, v.2⟩, z.2⟩) V.subtype_injective).1 (Subgroup.normalCore_le _ (QuotientGroup.eq_iff_div_mem.1 ((b ⟨y, u.2⟩).symm.trans ((u.1.trans v.1.symm).trans (b ⟨z, v.2⟩)))) :)
    exact (dist_eq_norm ..).trans_lt (mem_ball_zero_iff.1 (map_div f _ _ ▸ (QuotientGroup.eq_one_iff _).1 this :))
  replace dn : Dense {y : O | y.1 ∈ D} := dn.preimage O.isOpen.isOpenMap_subtype_val
  have c := continuousOn_univ.1 (continuousOn_extendFrom (f := fun x : O => w x) (fun x _ => dn x) fun x _ => CompleteSpace.complete (Metric.cauchy_iff.2 ⟨(mem_closure_iff_nhdsWithin_neBot.1 (dn x)).map _, fun ε e => (k ε e x).elim fun U o =>
    ⟨_, image_mem_map (inter_mem (nhdsWithin_le_nhds o.1) self_mem_nhdsWithin), Set.forall_mem_image.2 fun y u => Set.forall_mem_image.2 (o.2 y u)⟩⟩))
  have e (x : O) (m : x.1 ∈ D) := extendFrom_eq (f := fun x : O => w x) (dn x) (Metric.tendsto_nhds.2 fun ε e => (k ε e x).elim fun U o =>
    mem_of_superset (inter_mem (nhdsWithin_le_nhds o.1) self_mem_nhdsWithin) fun y u => o.2 y u x ⟨mem_of_mem_nhds o.1, m⟩)
  exact ⟨_, ⟨c, fun x y => congrFun ((c.comp (continuous_mul (M := O.toSubgroup))).ext_on (dn.prod dn) (c.fst'.add c.snd') fun z o => (e _ (D.mul_mem o.1 o.2)).trans ((ad _ ⟨o.1, z.1.2⟩ _ ⟨o.2, z.2.2⟩).trans (congrArg₂ _ (e _ o.1) (e _ o.2)).symm)) (x, y), by simp⟩, e⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
