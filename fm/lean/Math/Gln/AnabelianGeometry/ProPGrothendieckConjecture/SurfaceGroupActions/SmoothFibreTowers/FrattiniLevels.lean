import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.PGroupCharacter

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def lev_F (O : Subgroup Q) : Subgroup Q := (⨅ φ : {φ : O →* Multiplicative (ZMod p) // IsLocallyConstant φ}, φ.1.ker).map O.subtype
def lev_S (l : ℕ) : Subgroup Q := (lev_F p)^[l] ⊤
variable {p}
theorem lev_le (O : Subgroup Q) : lev_F p O ≤ O := Subgroup.map_subtype_le _
theorem lev_mem {O : Subgroup Q} (q : O) : (q : Q) ∈ lev_F p O ↔ ∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1 := by
  rw [lev_F, ← O.subtype_apply, Subgroup.mem_map_iff_mem O.subtype_injective]
  simp [Subgroup.mem_iInf]
theorem frattiniLevel_succ (l : ℕ) : (lev_S p (l + 1) : Subgroup Q) = lev_F p (lev_S p l) := Function.iterate_succ_apply' _ _ _
theorem frattiniLevel_antitone : Antitone (lev_S p : ℕ → Subgroup Q) := antitone_nat_of_succ_le fun l => frattiniLevel_succ (p := p) (Q := Q) l ▸ lev_le _
theorem lev_inv (κ : Q →* Q) (hκ : Continuous κ) (l : ℕ) : ∀ q ∈ lev_S p l, κ q ∈ lev_S p l := by
  induction l with
  | zero => exact fun _ _ => Subgroup.mem_top _
  | succ l ih =>
    rw [frattiniLevel_succ]
    intro q hq
    have h1 := lev_le _ hq
    let k : (lev_S p l : Subgroup Q) →* (lev_S p l : Subgroup Q) := (κ.comp (Subgroup.subtype _)).codRestrict _ fun a => ih _ a.2
    have hk : Continuous k := (hκ.comp continuous_subtype_val).subtype_mk _
    exact (lev_mem (k ⟨q, h1⟩)).2 fun φ hφ => (lev_mem ⟨q, h1⟩).1 hq (φ.comp k) (hφ.comp_continuous hk)
theorem elementaryAbelian_frattini_quotient (O : Subgroup Q) : NodalCurveReduction.IsElementaryAbelianQuotient p (lev_F p O) O := fun a ha =>
  ⟨(lev_mem (⟨a, ha⟩ ^ p)).2 fun φ _ => by rw [map_pow]; apply Multiplicative.toAdd.injective; simp,
    fun b hb => (lev_mem (⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹)).2 fun φ _ => by simp only [map_mul, map_inv]; simp⟩
theorem elementaryAbelian_map {G : Type} [Group G] (r : Q →* G) {A B : Subgroup Q} (e : NodalCurveReduction.IsElementaryAbelianQuotient p A B) : NodalCurveReduction.IsElementaryAbelianQuotient p (A.map r) (B.map r) := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨⟨_, (e a ha).1, map_pow _ _ _⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨_, (e a ha).2 b hb, by simp⟩
variable [IsTopologicalGroup Q]
instance frattiniLevel_normal (l : ℕ) : (lev_S p l : Subgroup Q).Normal :=
  ⟨fun q hq g => lev_inv (MulAut.conj g).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) l q hq⟩
end
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem isOpen_frattini_and_relIndex_eq {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (H : Y.IsSurfaceSystemOf O x) : IsOpen (lev_F p O : Set Y.Q) ∧ (lev_F p O).relIndex O = p ^ (2 * h) := by
  obtain ⟨hO, z, -, hz⟩ := H
  obtain ⟨a, b⟩ := lev_idx z hz ((lev_F p O).subgroupOf O) fun q => lev_mem q
  refine ⟨?_, b⟩
  have : IsOpen (((lev_F p O).subgroupOf O).map O.subtype : Set Y.Q) := hO.isOpenMap_subtype_val _ a
  rwa [Subgroup.map_subgroupOf_eq_of_le (lev_le O)] at this
theorem isOpen_frattiniLevel (hS : SystemsCocyclesSecondHomology) (l : ℕ) : IsOpen ((lev_S p l : Subgroup Y.Q) : Set Y.Q) := by
  induction l with
  | zero => exact isOpen_univ
  | succ l ih =>
    obtain ⟨h, x, H⟩ := (hS p Y _).1 ih
    rw [frattiniLevel_succ]; exact (isOpen_frattini_and_relIndex_eq Y H).1
theorem finite_and_isPGroup_quotient_of_isOpen (N : Subgroup Y.Q) [N.Normal] (hN : IsOpen (N : Set Y.Q)) : Finite (Y.Q ⧸ N) ∧ IsPGroup p (Y.Q ⧸ N) := by
  obtain ⟨e, he⟩ := Y.pro ⟨N, hN⟩
  exact ⟨Nat.finite_of_card_ne_zero (ne_of_eq_of_ne he (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), IsPGroup.of_card he⟩
theorem lev_cof (U : OpenSubgroup Y.Q) : ∃ l, lev_S p l ≤ U.toSubgroup := by
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one U.isClopen U.one_mem
  obtain ⟨_, hP⟩ := finite_and_isPGroup_quotient_of_isOpen Y N.toSubgroup N.isOpen
  let f := QuotientGroup.mk' N.toSubgroup
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := (wellFounded_lt (α := Subgroup (Y.Q ⧸ N.toSubgroup))).has_min (Set.range fun l => (lev_S p l).map f) (Set.range_nonempty _)
  refine ⟨l, fun q hq => hN ?_⟩
  by_contra hc
  let O : Subgroup Y.Q := lev_S p l
  let k : O →* O.map f := f.subgroupMap O
  haveI : Nontrivial (O.map f) := ⟨k ⟨q, hq⟩, 1, fun e => hc ((QuotientGroup.eq_one_iff q).1 (congrArg Subtype.val e))⟩
  obtain ⟨φ, y, hy⟩ := lev_chr (hP.to_subgroup (O.map f))
  haveI : DiscreteTopology (Y.Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hk : IsLocallyConstant k := (IsLocallyConstant.iff_continuous _).2 ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  refine hl _ ⟨l + 1, rfl⟩ (lt_of_le_of_ne (Subgroup.map_mono (frattiniLevel_antitone l.le_succ)) fun e => hy ?_)
  obtain ⟨a, ha, e'⟩ := e.ge y.2
  rw [frattiniLevel_succ] at ha
  obtain rfl : k ⟨a, lev_le _ ha⟩ = y := Subtype.ext e'
  exact (lev_mem ⟨a, lev_le _ ha⟩).1 ha (φ.comp k) (hk.comp φ)
end

theorem j_lev : SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), FrattiniSeriesExists p Y.Q (tp Y.a) (tp Y.b) := by
  intro hS p _ Y _
  have hp : p.Prime := Fact.out
  have ho := isOpen_frattiniLevel Y hS
  choose h x H using fun l => (hS p Y _).1 (ho l)
  have hh := fun l => ((hS p Y _).2 _ _ (H l)).1
  have hi : ∀ l, (lev_S p (l + 1) : Subgroup Y.Q).relIndex (lev_S p l) = p ^ (2 * h l) := fun l => frattiniLevel_succ (p := p) (Q := Y.Q) l ▸ (isOpen_frattini_and_relIndex_eq Y (H l)).2
  have hr : ∀ l, (2 * h (l + 1) - 2 : ℤ) = p ^ (2 * h l) * (2 * h l - 2) := fun l => by
    have a := hh (l + 1)
    have b := hh l
    rw [← Subgroup.relIndex_mul_index (frattiniLevel_antitone l.le_succ), hi, mul_assoc] at a
    generalize (lev_S p l : Subgroup Y.Q).index * (Y.g - 1) = n at a b
    have b' : (h l : ℤ) = n + 1 := by exact_mod_cast b
    rw [a]; push_cast; rw [b']; ring
  have hf := fun l => finite_and_isPGroup_quotient_of_isOpen Y _ (ho l)
  refine ⟨fun l => Y.Q ⧸ lev_S p (l + 2), inferInstance, fun l => @Fintype.ofFinite _ (hf _).1, fun l => QuotientGroup.mk' _, fun l => h (l + 2), fun l => x (l + 2),
    ⟨⟨fun l => ⟨QuotientGroup.mk'_surjective _, ?_⟩, fun N => ?_⟩, fun l => ⟨⟨QuotientGroup.mk'_surjective _, ?_, ?_, ?_, hp, Y.odd, (hf _).1, (hf _).2, ?_,
      (lev_S p (l + 1)).map (QuotientGroup.mk' _), (lev_S p l).map (QuotientGroup.mk' _), 2 * h (l + 1), 2 * h l,
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _), Subgroup.map_mono (frattiniLevel_antitone l.le_succ), ?_, elementaryAbelian_map _ (frattiniLevel_succ (p := p) (Q := Y.Q) l ▸ elementaryAbelian_frattini_quotient _), ?_, ?_, ?_, ?_⟩,
      fun κ hκ q => ?_, ?_⟩⟩, fun l => ?_⟩
  · rw [QuotientGroup.ker_mk']; exact ho _
  · obtain ⟨l, hl⟩ := lev_cof Y N
    refine eventually_atTop.2 ⟨l, fun m hm => ?_⟩
    rw [QuotientGroup.ker_mk']
    exact (frattiniLevel_antitone (by omega)).trans hl
  · rw [QuotientGroup.ker_mk']; exact ho _
  · rw [QuotientGroup.ker_mk']; exact (H _).2
  · rw [QuotientGroup.ker_mk']; exact hh _
  · obtain ⟨-, z, -, hz, -⟩ := H (l + 2)
    beta_reduce
    omega
  · have := elementaryAbelian_map (QuotientGroup.mk' (lev_S p (l + 2))) (elementaryAbelian_frattini_quotient (p := p) (lev_S p (l + 1) : Subgroup Y.Q))
    rwa [← frattiniLevel_succ, QuotientGroup.map_mk'_self] at this
  · rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', hi]
  · rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', ← Subgroup.relIndex_mul_relIndex _ _ _ (frattiniLevel_antitone (l + 1).le_succ) (frattiniLevel_antitone l.le_succ), hi, hi, pow_add]
  · exact_mod_cast hr (l + 1)
  · exact_mod_cast hr l
  · simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨fun e => ?_, lev_inv κ.toMonoidHom hκ _ q⟩
    simpa using lev_inv κ.symm.toMonoidHom (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) hκ) _ _ e
  · simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    rw [QuotientGroup.ker_mk', frattiniLevel_succ (l + 2)]
    exact lev_mem
  · rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']; exact frattiniLevel_antitone (by omega)
end ProPGrothendieck.SurfaceActionLimitTower.J
