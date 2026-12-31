import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FrattiniLevels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.J Classical
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem mem_frattini_iff_forall_zmod_character {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (x : P) : x ∈ frattini P ↔ ∀ φ : P →* Multiplicative (ZMod p), φ x = 1 := by
  refine ⟨fun hx φ => ?_, fun h => ?_⟩
  · haveI : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by simpa using (Fact.out : p.Prime)⟩
    rcases ((frattini P).map φ).eq_bot_or_eq_top_of_prime_card with e | e
    · exact Subgroup.mem_bot.1 (e.le ⟨x, hx, rfl⟩)
    · have := Subgroup.comap_map_eq φ (frattini P)
      rw [e, Subgroup.comap_top, sup_comm] at this
      exact (frattini_nongenerating this.symm).ge (Subgroup.mem_top x)
  · simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_setOf_eq]
    intro M hM
    haveI := hP.isNilpotent
    haveI : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hM
    haveI : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
    obtain ⟨φ, y, hy⟩ := lev_chr (hP.to_quotient M)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M y
    have a : M ≤ (φ.comp (QuotientGroup.mk' M)).ker := fun m hm => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).2 hm, map_one]
    rcases a.eq_or_lt with e | e
    · exact e.ge (h _)
    · exact (hy ((hM.2 _ e).ge (Subgroup.mem_top y))).elim

theorem isLocallyConstant_of_isOpen_ker₂ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (f : G →* H) (h : IsOpen (f.ker : Set G)) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_isOpen_fiber_apply).2 fun a => ?_
  convert h.preimage (continuous_const.mul continuous_id : Continuous fun x : G => a⁻¹ * x) using 1
  ext x
  simpa [inv_mul_eq_one] using eq_comm

theorem mem_level_one_iff_forall_hom_zmod {Q : Type} [Group Q] [TopologicalSpace Q] (q : Q) : q ∈ lev_S p 1 ↔ ∀ φ : Q →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1 := by
  refine (lev_mem (O := ⊤) ⟨q, trivial⟩).trans ⟨fun h φ hφ => h (φ.comp (Subgroup.subtype _)) (hφ.comp_continuous continuous_subtype_val), fun h φ hφ => ?_⟩
  exact h (φ.comp Subgroup.topEquiv.symm.toMonoidHom) (hφ.comp_continuous (continuous_id.subtype_mk _))

variable (Y : ClosedProPSurfaceGroup p)
theorem map_lev_S_one_le_frattini (U : Subgroup Y.Q) [U.Normal] (hU : IsOpen (U : Set Y.Q)) : (lev_S p 1).map (QuotientGroup.mk' U) ≤ frattini (Y.Q ⧸ U) := by
  obtain ⟨_, hP⟩ := finite_and_isPGroup_quotient_of_isOpen Y U hU
  rintro _ ⟨q, hq, rfl⟩
  refine (mem_frattini_iff_forall_zmod_character hP _).2 fun φ => (mem_level_one_iff_forall_hom_zmod q).1 hq (φ.comp (QuotientGroup.mk' U)) ((isLocallyConstant_of_isOpen_ker₂ _ ?_).comp φ)
  rwa [QuotientGroup.ker_mk']

theorem frattini_eq_map_lev_S_one (U : Subgroup Y.Q) [U.Normal] (hU : IsOpen (U : Set Y.Q)) (h : U ≤ lev_S p 1) : frattini (Y.Q ⧸ U) = (lev_S p 1).map (QuotientGroup.mk' U) := by
  obtain ⟨_, hP⟩ := finite_and_isPGroup_quotient_of_isOpen Y U hU
  refine le_antisymm (fun x hx => ?_) (map_lev_S_one_le_frattini Y U hU)
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective U x
  exact ⟨q, (mem_level_one_iff_forall_hom_zmod q).2 fun φ hφ => (mem_frattini_iff_forall_zmod_character hP _).1 hx (QuotientGroup.lift U φ fun u hu => (mem_level_one_iff_forall_hom_zmod u).1 (h hu) φ hφ), rfl⟩

theorem exists_openNormalSubgroup_subset {W : Set Y.Q} (hW : IsOpen W) (h : (1 : Y.Q) ∈ W) : ∃ U : OpenNormalSubgroup Y.Q, (U : Set Y.Q) ⊆ W := by
  obtain ⟨V, v1, v2, v3⟩ := compact_exists_isClopen_in_isOpen hW h
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one v1 v2
  exact ⟨N, hN.trans v3⟩

theorem eq_top_of_sup_eq_top_of_le_lev_S_one (N D : Subgroup Y.Q) (h : N ≤ lev_S p 1) (hD : IsClosed (D : Set Y.Q)) (e : D ⊔ N = ⊤) : D = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  by_contra hx
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_subset Y (hD.isOpen_compl.preimage (continuous_const.mul continuous_id : Continuous fun y : Y.Q => x * y)) (by simpa using hx)
  obtain ⟨_, -⟩ := finite_and_isPGroup_quotient_of_isOpen Y U.toSubgroup U.isOpen
  have a : D.map (QuotientGroup.mk' U.toSubgroup) = ⊤ := frattini_nongenerating (eq_top_iff.2 (by
    rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective U.toSubgroup), ← e, Subgroup.map_sup]
    exact sup_le_sup_left ((Subgroup.map_mono h).trans (map_lev_S_one_le_frattini Y _ U.isOpen)) _))
  obtain ⟨d, hd, e'⟩ := a.ge (Subgroup.mem_top (QuotientGroup.mk' U.toSubgroup x))
  have := hU (QuotientGroup.eq.1 e'.symm)
  simp at this
  exact this hd

theorem exists_openSubgroup_hom_ne_one (hS : SystemsCocyclesSecondHomology) (d : Y.Q) (hd : d ≠ 1) : ∃ (N : OpenSubgroup Y.Q) (h : d ∈ N) (l : N →* Multiplicative ℤ_[p]), Continuous l ∧ l ⟨d, h⟩ ≠ 1 := by
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_subset Y (isOpen_compl_singleton (x := d)) hd.symm
  obtain ⟨_, hP⟩ := finite_and_isPGroup_quotient_of_isOpen Y U.toSubgroup U.isOpen
  let f := QuotientGroup.mk' U.toSubgroup
  let C := Subgroup.zpowers (f d)
  have uo : U.toSubgroup ≤ C.comap f := fun u hu => by
    rw [Subgroup.mem_comap, show f u = 1 from (QuotientGroup.eq_one_iff u).2 hu]; exact one_mem _
  have hO : IsOpen (C.comap f : Set Y.Q) := Subgroup.isOpen_mono uo U.isOpen
  have dO : d ∈ C.comap f := Subgroup.mem_zpowers _
  let k : C.comap f →* C := f.subgroupComap C
  haveI : Nontrivial C := ⟨k ⟨d, dO⟩, 1, fun e => hU ((QuotientGroup.eq_one_iff d).1 (congrArg Subtype.val e)) rfl⟩
  obtain ⟨φ, ⟨_, n, rfl⟩, hy⟩ := lev_chr (hP.to_subgroup C)
  have h1 : φ (k ⟨d, dO⟩) ≠ 1 := fun e => hy ((map_zpow φ (k ⟨d, dO⟩) n).trans (by rw [e, one_zpow]))
  have hk : IsLocallyConstant k := isLocallyConstant_of_isOpen_ker₂ k (Subgroup.isOpen_mono (H₁ := U.toSubgroup.subgroupOf _)
    (fun u hu => Subtype.ext ((QuotientGroup.eq_one_iff u.1).2 hu)) (U.isOpen.preimage continuous_subtype_val))
  obtain ⟨h, x, -, z, -, hz⟩ := (hS p Y _).1 hO
  obtain ⟨t, -, -, -, t1, t2⟩ := lev_quo z hz
  have h2 : (t ⟨d, dO⟩).toAdd ≠ 0 := fun e => h1 ((t2 _).1 e (φ.comp k) (hk.comp φ))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
  haveI : CompactSpace (C.comap f) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hO).isCompact
  obtain ⟨ψ, c, -, c2, -, c4, c5⟩ := (cocyclesWithGivenValues_holds p h _ ℤ_[p] z 0 (Pi.single j 1) (exists_index_eq_prime_pow_of_isOpen Y _ hO) hz (by simp) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
      (by simp) (by simp [sy])).2
  have h6 : ∀ a, ψ a = 1 := fun a => by simpa [sub_eq_zero] using (c5 a).1
  let l : C.comap f →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun a => .ofAdd (c a)) fun a b => by simp [((c5 a).2.2 b).2, h6]
  refine ⟨⟨_, hO⟩, dO, l, continuous_ofAdd.comp c2, fun e => hj ?_⟩
  let m := (AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp l
  have hm : IsLocallyConstant m := isLocallyConstant_of_isOpen_ker₂ m (by
    convert (Metric.isOpen_ball (x := (0 : ℤ_[p])) (ε := 1)).preimage c2 using 1
    ext a
    change c a ∈ RingHom.ker PadicInt.toZMod ↔ _
    simp [PadicInt.ker_toZMod, PadicInt.not_isUnit_iff])
  have a := t1 m hm ⟨d, dO⟩
  have b : (fun i => (m (z i)).toAdd) = Pi.single j 1 := funext fun i => by
    change PadicInt.toZMod ((c ∘ z) i) = _
    rw [c4]; simp [Pi.single_apply, apply_ite]
  have e' : m ⟨d, dO⟩ = 1 := by
    have e1 : l ⟨d, dO⟩ = 1 := e
    rw [MonoidHom.comp_apply, e1, map_one]
  rw [b, e'] at a
  simpa using a.symm

theorem gq_of_sy : SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceGroupQuotientExists := by
  intro hS p _ Y
  refine ⟨?_, exists_openSubgroup_hom_ne_one Y hS⟩
  have hp : p.Prime := Fact.out
  have ho := isOpen_frattiniLevel Y hS
  choose h x H using fun l => (hS p Y _).1 (ho l)
  have hh := fun l => ((hS p Y _).2 _ _ (H l)).1
  have hi : ∀ l, (lev_S p (l + 1) : Subgroup Y.Q).relIndex (lev_S p l) = p ^ (2 * h l) := fun l => frattiniLevel_succ (p := p) (Q := Y.Q) l ▸ (isOpen_frattini_and_relIndex_eq Y (H l)).2
  have le : (lev_S p 2 : Subgroup Y.Q) ≤ lev_S p 1 := frattiniLevel_antitone one_le_two
  have i1 : (lev_S p 1 : Subgroup Y.Q).index = p ^ (2 * h 0) := (Subgroup.relIndex_top_right _).symm.trans (hi 0)
  have i2 : (lev_S p 2 : Subgroup Y.Q).index = p ^ (2 * h 1 + 2 * h 0) := by rw [← Subgroup.relIndex_mul_index le, hi, i1, pow_add]
  obtain ⟨n, hn⟩ : ∃ n, Y.g = n + 2 := ⟨Y.g - 2, by have := Y.sf.1; omega⟩
  have h0 : h 0 = n + 2 := by
    have := hh 0
    rw [show (lev_S p 0 : Subgroup Y.Q).index = 1 from Subgroup.index_top] at this
    omega
  have h1 : (h 1 : ℤ) = p ^ (2 * h 0) * (n + 1) + 1 := by
    have := hh 1
    rw [i1, show Y.g - 1 = n + 1 by omega] at this
    exact_mod_cast this
  have hf := finite_and_isPGroup_quotient_of_isOpen Y _ (ho 2)
  have fe := frattini_eq_map_lev_S_one Y _ (ho 2) le
  refine ⟨⟨⟨lev_S p 2, ho 2⟩, inferInstance⟩, ?_, fun D => eq_top_of_sup_eq_top_of_le_lev_S_one Y _ D le⟩
  change D1 p (Y.Q ⧸ lev_S p 2) ((lev_S p 2 : Subgroup Y.Q).index * (2 * Y.g - 2))
  refine ⟨hp, Y.odd, hf.1, hf.2, ?_, 2 * h 1, 2 * h 0, ?_, ?_, ?_, i2, ?_, ?_⟩
  · rw [i2]
    exact mul_pos (by exact_mod_cast pow_pos hp.pos _) (by omega)
  · have := elementaryAbelian_map (QuotientGroup.mk' (lev_S p 2)) (elementaryAbelian_frattini_quotient (p := p) (lev_S p 1 : Subgroup Y.Q))
    rwa [← frattiniLevel_succ, QuotientGroup.map_mk'_self, ← fe] at this
  · have := elementaryAbelian_map (QuotientGroup.mk' (lev_S p 2)) (elementaryAbelian_frattini_quotient (p := p) (⊤ : Subgroup Y.Q))
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at this
    rw [fe]; exact this
  · rw [fe, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk', hi]
  · rw [i2, hn]; push_cast; rw [h1]; ring
  · push_cast; rw [h1]
    generalize (p : ℤ) ^ (2 * h 0) = s
    rw [h0]; push_cast; ring
end ProPGrothendieck.CurveFamilyReduction
