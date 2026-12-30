import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.ProPResidual
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up QuotientKernel ListsCuspDoubleCosets Img)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
variable {p : ℕ} [Fact p.Prime]
theorem isPGroup_zpowers_of_pow_eq_one {H : Type} [Group H] {a : H} {k : ℕ} (h : a ^ p ^ k = 1) : IsPGroup p (Subgroup.zpowers a) := by
  rintro ⟨_, m, rfl⟩
  exact ⟨k, Subtype.ext (show (a ^ m) ^ p ^ k = 1 by rw [← zpow_natCast, zpow_comm, zpow_natCast, h, one_zpow])⟩
theorem sylow_exists_isPGroup_conj_mem_and_mem {H : Type} [Group H] [Finite H] {a b : H} {k j : ℕ} (ha : a ^ p ^ k = 1) (hb : b ^ p ^ j = 1) : ∃ (g : H) (P : Subgroup H), IsPGroup p P ∧ g * a * g⁻¹ ∈ P ∧ b ∈ P := by
  obtain ⟨P, u⟩ := (isPGroup_zpowers_of_pow_eq_one ha).exists_le_sylow
  obtain ⟨P', v⟩ := (isPGroup_zpowers_of_pow_eq_one hb).exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H P P'
  exact ⟨g, _, (g • P).2, ⟨a, u (Subgroup.mem_zpowers a), rfl⟩, v (Subgroup.mem_zpowers b)⟩
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem torsionFree_and_centralizer_procyclic {g n : ℕ} {a b : Fin g → G} {x : Fin n → G} (h : IsHyperbolicProPPresentation p a b x) : (∀ (u : G) k, 0 < k → u ^ k = 1 → u = 1) ∧ ∀ d : G, d ≠ 1 → ∃ w, ∀ s, s * d * s⁻¹ = d → s ∈ Cyc w := by
  have K : ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] g (A B : Fin g → (⊤ : Subgroup D)), ProP p D → SurfSys p ⊤ g A B →
      (∀ (u : D) k, 0 < k → u ^ k = 1 → u = 1) ∧ ∀ d : D, d ≠ 1 → ∃ w, ∀ s, s * d * s⁻¹ = d → s ∈ Cyc w := fun D _ _ _ _ _ _ g A B P S => ⟨torsion_eq_one_of_pow_eq_one_of_surfSys p P S, fun d o => by
    obtain ⟨m1, m2, -⟩ := NodalSurfaceGroup.malnormal_main p D g A B P S
    obtain ⟨w, u, v⟩ := m1 d o
    exact ⟨w, fun s e => m2 w s d u o v (e.symm ▸ v)⟩⟩
  rcases h.2 with ⟨-, s⟩ | s
  · exact K G g _ _ h.1 (surfaceSystem_top_of_isProPSurfaceGroup s)
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p G g n a b x h.1 s
  obtain ⟨k1, k2⟩ := K D _ A B hD.1 hD.2.1
  have ri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  refine ⟨fun u k o e => by rw [← ri u, k1 (i u) k o (by rw [← map_pow, e, map_one]), map_one], fun d o => ?_⟩
  obtain ⟨w, e⟩ := k2 (i d) fun z => o (by rw [← ri d, z, map_one])
  exact ⟨r w, fun s f => ri s ▸ grp_map_mem r hD.2.2.2.2.1 (e (i s) (by rw [← map_inv, ← map_mul, ← map_mul, f]))⟩
theorem exists_padicInt_power_map (hP : ProP p G) (w : G) : ∃ e : ℤ_[p] → G, (∀ n : ℕ, e n = w ^ n) ∧ (∀ x ∈ Cyc w, ∃ u, e u = x) ∧ ∀ u v, e (u * v) ∈ Cyc (e u) := by
  obtain ⟨e, c, rfl, h⟩ := exists_padicInt_hom_range_cyc p hP w
  refine ⟨fun u => e (.ofAdd u), fun n => by rw [← map_pow, ← ofAdd_nsmul, nsmul_one], fun x m => (h x).1 m, fun u v => ?_⟩
  simpa [padicMulHom_apply₂] using padicInt_hom_mem_cyc p (e.comp (padicMulHom p u)) (c.comp (padicMulHom_cont p u)) (.ofAdd v)
theorem mem_cyc_or_mem_cyc_pow (hP : ProP p G) {t w : G} (h : t ∈ Cyc w) : w ∈ Cyc t ∨ t ∈ Cyc (w ^ p) := by
  obtain ⟨e, a, b, c⟩ := exists_padicInt_power_map hP w
  obtain ⟨u, rfl⟩ := b t h
  by_cases o : IsUnit u
  · exact .inl (by simpa [show e 1 = w by simpa using a 1] using c u ↑o.unit⁻¹)
  · obtain ⟨v, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd u).1 (PadicInt.not_isUnit_iff.1 o)
    exact .inr (a p ▸ c p v)
theorem mem_procyclic_pow_of_not_dvd (hP : ProP p G) (w : G) {m : ℕ} (h : ¬ p ∣ m) : w ∈ Cyc (w ^ m) := by
  obtain ⟨e, a, -, c⟩ := exists_padicInt_power_map hP w
  have o : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))
  simpa [show e 1 = w by simpa using a 1, a] using c m ↑o.unit⁻¹
theorem eq_one_of_mem_procyclic_pow_prime (hP : ProP p G) {w : G} (h : w ∈ Cyc (w ^ p)) : w = 1 := by
  by_contra o
  obtain ⟨N, a, b, c⟩ := exists_open_normal_not_mem_of_ne_one o
  obtain ⟨k, e⟩ := hP N a b
  obtain ⟨m, f⟩ := mk_mem_zpowers_mk_of_mem_cyc N a h
  have f : ((w : G ⧸ N) ^ p) ^ m = w := f
  have : ∀ j : ℕ, ((w : G ⧸ N) ^ p ^ j) ^ m ^ j = w := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, pow_mul, zpow_mul, ← zpow_natCast _ p, zpow_comm _ (p : ℤ), ih, zpow_natCast, f]
  refine c ((QuotientGroup.eq_one_iff w).1 ?_)
  rw [← this k, ← e, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (N.pow_index_mem w), one_zpow]
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {N : Subgroup Q} {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q}
set_option linter.unusedSectionVars false
theorem continuous_mulAut_conj₆ (f : Q) : Continuous (MulAut.conj f) := (continuous_const.mul continuous_id).mul continuous_const
theorem conjSubgroup_procyclic_eq (f c : Q) : cj f (Cyc c) = Cyc (f * c * f⁻¹) := procyclic_map_of_continuous (MulAut.conj f).toMonoidHom (continuous_mulAut_conj₆ f) c
theorem normal_of_isOpenCharacteristicSubgroup (h : IsOpenCharacteristicSubgroup N) : N.Normal := ⟨fun u m f => h.2 (MulAut.conj f) (continuous_mulAut_conj₆ f) u m⟩
theorem isOpenCharacteristicSubgroup_inf {M : Subgroup Q} (h : IsOpenCharacteristicSubgroup N) (k : IsOpenCharacteristicSubgroup M) : IsOpenCharacteristicSubgroup (N ⊓ M) := ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩
theorem exists_characteristic_subset_of_isOpen (h : IsHyperbolicProfinitePresentation a b x) {W : Set Q} (o : IsOpen W) (m : 1 ∈ W) : ∃ N : Subgroup Q, IsOpenCharacteristicSubgroup N ∧ (N : Set Q) ⊆ W := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  have := QuotientGroup.discreteTopology M.isOpen
  have : Finite {t : Q →* Q ⧸ M.toSubgroup // IsLocallyConstant t} := .of_injective (fun t => (t.1 ∘ a, t.1 ∘ b, t.1 ∘ x)) fun t t' e => by
    simp only [Prod.mk.injEq] at e
    refine Subtype.ext ((h.2.2 _ (t.1 ∘ a) (t.1 ∘ b) (t.1 ∘ x) ?_).unique ⟨t.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ ⟨t'.2, congrFun e.1.symm, congrFun e.2.1.symm, congrFun e.2.2.symm⟩)
    simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using congrArg t.1 h.2.1
  refine ⟨⨅ t : {t : Q →* Q ⧸ M.toSubgroup // IsLocallyConstant t}, t.1.ker, ⟨?_, fun k c u m => Subgroup.mem_iInf.2 fun t =>
    Subgroup.mem_iInf.1 m ⟨t.1.comp k.toMonoidHom, t.2.comp_continuous c⟩⟩, fun u m => hM ((QuotientGroup.eq_one_iff u).1
      (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩))⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun t => t.2 {1}
theorem auxiliary_compat (o : IsOpen (N : Set Q)) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {q : N →* G} (h : Up p N q) (u : N) :
    ((Cyc (q u)).comap q).map N.subtype = Cyc u.1 ⊔ Op p N := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen o).isCompact
  rw [← procyclic_map_of_continuous q h.1, Subgroup.comap_map_eq, Subgroup.map_sup, procyclic_map_of_continuous N.subtype continuous_subtype_val, ← Nq_eq_pResidual h]; rfl
theorem pResidual_comap_eq_of_isPGroup [N.Normal] (o : IsOpen (N : Set Q)) {P : Subgroup (Q ⧸ N)} (h : IsPGroup p P) : N ≤ P.comap (QuotientGroup.mk' N) ∧ Op p (P.comap (QuotientGroup.mk' N)) = Op p N := by
  have := N.quotient_finite_of_isOpen o
  have l : N ≤ P.comap (QuotientGroup.mk' N) := fun u m => show (u : Q ⧸ N) ∈ P from (QuotientGroup.eq_one_iff u).2 m ▸ one_mem P
  obtain ⟨k, e⟩ := IsPGroup.iff_card.1 h
  refine ⟨l, pResidual_eq_of_relIndex_pow l o inferInstance (a := k) ?_⟩
  have := Subgroup.relIndex_ker (P.comap (QuotientGroup.mk' N)) (QuotientGroup.mk' N)
  rwa [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N), e] at this
theorem maxCyclic_cyclicTraceOnLevel_mark (hp : p ≠ 2) (h : IsHyperbolicProfinitePresentation a b x) (c : IsOpenCharacteristicSubgroup N) (i : Fin n) (f : Q) : Mx p N (CyclicTraceOnLevel p N f (x i)) := by
  obtain ⟨G, _, _, _, _, _, _, q, g₁, n₁, a₁, b₁, y, cb, tb, hq, pp, -, l, im, -⟩ := exists_maxProPQuotient_hyperbolic_type p h c.1
  obtain ⟨j, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := l i f
  have m := grp_cusp_max p hp pp.1 (pp.2.resolve_left fun o => j.pos.ne' o.1) j
  rw [← im j ⟨_, cu_mem_of_isOpen c.1 _ _⟩ rfl] at m
  refine ⟨G, _, _, ‹_›, ‹_›, q, _, hq, ProPGrothendieck.SurfaceActionWeightCriterion.maxCyc_conj (q ⟨u, hu⟩) m, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul, auxiliary_compat c.1 hq]
  show _ = Cyc (u * _ * u⁻¹) ⊔ _
  rw [← conjSubgroup_procyclic_eq, procyclic_cuspElement_eq_inf c.1, cj_inf_distrib, cj_eq_self_of_mem hu, ← conjSubgroup_procyclic_eq, ← cj_mul_left, CyclicTraceOnLevel, cj_mul_left _ z, cj_eq_self_of_mem hz]
variable {y : Q} (hy : Tendsto (fun k : ℕ => y ^ p ^ k) atTop (𝓝 1))
include hy
theorem exists_pow_pow_mem_of_isOpen (o : IsOpen (N : Set Q)) : ∃ k, y ^ p ^ k ∈ N := (hy.eventually (o.mem_nhds N.one_mem)).exists
theorem mem_of_procyclic_inf_le_pResidual (h : IsHyperbolicProfinitePresentation a b x) (c : IsOpenCharacteristicSubgroup N) (l : Cyc y ⊓ N ≤ Op p N) : y ∈ N := by
  have := normal_of_isOpenCharacteristicSubgroup c
  obtain ⟨k, m⟩ := exists_pow_pow_mem_of_isOpen hy c.1
  obtain ⟨le, e⟩ := pResidual_comap_eq_of_isPGroup c.1 (isPGroup_zpowers_of_pow_eq_one (a := (y : Q ⧸ N)) (k := k) ((QuotientGroup.eq_one_iff (y ^ p ^ k)).2 m))
  obtain ⟨G, _, _, _, _, _, _, q, g₁, n₁, a₁, b₁, y', cb, tb, hq, pp, -⟩ := exists_maxProPQuotient_hyperbolic_type p h (Subgroup.isOpen_mono le c.1)
  refine pResidual_le (e.le ((maxProPQuotient_eq_one_iff_mem_pResidual hq ⟨y, Subgroup.mem_zpowers _⟩).1 ((torsionFree_and_centralizer_procyclic pp).1 _ (p ^ k) (NeZero.pos _) ?_)))
  rw [← map_pow, maxProPQuotient_eq_one_iff_mem_pResidual hq]
  exact e.ge (l ⟨pow_mem (self_mem_procyclic y) _, m⟩)
theorem exists_conj_mem_procyclic_sup_level (h : IsHyperbolicProfinitePresentation a b x) (c : IsOpenCharacteristicSubgroup N) (yN : y ∉ N) {v : Q} (mx : Mx p ⊤ (Cyc v ⊔ Op p ⊤)) (l : Cyc y ⊓ N ≤ Cyc v ⊔ Op p N) : ∃ s, s * y * s⁻¹ ∈ Cyc v ⊔ N := by
  have := normal_of_isOpenCharacteristicSubgroup c
  have := pResidual_normal (p := p) (N := N)
  have := N.quotient_finite_of_isOpen c.1
  obtain ⟨d, d1, d2⟩ := SetLike.not_le_iff_exists.1 fun o => yN (mem_of_procyclic_inf_le_pResidual hy h c o)
  let Z := (Subgroup.centralizer {(d : Q ⧸ Op p N)}).comap (QuotientGroup.mk' _)
  have zm : ∀ t, d ∈ Cyc t ⊔ Op p N → t ∈ Z := fun t m => by
    obtain ⟨e, e1, o, o1, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    rw [QuotientGroup.mk_mul_of_mem _ o1]
    exact congrArg QuotientGroup.mk (grp_cyc_comm (self_mem_procyclic t) e1)
  let r := ((QuotientGroup.mk' N).comp Z.subtype).rangeRestrict
  obtain ⟨k, m⟩ := exists_pow_pow_mem_of_isOpen hy c.1
  obtain ⟨j, e, e1, e2⟩ := Nat.exists_eq_pow_mul_and_not_dvd N.index_ne_zero_of_finite p (Fact.out : p.Prime).ne_one
  obtain ⟨s, P, pg, u1, u2⟩ := sylow_exists_isPGroup_conj_mem_and_mem (p := p) (a := r ⟨y, zm y (Subgroup.mem_sup_left d1.1)⟩) (b := r (⟨v, zm v (l d1)⟩ ^ e)) (k := k) (j := j)
    (Subtype.ext ((QuotientGroup.eq_one_iff (y ^ p ^ k)).2 m)) (Subtype.ext ((QuotientGroup.eq_one_iff ((v ^ e) ^ p ^ j)).2 (by rw [← pow_mul', ← e2]; exact N.pow_index_mem v)))
  obtain ⟨s, rfl⟩ := MonoidHom.rangeRestrict_surjective _ s
  obtain ⟨le, eo⟩ := pResidual_comap_eq_of_isPGroup c.1 (pg.map (Subgroup.subtype _))
  have m1 : s * y * s⁻¹ ∈ (P.map (Subgroup.subtype _)).comap (QuotientGroup.mk' N) := ⟨_, u1, rfl⟩
  have m2 : v ^ e ∈ (P.map (Subgroup.subtype _)).comap (QuotientGroup.mk' N) := ⟨_, u2, rfl⟩
  generalize (P.map (Subgroup.subtype _)).comap (QuotientGroup.mk' N) = V at le eo m1 m2
  have o := Subgroup.isOpen_mono le c.1
  obtain ⟨G, _, _, _, _, _, _, q, g₁, n₁, a₁, b₁, y', cb, tb, hq, pp, -⟩ := exists_maxProPQuotient_hyperbolic_type p h o
  obtain ⟨w, hw⟩ := (torsionFree_and_centralizer_procyclic pp).2 (q ⟨d, le d1.2⟩) fun z => d2 (eo.le ((maxProPQuotient_eq_one_iff_mem_pResidual hq _).1 z))
  have zw : ∀ t : V, t.1 ∈ Z → q t ∈ Cyc w := fun t m => hw _ (by
    rw [← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, maxProPQuotient_eq_one_iff_mem_pResidual hq, eo, ← QuotientGroup.eq_one_iff]
    show (t.1 : Q ⧸ Op p N) * d * (t.1 : Q ⧸ Op p N)⁻¹ * (d : Q ⧸ Op p N)⁻¹ = 1
    rw [show (t.1 : Q ⧸ Op p N) * d = d * t.1 from Subgroup.mem_centralizer_singleton_iff.1 m]; group)
  have w1 := zw ⟨_, m1⟩ (mul_mem (mul_mem s.2 (zm y (Subgroup.mem_sup_left d1.1))) (inv_mem s.2))
  have w2 := zw ⟨_, m2⟩ (pow_mem (zm v (l d1)) e)
  obtain ⟨F, _, _, _, _, q₀, z, h₀, mz, ez⟩ := mx
  obtain ⟨_, _, pr⟩ := maxProPQuotient_proP isOpen_univ h₀
  rw [← auxiliary_compat isOpen_univ h₀ ⟨v, trivial⟩] at ez
  replace ez := Subgroup.comap_injective h₀.2.1 (Subgroup.map_injective (Subgroup.subtype_injective _) ez)
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
  obtain ⟨φ, fc, hf⟩ := CurveSurfaceGroup.as_lift q (q₀.comp (Subgroup.inclusion le_top)) hq.1 hq.2.1 (h₀.1.comp (continuous_subtype_val.subtype_mk _))
    fun u e => (maxProPQuotient_eq_one_iff_mem_pResidual h₀ _).2 (pResidual_mono le_top ((maxProPQuotient_eq_one_iff_mem_pResidual hq u).1 e))
  have z1 : Cyc z ≤ Cyc (φ (q ⟨_, m2⟩)) := by
    rw [← ez, hf]
    have := mem_procyclic_pow_of_not_dvd pr (q₀ ⟨v, trivial⟩) e1
    rw [← map_pow] at this
    exact grp_le_of_mem this
  have z2 := z1.trans (grp_le_of_mem (grp_map_mem φ fc w2))
  refine ⟨s, (sup_le_sup (grp_le_of_mem (pow_mem (self_mem_procyclic v) e)) (eo.le.trans pResidual_le)) ((auxiliary_compat o hq ⟨_, m2⟩).le ⟨⟨_, m1⟩, grp_le_of_mem ((mem_cyc_or_mem_cyc_pow pp.1 w2).resolve_right fun t => ?_) w1, rfl⟩)⟩
  have := grp_le_of_mem (grp_map_mem φ fc t) (z1 (mz.2 _ z2 (self_mem_procyclic _)))
  rw [map_pow] at this
  rw [eq_one_of_mem_procyclic_pow_prime pr this] at z2
  exact mz.1 (eq_one_of_mem_cyc_one₂ (z2 (self_mem_procyclic z)))
omit hy in
theorem auxiliary_statement_holds₅ : ProPElementInTraceAtAllLevels := by
  intro p _ Q I _ _ _ _ _ _ _ g n a b x c y hp h
  refine ⟨fun N i f k => maxCyclic_cyclicTraceOnLevel_mark hp h k i f, fun mx hy => ⟨fun o => ?_, fun H => ?_⟩⟩
  · obtain ⟨N₀, k, l⟩ := exists_characteristic_subset_of_isOpen h (isOpen_compl_singleton (x := y)) o.symm
    exact ⟨N₀, k, fun N le k' m => l (le (mem_of_procyclic_inf_le_pResidual hy h k' m)) rfl⟩
  by_contra! ne
  have top : IsOpenCharacteristicSubgroup (⊤ : Subgroup Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have cl : IsClosed (⋃ i, (fun w : Q × Q => w.1 * w.2 * w.1⁻¹) '' (Set.univ ×ˢ (Cyc (c i) : Set Q))) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)).isClosed
  obtain ⟨N, k, l⟩ := exists_characteristic_subset_of_isOpen h (cl.isOpen_compl.preimage (continuous_const_mul y)) fun m => by
    obtain ⟨i, w, u, e⟩ := Set.mem_iUnion.1 m
    exact ne i w.1 ((e.trans (mul_one y)) ▸ mul_mul_inv_mem_conjSubgroup w.1 u.2)
  have := normal_of_isOpenCharacteristicSubgroup k
  obtain ⟨i, f, t⟩ := H N k
  obtain ⟨s, m⟩ := exists_conj_mem_procyclic_sup_level hy h k (fun m => l (inv_mem m) (Set.mem_iUnion.2 ⟨i, 1, ⟨trivial, one_mem _⟩, by simp⟩)) (v := f * c i * f⁻¹)
    (by simpa only [CyclicTraceOnLevel, inf_top_eq, conjSubgroup_procyclic_eq] using mx ⊤ i f top) (t.trans (sup_le_sup_right (inf_le_left.trans (conjSubgroup_procyclic_eq ..).le) _))
  obtain ⟨u, u1, o, o1, e⟩ := Subgroup.mem_sup_of_normal_right.1 m
  rw [← conjSubgroup_procyclic_eq, mem_cj_iff] at u1
  refine l (this.conj_mem' _ (inv_mem o1) s) (Set.mem_iUnion.2 ⟨i, (s⁻¹ * f, _), ⟨trivial, u1⟩, ?_⟩)
  rw [← eq_mul_inv_iff_mul_eq] at e
  simp only [e]; group
end ProPGrothendieck.MarkedSurfaceGroups
