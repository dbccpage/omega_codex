import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op)
variable {p : ℕ} [Fact p.Prime] {Q E G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group G] [TopologicalSpace G] {N : Subgroup Q}
theorem commute_of_mem_cyc₂ [T2Space Q] {c u v : Q} (a : u ∈ Cyc c) (b : v ∈ Cyc c) : u * v = v * u :=
  cyc_le_of_isClosed_of_mem (D := Subgroup.centralizer {u}) (Set.isClosed_centralizer _) (fun _ e => e ▸ (mul_inv_eq_iff_eq_mul.1 (conj_eq_self_of_mem_cyc a)).symm) b u rfl
theorem exists_commute_iff_mem_procyclic [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g n} {a b : Fin g → Q} {x : Fin n → Q} (h : IsHyperbolicProPPresentation p a b x) {w : Q} (o : w ≠ 1) : ∃ z, ∀ s, s * w = w * s ↔ s ∈ Cyc z := by
  obtain ⟨D, _, _, _, _, _, _, g', A, B, i, r, h1, h2, h3, h4⟩ : ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : IsTopologicalGroup D) (_ : CompactSpace D) (_ : T2Space D)
      (_ : TotallyDisconnectedSpace D) (g' : ℕ) (A B : Fin g' → (⊤ : Subgroup D)) (i : Q →* D) (r : D →* Q), ProP p D ∧ SurfSys p ⊤ g' A B ∧ Continuous r ∧ ∀ z, r (i z) = z := by
    obtain ⟨h, ⟨-, s⟩ | s⟩ := h
    · exact ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, g, _, _, .id Q, .id Q, h, isProPSurfaceGroup_surfaceSystem_top s, continuous_id, fun _ => rfl⟩
    · obtain ⟨D, _, _, _, _, _, _, A, B, i, _, r, _, _, d, -⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p Q g n a b x h s
      exact ⟨D, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, A, B, i, r, d.1, d.2.1, d.2.2.2.2.1, d.2.2.2.2.2.1⟩
  obtain ⟨m1, m2, -⟩ := NodalSurfaceGroup.malnormal_main p D g' A B h1 h2
  have o' : i w ≠ 1 := fun e => o (by rw [← h4 w, e, map_one])
  obtain ⟨c, c1, c2⟩ := m1 _ o'
  refine ⟨r c, fun s => ⟨fun e => ?_, fun m => commute_of_mem_cyc₂ m (h4 w ▸ CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem r h3 c2)⟩⟩
  exact h4 s ▸ CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem r h3 (m2 c (i s) _ c1 o' c2 (by rwa [← map_mul, e, map_mul, mul_inv_cancel_right]))
theorem totallyDisconnectedSpace_of_isOpenMap [CompactSpace Q] [TotallyDisconnectedSpace Q] [T2Space E] (m : Q →* E) (o : IsOpenMap m) (c : Continuous m) : TotallyDisconnectedSpace E := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => by_contra fun h => ?_⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((isOpen_compl_singleton (x := x)).preimage c) (by simpa using Ne.symm h)
  have ho : IsOpen (U.toSubgroup.map m : Set E) := o _ U.isOpen
  obtain ⟨u, hu, e⟩ := IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ (one_mem _) hx
  exact hU hu e
theorem hom_padicComplex_eq_one_of_mem_pResidual [CompactSpace N] (f : N →* Multiplicative ℂ_[p]) (c : Continuous f) (u : N) (m : u.1 ∈ Op p N) : f u = 1 := by
  refine Multiplicative.toAdd.injective (eq_of_forall_dist_le fun ε e => le_of_lt ?_)
  let B := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] e
  have o : IsOpen (B.toAddSubgroup.toSubgroup.comap f : Set N) := B.isOpen.preimage c
  have := Subgroup.quotient_finite_of_isOpen _ o
  refine (mem_pResidual_iff u).1 m (B.toAddSubgroup.toSubgroup.comap f) inferInstance o (IsPGroup.iff_card.1 fun g => ?_)
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective g
  have l : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).mul_const (f v).toAdd).eventually (B.isOpen.mem_nhds (by simp))).exists
  refine ⟨k, (QuotientGroup.mk_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 ?_)⟩
  change (f (v ^ p ^ k)).toAdd ∈ B
  simpa using (show _ * _ ∈ B from hk)
open scoped Classical in
def pullbackExtendByZero (q : N →* G) : (G → ℂ_[p]) →ₗ[ℂ_[p]] (Q → ℂ_[p]) where
  toFun ψ y := if h : y ∈ N then ψ (q ⟨y, h⟩) else 0
  map_add' _ _ := funext fun y => by by_cases h : y ∈ N <;> simp [h]
  map_smul' _ _ := funext fun y => by by_cases h : y ∈ N <;> simp [h]
section
variable (q : N →* G) (ψ : G → ℂ_[p])
omit [TopologicalSpace Q] [IsTopologicalGroup Q] [TopologicalSpace G]
theorem pullbackExtendByZero_coe (u : N) : pullbackExtendByZero q ψ u = ψ (q u) := dif_pos u.2
theorem pullbackExtendByZero_of_notMem {y} (h : y ∉ N) : pullbackExtendByZero q ψ y = 0 := dif_neg h
theorem pullbackExtendByZero_eigen (k : Q → Q) (h : ∀ y, k y ∈ N ↔ y ∈ N) (c : ℂ_[p]) (σ : padicAbsGaloisGroup p) (e : ∀ u v : N, v.1 = k u → ψ (q v) = c * σ • ψ (q u)) (y) : pullbackExtendByZero q ψ (k y) = c * σ • pullbackExtendByZero q ψ y := by
  by_cases m : y ∈ N
  · exact (pullbackExtendByZero_coe q ψ ⟨_, (h y).2 m⟩).trans ((e ⟨y, m⟩ _ rfl).trans (by rw [← pullbackExtendByZero_coe q ψ]))
  · rw [pullbackExtendByZero_of_notMem q ψ m, pullbackExtendByZero_of_notMem q ψ (mt (h y).1 m), show σ • (0 : ℂ_[p]) = 0 from smul_zero σ, mul_zero]
end
theorem level_hom_pullbackExtendByZero (o : IsOpen (N : Set Q)) {q : N →* G} (c : Continuous q) {ψ : G → ℂ_[p]} (c' : Continuous ψ) (a : ∀ u v, ψ (u * v) = ψ u + ψ v) : IsZeroExtendedHom N (pullbackExtendByZero q ψ) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun _ => pullbackExtendByZero_of_notMem q ψ, fun x m y n => (pullbackExtendByZero_coe q ψ (⟨x, m⟩ * ⟨y, n⟩)).trans (by rw [map_mul, a, ← pullbackExtendByZero_coe q ψ, ← pullbackExtendByZero_coe q ψ])⟩
  by_cases m : y ∈ N
  · exact (continuousOn_iff_continuous_domRestrict.2 ((c'.comp c).congr fun u => (pullbackExtendByZero_coe q ψ u).symm)).continuousAt (o.mem_nhds m)
  · exact (continuousOn_const.congr fun _ => pullbackExtendByZero_of_notMem q ψ).continuousAt ((N.isClosed_of_isOpen o).isOpen_compl.mem_nhds m)
variable [CompactSpace Q] [CompactSpace E] [T2Space E] {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j) {κ : E →* MulAut Q} (kj : ∀ e x, j (κ e x) = e * j x * e⁻¹)
include jc ji kj
omit [IsTopologicalGroup Q] [CompactSpace E] in
theorem continuous_action_uncurry₂ : Continuous fun z : E × Q => κ z.1 z.2 := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, kj]; fun_prop)
theorem eventually_exists_conjugator_mem_level (R : OpenSubgroup E) (jR : ∀ d, j d ∈ R → d ∈ N) {y} (h : HasFiniteOrbitUnder κ Set.univ y) : ∀ᶠ e in 𝓝 (1 : E), ∃ d ∈ N, ∀ v ∈ Cyc y, d⁻¹ * κ e v * d ∈ Cyc y := by
  have k := continuous_action_uncurry₂ jc ji kj
  have k1 : ∀ e, κ e y ∈ Cyc y → ∀ v ∈ Cyc y, κ e v ∈ Cyc y := fun e m v a => cyc_le_cyc_of_mem₄ m (map_mem_cyc_map₄ (κ e) (k.comp (Continuous.prodMk_right e)) a)
  have k2 : ∀ d e v, κ (j d * e) v = d * κ e v * d⁻¹ := fun d e v => ji (by simp [kj, mul_assoc])
  let M : Submonoid E := ⟨⟨{e | κ e y ∈ Cyc y}, fun {a b} x z => show κ _ y ∈ _ by rw [map_mul]; exact k1 a x _ z⟩, by simpa using self_mem_cyc₇ y⟩
  have c : IsClosed (M : Set E) := (isClosed_cyc y).preimage (k.comp (Continuous.prodMk_left y))
  let A : Subgroup E := ⟨M, fun {a} x => closure_minimal (Set.range_subset_iff.2 (M.pow_mem x)) c ((closure_range_zpow_eq_pow a).le (subset_closure ⟨-1, zpow_neg_one a⟩))⟩
  obtain ⟨F, _, _, _, _, f, f1, f2, f3⟩ := mvQ (N := j.range) ⟨by rintro _ ⟨d, rfl⟩ e; exact ⟨_, kj e d⟩⟩ (isCompact_range jc).isClosed
  obtain ⟨U, u⟩ := h
  have o := isOpen_image_inter_of_isOpen_map f1 (A := A) c (Subgroup.isOpen_mono (H₁ := U.toSubgroup.map f) (by
    rintro _ ⟨e, m, rfl⟩
    obtain ⟨d, w⟩ := u e m trivial
    refine ⟨j d⁻¹ * e, show κ (j d⁻¹ * e) y ∈ Cyc y from ?_, by rw [map_mul, show f (j d⁻¹) = 1 from f3.ge ⟨_, rfl⟩, one_mul]⟩
    simpa [k2, mul_assoc, -map_mul, -map_inv] using map_mem_cyc_map₄ (MulAut.conj d⁻¹) (continuous_mulAut_conj₅ _) w)
    ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (f1.isClosedMap.isQuotientMap f1 f2)).isOpenMap _ U.isOpen)) R.isOpen
  filter_upwards [(o.preimage f1).mem_nhds ⟨1, ⟨A.one_mem, R.one_mem⟩, rfl⟩, R.isOpen.mem_nhds R.one_mem] with e ⟨a, ⟨a1, a2⟩, a3⟩ m
  obtain ⟨d, w⟩ := f3.le (show e * a⁻¹ ∈ f.ker by simp [a3])
  refine ⟨d, jR d (w ▸ mul_mem m (inv_mem a2)), fun v b => ?_⟩
  rw [← eq_mul_inv_iff_mul_eq.1 w, k2]
  simpa [mul_assoc] using k1 a a1 v b
end ProPGrothendieck.MarkedSurfaceGroups
