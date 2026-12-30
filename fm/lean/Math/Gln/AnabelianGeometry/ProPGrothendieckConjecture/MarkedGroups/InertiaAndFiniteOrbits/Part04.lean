import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConjugatorNearOne

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
theorem finiteOrbit_le_pResidual_or_cyclicTraceOnLevel (lv : GroupOfLevel) (rv : LocalConverseWeights) : AA fun p _ Q _ _ _ _ _ _ j κ r => ∀ g n (a b : Fin g → Q) (x : Fin n → Q), IsHyperbolicProfinitePresentation a b x → ActsOnMarksAsRootsOfUnity x j (r ·) → ActsAsOnCurve p κ r Set.univ Set.univ (MarkInertiaGroups x) → ∀ N, IsOpenCharacteristicSubgroup N →
    (∀ F : Q → ℂ_[p], IsZeroExtendedHom N F → F ∈ Submodule.span ℂ_[p] {ψ | IsZeroExtendedHom N ψ ∧ ∃ m ≤ 1, ∀ᶠ e in 𝓝 1, ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ y}) ∧
    (∃ ψ : Q → ℂ_[p], IsZeroExtendedHom N ψ ∧ ψ ≠ 0 ∧ ∀ᶠ e in 𝓝 1, ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * r e • ψ y) ∧
    ∀ y, HasFiniteOrbitUnder κ Set.univ y → Cyc y ⊓ N ≤ Op p N ∨ ∃ i f, Cyc y ⊓ N ≤ CyclicTraceOnLevel p N f (x i) := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r p2 jc ji rc ro rj kj ri g n a b x pa ma ⟨k, fd, fc⟩ N cr
  obtain ⟨G, E₁, _, _, _, _, _, _, _, _, _, _, _, q, R, j₁, κ₁, m, g₁, n₁, a₁, b₁, y₁, up, pp, -, -, -, j1, j2, j3, mc, ms, kR, jR, mk⟩ := lv p Q E j κ r g n a b x N p2 jc ji kj pa ma cr
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen cr.1).isCompact
  have : IsTopologicalGroup R := inferInstanceAs (IsTopologicalGroup R.toSubgroup)
  have mo := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (mc.isClosedMap.isQuotientMap mc ms)).isOpenMap
  have := totallyDisconnectedSpace_of_isOpenMap m mo mc
  have kc : ∀ e, Continuous (κ e) := fun e => (continuous_action_uncurry₂ jc ji kj).comp (Continuous.prodMk_right e)
  have kN : ∀ e y, κ e y ∈ N ↔ y ∈ N := fun e y => ⟨fun h => by simpa using cr.2 _ (kc e⁻¹) _ h, cr.2 _ (kc e) y⟩
  have r0 : ∀ d, r (j d) = 1 := DFunLike.congr_fun rj
  obtain ⟨r₁, r1, r2⟩ := CurveSurfaceGroup.as_lift m (r.comp (SubgroupClass.subtype R)) mc ms (rc.comp continuous_subtype_val) fun e h => let ⟨d, o⟩ := (mk e).1 h; (congrArg r o).symm.trans (r0 d)
  replace r2 : ∀ e : R, r₁ (m e) = r e := r2
  have mj : ∀ u : N, m ⟨j u, (jR _).2 u.2⟩ = j₁ (q u) := fun u => (mk _).2 u rfl
  have km : ∀ (e : R) (u v : N), v.1 = κ e u → κ₁ (m e) (q u) = q v := fun e u v h => j2 (by
    rw [j3, ← mj, ← mj, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext ((kj _ _).symm.trans (congrArg j h.symm))))
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 (ro.mem_nhds r.range.one_mem)
  obtain ⟨𝓙, k₁, f₁, J, Ω, _, _, _, M, D, θ, h, c1, c2⟩ := level_inertia_subset_image_and_curve_action ⟨k, _, _, IntermediateField.fg_top_iff.2 inferInstance, ⟨.id _⟩⟩ jc ji kj (r ·) S
    (fun σ o => let ⟨e, w⟩ := hS (σ.restrictScalars ℚ_[p]) o; ⟨e, (congrArg DFunLike.coe w).symm⟩) fc up R kR jR
  obtain ⟨wg, ⟨ψ, w1, w2, w3⟩, nf⟩ := rv p G E₁ j₁ κ₁ r₁ p2 j1 j2 r1 (Subgroup.isOpen_mono (H₁ := R.toSubgroup.map r) (by rintro _ ⟨e, o, rfl⟩; exact ⟨_, r2 ⟨e, o⟩⟩)
      (by simpa using isOpen_image_inter_of_isOpen_map rc (A := ⊤) isClosed_univ (by rwa [← MonoidHom.range_eq_map]) R.isOpen))
    (MonoidHom.ext (up.2.1.forall.2 fun u => (congrArg r₁ (mj u)).symm.trans ((r2 _).trans (r0 _)))) j3 (ms.forall.2 fun e o => by
      obtain ⟨d, w⟩ := ri e ((r2 e).symm.trans o)
      have z : d ∈ N := (jR d).1 ((R.toSubgroup.mul_mem_cancel_left (inv_mem e.2)).1 (kR (MulEquiv.ext fun y => ji (by
        have := kj e y
        rw [w, MulAut.conj_apply, map_mul, map_mul, map_inv] at this
        rw [kj]
        calc _ = e.1⁻¹ * (j d * j y * (j d)⁻¹) * e := by group
          _ = _ := by rw [this]; simp [mul_assoc]))))
      exact ⟨q ⟨d, z⟩, MulEquiv.ext (up.2.1.forall.2 fun u => (km e u (⟨d, z⟩ * u * ⟨d, z⟩⁻¹) (by rw [w]; rfl)).trans (by simp))⟩) 𝓙
    ⟨k₁.restrictScalars ℚ_[p], show Module.Finite ℚ_[p] k₁ from .trans k k₁, Ω, _, _, ‹_›, M, D, θ, h, c1, fun s σ c o ⟨e, _, u, v⟩ => c2 s σ c o (by
      obtain ⟨e, rfl⟩ := ms e
      exact ⟨e, e.2, r2 e ▸ u, v ▸ km e⟩)⟩
  have nh : 𝓝 (1 : E) = map Subtype.val (𝓝 (1 : R)) := (R.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1).symm
  have mt : Tendsto m (𝓝 1) (𝓝 1) := mc.tendsto' _ _ (map_one m)
  refine ⟨fun F ⟨f1, f2, f3⟩ => ?_, ⟨pullbackExtendByZero q ψ, level_hom_pullbackExtendByZero cr.1 up.1 w1.1 fun u v => w1.2.2 u trivial v trivial, fun e => w2 (funext (up.2.1.forall.2 fun u => (pullbackExtendByZero_coe q ψ u).symm.trans (congrFun e _))), ?_⟩, fun y fo => ?_⟩
  · let f : N →* Multiplicative ℂ_[p] := .mk' (fun u => .ofAdd (F u)) fun u v => f3 u u.2 v v.2
    have fc : Continuous f := f1.comp continuous_subtype_val
    obtain ⟨l, l1, l2⟩ := CurveSurfaceGroup.as_lift q f up.1 up.2.1 fc fun u o => hom_padicComplex_eq_one_of_mem_pResidual f fc u ((maxProPQuotient_eq_one_iff_mem_pResidual up u).1 o)
    let t : N →* (⊤ : OpenSubgroup G) := q.codRestrict _ fun _ => trivial
    have := Submodule.apply_mem_span_image_of_mem_span (pullbackExtendByZero t) (wg ⊤ (l.comp (SubgroupClass.subtype (⊤ : OpenSubgroup G))) (l1.comp continuous_subtype_val))
    convert Submodule.span_mono ?_ this using 1
    · funext u
      by_cases o : u ∈ N
      · exact ((pullbackExtendByZero_coe t _ ⟨u, o⟩).trans (congrArg Multiplicative.toAdd (l2 ⟨u, o⟩))).symm
      · rw [f2 u o, pullbackExtendByZero_of_notMem t _ o]
    rintro _ ⟨φ, ⟨s1, s2, i, s3, s4⟩, rfl⟩
    refine ⟨level_hom_pullbackExtendByZero cr.1 (up.1.subtype_mk _) s1 s2, i, s3, ?_⟩
    rw [nh, eventually_map]
    exact (mt.eventually s4).mono fun e o => pullbackExtendByZero_eigen t φ _ (kN e) _ _ fun u v w => r2 e ▸ o trivial _ _ (km e u v w).symm
  · rw [nh, eventually_map]
    exact (mt.eventually w3).mono fun e o => pullbackExtendByZero_eigen q ψ _ (kN e) _ _ fun u v w => r2 e ▸ km e u v w ▸ o trivial _
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := SetLike.not_le_iff_exists.1 no
  lift u to N using u2
  rw [← maxProPQuotient_eq_one_iff_mem_pResidual up] at u3
  obtain ⟨z, hz⟩ := exists_commute_iff_mem_procyclic pp u3
  have cy : ∀ v : N, v.1 ∈ Cyc y → q v * q u = q u * q v := fun v o => by rw [← map_mul, ← map_mul]; exact congrArg q (Subtype.ext (commute_of_mem_cyc₂ o u1))
  have z0 := (hz _).1 rfl
  have z1 : z ≠ 1 := fun e => u3 (cyc_le_of_isClosed_of_mem (D := ⊥) (by simp) e z0)
  have ev := eventually_exists_conjugator_mem_level jc ji kj R (fun d => (jR d).1) fo
  rw [nh, eventually_map] at ev
  obtain ⟨O, o1, o2, o3⟩ := mem_nhds_iff.1 (map_one m ▸ mo.image_mem_nhds ev)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o2 o3
  obtain ⟨v, ⟨_, rfl | ⟨i, f, rfl⟩, v1⟩, rfl⟩ := J (not_not.1 fun o => nf z ⟨z1, fun c l => cyc_le_cyc_of_mem₄ ((hz c).1 (commute_of_mem_cyc₂ (self_mem_cyc₇ c) (l z0)))⟩ o ⟨U.toOpenSubgroup, fun e₁ s _ => by
    obtain ⟨e, ⟨d, d1, d2⟩, rfl⟩ := o1 (hU s)
    let T : MulAut G := MulAut.conj (q ⟨d, d1⟩)⁻¹ * κ₁ (m e)
    have t : T (q u) * q u = q u * T (q u) := by
      convert cy (⟨d, d1⟩⁻¹ * ⟨_, (kN e _).2 u.2⟩ * ⟨d, d1⟩) (d2 _ u1) <;> simp [T, km e u ⟨_, (kN e _).2 u.2⟩ rfl]
    obtain ⟨c, hc⟩ := exists_commute_iff_mem_procyclic pp (w := T (q u)) (by simpa using u3)
    have := (hz _).1 (commute_of_mem_cyc₂ ((hc (T z)).1 (by rw [← map_mul, (hz z).2 (self_mem_cyc₇ z), map_mul])) ((hc _).1 t.symm))
    exact ⟨q ⟨d, d1⟩, by simpa [T, mul_assoc] using map_mem_cyc_map₄ (MulAut.conj (q ⟨d, d1⟩)) (continuous_mulAut_conj₅ _) this⟩⟩)
  · exact (z1 (by rw [show v = 1 from Subtype.ext v1, map_one])).elim
  refine ⟨i, f, fun w ⟨a1, a2⟩ => ?_⟩
  obtain ⟨s, s1, s2⟩ := (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map q up.1 v).le ((hz _).1 (cy ⟨w, a2⟩ a1))
  have s3 := map_mem_cyc_map₄ (MulAut.conj f⁻¹) (continuous_mulAut_conj₅ _) (cyc_le_cyc_of_mem₄ v1 (CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem N.subtype continuous_subtype_val s1))
  simpa [CyclicTraceOnLevel] using Subgroup.mul_mem_sup (S := cj f (Cyc (x i)) ⊓ N) (x := s.1) ⟨⟨_, by simpa [mul_assoc] using s3, by simp [mul_assoc]⟩, s.2⟩ ((maxProPQuotient_eq_one_iff_mem_pResidual up (s⁻¹ * ⟨w, a2⟩)).1 (by simp [s2]))
theorem auxiliary_proposition_of (lv : ProPGrothendieck.MarkedSurfaceGroups.GroupOfLevel) (wl : ProPGrothendieck.MarkedSurfaceGroups.WeightsReadOnLevels) (sg : ProPGrothendieck.MarkedSurfaceGroups.ProPElementInTraceAtAllLevels) (rv : ProPGrothendieck.MarkedSurfaceGroups.LocalConverseWeights) : ProPGrothendieck.MarkedSurfaceGroups.ProfiniteCurveActionConsequence := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r p2 jc ji rc ro rj kj ri g n a b x pa ma fc
  have H := finiteOrbit_le_pResidual_or_cyclicTraceOnLevel lv rv p Q E j κ r p2 jc ji rc ro rj kj ri g n a b x pa ma fc
  obtain ⟨ψ, w1, w2, w3⟩ := (H ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩).2.1
  refine ⟨wl p Q E j κ r p2 jc ji rc ro rj kj ri g n a b x pa fun N c => (H N c).1, ⟨ψ, w1, w2, w3.mono fun _ o _ => o⟩, fun y y1 y2 y3 => (forall_openSubgroup_conj_notMem_iff_not_finiteOrbit ji kj y).2 fun fo => y2 ?_⟩
  obtain ⟨s1, s2⟩ := sg p Q (Fin n) g n a b x x y p2 pa
  obtain ⟨s3, s4⟩ := s2 s1 y3
  obtain ⟨N, c, o⟩ := s3 y1
  obtain ⟨i, f, -⟩ := ((H N c).2.2 y fo).resolve_left (o N le_rfl c)
  obtain ⟨i, f, z, m, rfl⟩ := s4 fun N c => ((H N c).2.2 y fo).elim (fun l => ⟨i, f, l.trans le_sup_right⟩) id
  exact ⟨i, f, map_mem_cyc_map₄ (MulAut.conj f) (continuous_mulAut_conj₅ f) m⟩
end ProPGrothendieck.MarkedSurfaceGroups
