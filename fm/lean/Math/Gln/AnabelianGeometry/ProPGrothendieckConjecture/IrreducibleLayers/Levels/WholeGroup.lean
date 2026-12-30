import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConstantsAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaPreservation.UnionOfInertiaGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem whole_group_level_character_mem_Hb {g : ℕ} {a b : Fin g → Q} {x : Fin 1 → Q} (p2 : p ≠ 2) (hg : 2 ≤ g) (hP : ProP p Q) (ms : MarkSys p a b x) : ∃ (l : ProPLevel p (Cusp x)) (o : ∀ u, u ∈ l.O.toSubgroup)
    (m : l.Y.Q →* Multiplicative ℤ_[p]), ∃ m' ∈ ClosedSurfaceCharacters p x, (∀ u, m' u = m (l.q ⟨u, o u⟩)) ∧ ∀ i, (m' (a i)).toAdd = 1 := by
  have r1 {G : Type} [Group G] (a b : Fin g → G) (x : Fin 1 → G) : CuspedSurfaceGroupWeights.rel a b x = rel a b * x 0 := by simp [CuspedSurfaceGroupWeights.rel, rel]
  have xe : ∀ c, x c = (rel a b)⁻¹ := fun c => Subsingleton.elim c 0 ▸ eq_inv_of_mul_eq_one_right ((r1 ..).symm.trans ms.2.2.1)
  have f : SurfaceActionLimitTower.F1 p a b := ⟨hg, fun P _ _ i α β => by
    obtain ⟨t, ⟨c, ta, tb, -⟩, un⟩ := ms.2.2.2 P i α β (fun _ => (rel α β)⁻¹) (by simp [r1])
    exact ⟨t, ⟨c, funext ta, funext tb⟩, fun s h => un s ⟨h.1, congrFun h.2.1, congrFun h.2.2, fun c => by rw [xe, map_inv, ProSigmaSurfaceGroups.map_surfaceRel, h.2.1, h.2.2]⟩⟩⟩
  obtain ⟨-, u, cu, e, -⟩ := MarkedGraphOfGroups.exists_padicPower hP (rel a b) 1
  obtain ⟨-, -, -, -, R, _, _, _, _, _, _, q, cq, sq, kq, pr, sf, -⟩ := SurfaceGroupOuterActions.K.onePunctureCurves_CP_holds p Q g a b u p2 hP f cu e
  have qx : ∀ c, q (x c) = 1 := fun c => kq.ge (xe c ▸ inv_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)))
  have cq' : Continuous (q.comp (⊤ : Subgroup Q).subtype) := cq.comp continuous_subtype_val
  have sq' : Function.Surjective (q.comp (⊤ : Subgroup Q).subtype) := fun y => let ⟨z, h⟩ := sq y; ⟨⟨z, trivial⟩, h⟩
  have k : (q.comp (⊤ : Subgroup Q).subtype).ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' Cusp x) := by
    refine le_antisymm (fun t h => Subgroup.mem_sInf.2 ?_) fun t h => by_contra fun n => ?_
    · rintro (N : Subgroup (⊤ : Subgroup Q)) ⟨_, n2, -, n4⟩
      refine Subgroup.topologicalClosure_minimal (t := N.comap ((MonoidHom.id Q).codRestrict (⊤ : Subgroup Q) Subgroup.mem_top)) _ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (n4 ⟨0, 1, ?_⟩)))
        ((N.isClosed_of_isOpen n2).preimage (continuous_id.subtype_mk Subgroup.mem_top)) (kq.le (show q t = 1 from h))
      simpa [xe] using self_mem_cyc₇ (rel a b)⁻¹
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q t)) (Ne.symm n)
    obtain ⟨e, he⟩ := pr V.toOpenSubgroup
    refine v (Subgroup.mem_sInf.1 h (V.toSubgroup.comap (q.comp (⊤ : Subgroup Q).subtype)) ⟨inferInstance, V.isOpen.preimage cq', fun r o d => ?_, fun z ⟨c, s, o⟩ => ?_⟩) rfl
    · rw [Subgroup.index_comap_of_surjective _ sq', he] at d
      exact (Nat.prime_dvd_prime_iff_eq o Fact.out).1 (o.dvd_of_dvd_pow d)
    · exact Subgroup.topologicalClosure_minimal (t := V.toSubgroup.comap q) _ (Subgroup.zpowers_le.2 (by simp [qx])) (V.isClosed.preimage cq) o
  obtain ⟨l, hl, e⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p (surfaceSystem_top_of_isProPSurfaceGroup sf)) fun _ => 1
  let m : R →* Multiplicative ℤ_[p] := .mk' (fun z => .ofAdd (l z)) fun y z => congrArg _ (hl.2 y trivial z trivial)
  exact ⟨⟨⟨⊤, Subgroup.normal_top⟩, { Q := R, g := g, a := q ∘ a, b := q ∘ b, odd := p2, pro := pr, sf := sf }, _, cq', sq', k⟩, fun _ => trivial, m, m.comp q,
    ⟨(continuous_ofAdd.comp (continuousOn_univ.1 hl.1)).comp cq, fun c => (congrArg m (qx c)).trans m.map_one⟩, fun _ => rfl, fun i => e (.inl i)⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem Rf_of_Cm_whole_group {κ : Type} [Field κ] [Algebra ℚ_[p] κ] [IsAlgClosure ℚ_[p] κ] (k : IntermediateField ℚ_[p] κ) {P} {𝓘 : Set (Set Q)} {R : (κ ≃ₐ[k] κ) → _} (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R) : IsHyperbolicCurveGroup p P 𝓘 := by
  have : IsAlgClosure k κ := ⟨IsAlgClosure.isAlgClosed ℚ_[p], .tower_top (K := ℚ_[p]) k⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let ι := (IsAlgClosure.equiv ℚ_[p] κ (PadicAlgCl p)).toRingEquiv
  obtain ⟨Ω₀, _, _, _, M, C, -, h, mc, -⟩ := NodalFibres.nodalFibres_cb_holds p P Q k κ (PadicAlgCl p) (PadicAlgCl p) _ (ι.toRingHom.comp (algebraMap k _)) ι _ (fun _ _ => False) (fun _ => rfl) (fun _ _ _ _ => False.elim) cm
  exact ⟨Ω₀, _, _, ‹_›, M, C, h, mc⟩
set_option linter.unusedVariables false in
theorem hyperbolicCurveExample_of_marks (ik : ProPGrothendieck.IR.IK) (nom : ProPGrothendieck.MarkedSurfaceGroups.ExistsCurveWithMarks) (xm : ProPGrothendieck.MarkedSurfaceGroups.ExistsMemberAllMovingTypes) : ProPGrothendieck.IR.HyperbolicCurveExample := fun p _ d hp hd H => xm p 2 0 d hp (by simp) hd (by
  classical
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 e e' t o
  subst e e'
  have : T2Space Q := .of_injective_continuous c2 c1
  have hP : ProP p Q := fun U o _ => u ⟨U, o⟩
  have G := markedCurveFamilies_head p ℚ_[p] hp (Sp_padic₂ p) Ω Q E F A R 2 0 a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 o
  have rf : IsHyperbolicCurveGroup p {p} (In x) := by
    obtain ⟨m, mm⟩ := Ideal.exists_maximal (integralClosure R Ω)
    obtain ⟨k, -, cm⟩ := closedFibresAreCurves_holds p {p} ℚ_[p] hp rfl (Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ G m mm
    exact Rf_of_Cm_whole_group k cm
  refine H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ rf (no_keep G) t (fun i => (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hP s 0).1 ?_)
    ((ik p {p} ℚ_[p] hp rfl (Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ rf (no_keep G)).2 ⟨G, ?_⟩)
  · simpa [i] using (sUnion_inertia_eq_cusp x).ge ⟨0, 1, by simpa using self_mem_cyc₇ (x 0)⟩
  rw [sUnion_inertia_eq_cusp]
  obtain ⟨l, w, m, m', hm, e, e1⟩ := whole_group_level_character_mem_Hb hp le_rfl hP s
  refine ⟨l, ⟨l.O.isOpen, fun _ _ _ _ => w _⟩, fun S => by_contra fun n => ?_⟩
  push Not at n
  obtain ⟨N, ob⟩ := (o.resolve_left (by simp)).2.1
  refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ => (m' (b 0)).toAdd + (p ^ N * r : ℕ)) (s := S.image fun c => (m (c (l.q ⟨b 0, w _⟩))).toAdd) (fun r r' h => ?_) (fun r => ?_) (Finset.finite_toSet _)
  · exact mul_left_cancel₀ (pow_ne_zero N (Fact.out : p.Prime).ne_zero) (Nat.cast_injective (add_left_cancel h))
  obtain ⟨k, ⟨z, z1, z2⟩, h⟩ := ob a (fun i => a i ^ (p ^ N * r) * b i) (fun _ _ _ _ => Finset.sum_congr rfl fun i _ => by simp only [map_mul, map_pow, toAdd_mul, toAdd_pow]; ring)
    fun _ _ i => ⟨by simp, by simp [mul_assoc]⟩
  obtain ⟨c, cS, y, f⟩ := n z z1
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, cS, ?_⟩)
  have := (h m' hm 0).2
  rw [e, f ⟨b 0, w _⟩ ⟨k (b 0), w _⟩ (z2 _), map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
  simp [this, e1, add_comm])
end ProPGrothendieck.IR
