import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.PairingVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.OrthogonalityAscent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepNormalSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
variable {p : ℕ} [Fact p.Prime]
theorem graphSymmetry_z {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I} (h : IsIntersectionPairingFamily (Y := Y) I) {W} (cr : IsOpenCharacteristicSubgroup W) {k : MulAut Y.Q} (c : Continuous k) {a b} (z : I W (k a) (k b) = 0) : I W a b = 0 :=
  let ⟨q, w⟩ := exists_hasMultiplier_of_continuous h c; (mul_eq_zero.1 (((h W cr.1).2.2.1 _ q w (Ke_of_Cr cr c) a b).symm.trans z)).resolve_left q.ne_zero
theorem Og_of_Og_apply {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (c : Continuous k) {a b} (o : Og (k a) (k b)) : Og a b := fun W cr g n =>
  let ⟨_, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y; (pairing_zero_iff h cr.1).2 (graphSymmetry_z h cr c (by simpa using (pairing_zero_iff h cr.1).1 (o W cr (k g) n)))
theorem exists_aut_swap_sides (M : MarkedGroupWithDouble p) : ∃ σ : MulAut M.Y.Q, Continuous σ ∧ (∀ z, σ (M.i z) = M.i' z) ∧ ∀ z, σ (M.i' z) = M.i z := by
  obtain ⟨pp, -, ci, ci', -, -, -, t0, tx, un, -⟩ := M.dbl
  obtain ⟨σ, ⟨a, b, c, d⟩, -⟩ := un _ pp M.i' M.i (fun c => (M.t c)⁻¹) ci' ci (by simp [t0]) fun c => by simp [tx c, mul_assoc]
  have e : σ.comp σ = .id _ := (un _ pp M.i M.i' M.t ci ci' t0 tx).unique ⟨a.comp a, by simp [b, c], by simp [b, c], by simp [d]⟩ ⟨continuous_id, by simp, by simp, by simp⟩
  exact ⟨σ.toMulEquiv σ e e, a, b, c⟩
theorem orthogonal_images_of_levels_orthogonal (lv : M.ExistsDeepLevels₂) (cp : M.PairingOnDouble₂) (M : MarkedGroupWithDouble p) {a : M.Q} (h : ∀ (l : SO.M.MarkedLevel M) g (n : ℕ), OrthogonalOnLevel l (a ^ n) (g * a ^ n * g⁻¹)) : ∀ u ∈ ({M.i a, M.i' a} : Set _), ∀ v ∈ ({M.i a, M.i' a} : Set _), Og u v := by
  obtain ⟨-, N, hN⟩ := lv p M
  obtain ⟨-, -, ci, ci', cr, ri, -, -, tx, -⟩ := M.dbl
  obtain ⟨σ, s0, s1, s2⟩ := exists_aut_swap_sides M
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist M.Y
  have up : ∀ b, (∀ W (l : SO.M.MarkedLevel M), IsOpenCharacteristicSubgroup W → W.comap M.i = l.O.toSubgroup → ∀ g (n : ℕ), PairingVanishesOn W (M.i (a ^ n)) (g * b ^ n * g⁻¹)) → Og (M.i a) b := fun b k =>
    orthogonal_of_deep_levels (N.isOpen.preimage cr) (by simp) fun W c le g n => by
      obtain ⟨l, e⟩ := hN ⟨⟨W.comap M.i, c.1.preimage ci⟩, (normal_of_Cr c).comap _⟩ fun u m => ri u ▸ le m
      exact map_pow M.i a n ▸ k W l c (by rw [e]) g n
  have o1 := up (M.i a) fun W l c e g n => by
    have k := cp p M l W c e
    rw [← map_pow]
    by_cases d : ∀ q, g * M.i q ∉ W
    · exact (k _ _).2 g d
    obtain ⟨q, m⟩ := not_forall.1 d
    simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using pz_conj_right (not_not.1 m) ((k _ _).1 (h l q⁻¹ n))
  have o2 := up (M.i' a) fun W l c e g n i j => by
    have := normal_of_Cr c
    obtain ⟨ρ, r0, r1, r2, r3⟩ := pairing_sum_eq_zero_of_relator_eq_one M l W c.1 e
    obtain ⟨_, x, -, s, -⟩ := exists_surface_generators_dual_basis M.Y c.1
    refine pairing_vanishing_Pz l c e s ρ r0 (fun u w k => r1 u w k ▸ .refl _) (fun f m a b k => r3 f m a b k _ _ _ s.2.1) hI ⟨_, j⟩ (r2 g (a ^ n) _ (by rw [map_pow])) (fun z m => ?_) _ i j
    obtain ⟨d, o⟩ : ∃ d, d * M.i' z * d⁻¹ = M.i z := by
      obtain ⟨_, rfl | ⟨k, q, rfl⟩, m⟩ := m
      · exact ⟨1, by simp [show z = 1 from m]⟩
      exact ⟨M.i q * M.t k * (M.i' q)⁻¹, Subgroup.topologicalClosure_minimal _ (t := ((conj (M.i q * M.t k * (M.i' q)⁻¹)).toMonoidHom.comp M.i').eqLocus M.i)
        (Subgroup.zpowers_le.2 (show _ = _ by simp [tx k, mul_assoc])) (isClosed_eq ((continuous_const.mul ci').mul continuous_const) ci) m⟩
    have ck : Continuous (conj d * σ : MulAut _) := (continuous_const.mul s0).mul continuous_const
    have q : (conj d * σ : MulAut _) (g * M.i' a ^ n * g⁻¹) = d * σ g * M.i (a ^ n) * (d * σ g)⁻¹ := by simp [s2, mul_assoc]
    refine graphSymmetry_z hI c ck ?_
    rw [q, show (conj d * σ : MulAut _) (M.i z) = M.i z by simp [s1, o]]
    exact conj_orthogonal_marks hI c (q ▸ c.2 _ ck _ j) m
  rintro _ (rfl | rfl) _ (rfl | rfl)
  exacts [o1, o2, Og_of_Og_apply s0 (by rwa [s1, s2]), Og_of_Og_apply s0 (by rwa [s2])]
omit [Fact p.Prime] in
theorem cutAlongOneLine_of_markedExtensions (lv : M.ExistsDeepLevels₂) (cp : M.PairingOnDouble₂) : CutAlongOneLine := by
  rintro p _ M y ⟨my, nc, a, ay, a1, h⟩
  have cu := cuspDifferenceLowersWeight_holds₂ p M.Y.odd M.Q _ _ _ _ _ M.pro M.mk'
  obtain ⟨G0, a1, a2, a3, a4⟩ := nodeGraph_holds p (proPTree_holds p) (edgeClassIsoMapsStabilisers_holds p) M.Y.odd M.Q _ _ _ _ _ 1 (fun _ => y) M.pro M.mk' (fun _ => ⟨my, nc⟩) (fun _ _ n => (n (Subsingleton.elim ..)).elim) (by
    intro D _ _ _ _ _ _ g A B i i' r t o db one
    let N : MarkedGroupWithDouble p := ⟨M.Q, M.g, M.n, M.a, M.b, M.x, M.u, ⟨D, g, fun k => (A k).1, fun k => (B k).1, M.Y.odd, MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ db.1, MarkedSurfaceGroups.Sf_of_surfSys_top db.2.1⟩, i, i', r, t, o, M.pro, M.mk', M.lop, db, fun e => one (by omega)⟩
    have og := orthogonal_images_of_levels_orthogonal lv cp N h
    obtain ⟨g1, g2, -⟩ := CuspGroups₂.grp_main p M.Q _ _ _ _ _ M.pro M.mk' D _ _ _ _ _ _ _ _ db
    obtain ⟨g3, -, -⟩ := CuspGroups₂.grp_main p M.Q _ _ _ _ _ M.pro M.mk' D _ _ _ _ _ _ _ _ (GenusZeroAndOpenSubgroups.CuspidalElements.double_mirror p db)
    have o1 := ProPTreeDecomposition.DoubleActionExtension.orthAll_cusp_same_side p (ProPTreeDecomposition.TreeCuspOrthogonality.orthogonalityOneCusp_holds p) M.pro M.mk' db
    have o2 := ProPTreeDecomposition.DoubleActionExtension.orthAll_cusp_mirror_side p (ProPTreeDecomposition.TreeCuspOrthogonality.orthogonalityOneCusp_holds p) M.pro M.mk' db
    obtain ⟨-, -, ci, ci', cr, ri, ri', -⟩ := id db
    have n1 : (1 : D) ∉ ({i a, i' a} : Set D) := by rintro (e | e) <;> exact a1 (by simpa [ri, ri'] using (congrArg r e).symm)
    have r1 : tbR (Y := N.Y) {i a, i' a} (i y) := ⟨g1 y my, _, .inl rfl, b0_map i ci ay⟩
    have r2 : tbR (Y := N.Y) {i a, i' a} (i' y) := ⟨g3 y my, _, .inr rfl, b0_map i' ci' ay⟩
    have oa : ∀ {c c'}, tbR (Y := N.Y) {i a, i' a} c → tbR (Y := N.Y) {i a, i' a} c' → OrthAll p c c' := fun u v W _ o _ _ _ s _ _ => orth_of_isLift n1 og u v W o s
    have cc : ∀ b z, r z = y → ¬ ConjCyc (i (M.x b)) z := fun b z e ⟨s, k⟩ => nc ⟨b, r s, by simpa [e, ri] using b0_map r cr (k.le (b0_self z))⟩
    have nn : ¬ ConjCyc (i y) (i' y) := fun ⟨s, k⟩ => (Subgroup.topologicalClosure_minimal _ (t := i'.range) (Subgroup.zpowers_le.2 ⟨y, rfl⟩) (isCompact_range ci').isClosed (k.ge (b0_self _))).elim
      fun c e => nc (GenusZeroAndOpenSubgroups.CuspidalElements.noncuspidalNotConjIntoMirror_holds p M.Q _ _ _ _ _ M.pro M.mk' D _ _ _ _ _ _ _ _ db y c s e.symm)
    have cs : ∀ j, (∃ b, j = Fin.castAdd _ b ∧ ProPTreeDecomposition.Fam i i' M.x (fun _ : Fin 1 => y) j = i (M.x b)) ∨ (j = Fin.natAdd _ 0 ∧ ProPTreeDecomposition.Fam i i' M.x (fun _ : Fin 1 => y) j = i y) ∨ j = Fin.natAdd _ 1 ∧ ProPTreeDecomposition.Fam i i' M.x (fun _ : Fin 1 => y) j = i' y :=
      Fin.addCases (fun b => .inl ⟨b, rfl, Fin.append_left ..⟩) (Fin.forall_fin_two.2 ⟨.inr (.inl ⟨rfl, Fin.append_right ..⟩), .inr (.inr ⟨rfl, Fin.append_right ..⟩)⟩)
    refine ⟨db.1, db.2.1, fun j => ?_, fun j k n => ?_, fun W u v _ _ _ s j k => ?_⟩
    · obtain ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ := cs j <;> rw [e]
      exacts [g1 _ (cu.1 b), r1.1, r2.1]
    · obtain ⟨b, rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ := cs j <;> obtain ⟨b', rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ := cs k <;> first | exact (n rfl).elim | rw [e, e']
      exacts [mt (g2 _ _) (cu.2.1 b b' fun o => n (o ▸ rfl)), cc _ _ (ri y), cc _ _ (ri' y), mt conjCyc_symm₂ (cc _ _ (ri y)), nn, mt conjCyc_symm₂ (cc _ _ (ri' y)), mt conjCyc_symm₂ nn]
    · suffices H : OrthAll p (ProPTreeDecomposition.Fam i i' M.x (fun _ : Fin 1 => y) j) (ProPTreeDecomposition.Fam i i' M.x (fun _ : Fin 1 => y) k) from H W u v _ _ _ s
      obtain ⟨b, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ := cs j <;> obtain ⟨b', -, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩ := cs k <;> rw [e, e']
      exacts [(o1 _ _).1, (o1 _ _).2, (o2 _ _).2, (o1 _ _).1, oa r1 r1, oa r1 r2, (o2 _ _).1, oa r2 r1, oa r2 r2])
  obtain ⟨G, b1, b2, b3, b4, b5⟩ := w89_Mark p M.Q _ _ _ _ _ 1 G0 M.pro M.mk' a1 a2 a3 (w89_Lim p _ _ _ G0 (graphPresentation_holds p M.Q _ _ _ _ _ 1 G0 M.pro M.mk' a1 a2 a3))
  have hc : ∀ e, ConjCyc y (G.c e) := fun e => (a4 e).imp fun t h => (b5 e).trans h
  have cl : G.Cls M.x := ⟨fun e => (hc e).elim fun t h => ⟨ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq h (maxCyc_conj_of_maxCyc t my), fun ⟨b, s, m⟩ => nc ⟨b, t⁻¹ * s, by
    simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ (b0_min m (h.ge (b0_self _)))⟩⟩, fun _ _ n => (n (Subsingleton.elim ..)).elim⟩
  have pr := graphPresentation_holds p M.Q _ _ _ _ _ 1 G M.pro M.mk' b1 b2 b3
  exact ⟨G, ⟨b1, cl, b2, b3, pr, b4⟩, graphOfGroupsRigidity_holds p M.Y.odd M.Q _ _ _ _ _ 1 G M.pro M.mk' b1 cl b2 pr, hc 0⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
