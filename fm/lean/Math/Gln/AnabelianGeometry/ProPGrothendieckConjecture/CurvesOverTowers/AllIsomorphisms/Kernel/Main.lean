import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Kernel.Contradiction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainStatements.AllIsomorphisms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂ ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves IntermediateField Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem fixes_map_of_continuousMulEquiv (ze : PadicCharacterExistence) (tt : CurvesOverTowers.TT) (iv : PointsGiveOneSection) (gr : CurvesOverTowers.FixedClassCoveringFamily) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {X Y : HyperbolicCurve} (α : X.P ≃ₜ* Y.P) (x : Birational₂.IsGaloisOrFiniteTower ℚ_[p] 0 X.L) (y : Birational₂.IsGaloisOrFiniteTower ℚ_[p] 0 Y.L) (g : X.P) (f : X.FixesConstants₄ g) : Y.FixesConstants₄ (α g) := by
  classical
  obtain ⟨Z, A, ω, ι, M⟩ := exists_curveWithCusps_of_tower X x
  obtain ⟨Z', A', ω', ι', M'⟩ := exists_curveWithCusps_of_tower Y y
  obtain ⟨r, q⟩ := exists_isSurjectiveRestrictionHom X
  obtain ⟨r', q'⟩ := exists_isSurjectiveRestrictionHom Y
  have := isGalois_of_isAlgClosed_of_charZero X.F
  have := isGalois_of_isAlgClosed_of_charZero Y.F
  have : T2Space Y.P := krullTopology_t2
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  have nG := Ge_normal₃ X.F
  obtain ⟨a, ac, as, e⟩ : ∃ a : X.G →* Y.P, Continuous a ∧ Function.Surjective a ∧ ∀ g, a g = α (r g) := ⟨α.toMulEquiv.toMonoidHom.comp r, α.continuous.comp q.1, α.surjective.comp q.2.1, fun _ => rfl⟩
  have ak : ∀ g, a g = 1 ↔ g ∈ X.T.fixingSubgroup := fun g => by rw [e, ← restrictionHom_eq_one_iff_mem_fixingSubgroup q, map_eq_one_iff _ α.injective]
  have c' := continuous_res_comp_lyingOver_hom M'
  have ge := res_eq_one_iff_mem_geometric M'
  have sn := M'.sn
  change ∀ g, Z'.res.comp ι' g = 1 ↔ _ at ge
  generalize Z'.res.comp ι' = ρ at c' ge sn
  obtain ⟨π, h⟩ : ∃ π : Y.P →* padicAbsGaloisGroup p, π.comp r' = ρ := ⟨_, r'.liftOfRightInverse_comp _ (Function.rightInverse_surjInv q'.2.1)
    ⟨ρ, fun s b => (ge s).2 ((Fx_restriction_iff_mem_Ge q' s).1 (by rw [show r' s = 1 from b]; exact fun _ _ => rfl))⟩⟩
  have cπ : Continuous π := (q'.1.isClosedMap.isQuotientMap q'.1 q'.2.1).continuous_iff.2 (show Continuous (π.comp r') from h ▸ c')
  have h' : ∀ s, π (r' s) = ρ s := DFunLike.congr_fun h
  obtain ⟨F, c, F1, F2⟩ : ∃ F : X.G →* padicAbsGaloisGroup p, Continuous F ∧ F.range = ρ.range ∧ ∀ u s, a u = r' s → (F u = 1 ↔ s ∈ Ge Y.F) := ⟨π.comp a, cπ.comp ac,
    by rw [← h, MonoidHom.range_comp, MonoidHom.range_comp, a.range_eq_top.2 as, r'.range_eq_top.2 q'.2.1], fun u s b => by rw [MonoidHom.comp_apply, b, h', ge]⟩
  have k : X.T.fixingSubgroup ≤ F.ker := fun u m => (F2 u 1 (((ak u).2 m).trans (map_one r').symm)).2 (one_mem _)
  obtain ⟨g, rfl⟩ := q.2.1 g
  obtain ⟨T, hT⟩ := f_fg X x
  obtain ⟨T', hT'⟩ := f_fg Y y
  have cB := ((isClosed_Ge X.F).isCompact.image c).isClosed
  rcases finitelyGeneratedSubnormal_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) _ (T.image fun s => F s.1) ((Ge X.F).map F) (le_antisymm (by
      generalize hH : Subgroup.topologicalClosure (G := padicAbsGaloisGroup p) _ = H
      have cl : IsClosed (H : Set (padicAbsGaloisGroup p)) := hH ▸ Subgroup.isClosed_topologicalClosure _
      rintro _ ⟨s, m, rfl⟩
      exact hT (H.comap (F.comp (Ge X.F).subtype)) (cl.preimage (c.comp continuous_subtype_val)) (fun u b => show F u.1 ∈ H from (show F u.1 = 1 from k ((f_ker X).ge ⟨u, b, rfl⟩)) ▸ one_mem _)
        (fun u b => hH.le (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image_of_mem _ b)))) ⟨s, m⟩)
      (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x m => (Finset.mem_image.1 m).elim fun s o => ⟨s, s.2, o.2⟩) cB))
    (show Birational₂.IsSubnormalUpToFiniteIndex (_ + 1) _ from ⟨cB, F.range, Subgroup.map_le_range _ _, .inr ⟨by rintro ⟨_, _⟩ ⟨x, m, rfl⟩ ⟨_, u, rfl⟩; exact ⟨_, nG.conj_mem x m u, by rw [map_mul, map_mul, map_inv]; rfl⟩⟩, F1 ▸ sn⟩) with o | ⟨o, -⟩
  · obtain ⟨s, b⟩ := q'.2.1 (a g)
    exact (b.trans (e g)) ▸ (Fx_restriction_iff_mem_Ge q' s).2 ((F2 g s b.symm).1 (o.le ⟨g, (Fx_restriction_iff_mem_Ge q g).1 f, rfl⟩))
  have : ((Ge X.F).map F).FiniteIndex := ⟨o⟩
  choose l hl using fun s : Ge Y.F => as (r' s.1)
  refine (false_of_ker_le_topologicalClosure_sup_fixingSubgroup M p2 ze tt iv gr (nearOne_mono (nearOne_inter M.nr (Nr_res_mem_of_closed_relIndex_ne_zero (D := ⊤) (isClosed_of_subnormal M.sn) (by rw [Subgroup.relIndex_top_right]; exact range_res_comp_index_ne_zero M p2 x) Z)) fun s b => b.1 (b.2 trivial)) F c k
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ cB) (T'.image l) (fun u m => (Finset.mem_image.1 m).elim fun s o => o.2 ▸ (F2 _ _ (hl s)).2 s.2) fun u m => ?_).elim
  have l1 := Subgroup.le_topologicalClosure (Subgroup.closure (T'.image l : Set X.G) ⊔ X.T.fixingSubgroup)
  have cl := Subgroup.isClosed_topologicalClosure (Subgroup.closure (T'.image l : Set X.G) ⊔ X.T.fixingSubgroup)
  generalize Subgroup.topologicalClosure (G := X.G) _ = H at l1 cl
  obtain ⟨s, b⟩ := q'.2.1 (a u)
  obtain ⟨v, i, w⟩ := hT' ((H.map a).comap (r'.comp (Ge Y.F).subtype)) ((cl.isCompact.image ac).isClosed.preimage (q'.1.comp continuous_subtype_val))
    (fun u b => ⟨1, one_mem _, (map_one a).trans ((restrictionHom_eq_one_iff_mem_fixingSubgroup q' _).2 ((f_ker Y).ge ⟨u, b, rfl⟩)).symm⟩)
    (fun u b => ⟨l u, l1 (Subgroup.mem_sup_left (Subgroup.subset_closure (Finset.mem_image_of_mem _ b))), hl u⟩) ⟨s, (F2 u s b.symm).1 m⟩
  exact (mul_mem_cancel_left (H.inv_mem i)).1 (l1 (Subgroup.mem_sup_right ((ak _).1 (by rw [map_mul, map_inv, w.trans b, inv_mul_cancel]))))
theorem wd_of (wu : GeometricIsomorphismTheorem) (ze : PadicCharacterExistence) (tt : CurvesOverTowers.TT) (iv : PointsGiveOneSection) (gr : CurvesOverTowers.FixedClassCoveringFamily) : HyperbolicCurveIsomorphismTheorem := fun p n _ X Y α p2 x y cx cy => wu p n X Y α p2 x y cx cy (or_iff_not_imp_right.2 fun o g =>
  have a := not_not.1 (not_or.1 o).1
  have b := not_not.1 (not_or.1 o).2
  ⟨fun f => by simpa using fixes_map_of_continuousMulEquiv ze tt iv gr p2 α.symm b a _ f, fixes_map_of_continuousMulEquiv ze tt iv gr p2 α a b g⟩)
end ProPGrothendieck.CurvesOverTowers
