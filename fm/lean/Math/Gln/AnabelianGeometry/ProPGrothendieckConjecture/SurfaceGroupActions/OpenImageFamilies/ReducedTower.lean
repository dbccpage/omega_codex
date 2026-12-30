import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueFunctionField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulSurfaceGroupAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Ramification

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField Fa)
open scoped Pointwise Matrix Classical
theorem le_GT : ProPGrothendieck.SurfaceActionWeightCriterion.G0 → ProPGrothendieck.SurfaceActionWeightCriterion.V1 → ProPGrothendieck.SurfaceActionWeightCriterion.TowerLevelFields → ProPGrothendieck.SurfaceActionWeightCriterion.GaussPointExtension → ProPGrothendieck.SurfaceActionWeightCriterion.TowerReduction₃ := by
  intro ⟨_, g0, _⟩ v1 lv gx p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx B hE hB hI
  obtain ⟨gx1, gx2⟩ := gx p Y k T hF k₀ O π x hπ hx
  obtain ⟨R, hR⟩ := gx1 hE.1
  have lev : ∀ N : OpenSubgroup Y.Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (F : CoordinatisedFunctionField k₀) (s : M.F → F.F) (U : ValuationSubring M.F), (∀ w, (∃ f, i f = w) ↔ ∀ c ∈ N, T.af c w = w) ∧
      i M.x = x ∧ (∀ R', LiesOverGaussPoint O x R' → ∀ z, (i : M.F →+* T.KK) z ∈ R' ↔ z ∈ U) ∧ NodalCurveReduction.IsResidueMap₂ U s ∧ (∀ a ∈ O, s (M.κ a) = F.κ (π a)) ∧ s M.x = F.x ∧
      FunctionFieldAdelesRiemannRoch.gen k₀ F.F = N.toSubgroup.index * (Y.g - 1) + 1 ∧ F.IsEtaleOutside (insert 0 (B.image π)) := fun N => by
    obtain ⟨M, i, hi, rfl, hg, -, -, he⟩ := lv p Y k T hF x hx hE.1 N
    obtain ⟨Φ⟩ := g0 k k₀ O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
    obtain ⟨hs, hv⟩ := v1 k k₀ O π hπ M B Φ hB hI (he B hE)
    have h1 : ∀ R', LiesOverGaussPoint O (i M.x) R' → ∃ v, Φ.R v = R'.comap i := fun R' h =>
      (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* T.KK)) (fun _ => Iff.rfl) i.commutes O M.x).1 h))).exists.imp fun _ h => h.2
    obtain ⟨v, -⟩ := h1 R hR
    refine ⟨M, i, Φ.F v, Φ.r v, Φ.R v, fun w => (hi ▸ tower_mem_fixedField_iff T N.toSubgroup w :), rfl, fun R' h z => ?_, Φ.rs v, Φ.cs v, by simpa using Φ.tx v, (hv v).2.1.trans hg, (hv v).2.2⟩
    obtain ⟨v', e⟩ := h1 R' h
    rw [Subsingleton.elim v v', e]; rfl
  have uq : ∀ R', LiesOverGaussPoint O x R' ↔ R' = R := fun R' => ⟨fun h => SetLike.ext fun z => by
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes T.lin.2 z
    obtain ⟨M, i, _, _, U, h1, -, h2, -⟩ := lev N.toOpenSubgroup
    obtain ⟨f, rfl⟩ := (h1 z).2 hN
    exact (h2 R' h f).trans (h2 R hR f).symm, fun e => e ▸ hR⟩
  have kp : ∀ d z, (T.af d : T.KK →+* T.KK) z ∈ R ↔ z ∈ R := fun d z => by
    have := (uq (R.comap (T.af d : T.KK →+* T.KK))).1 ((gs_map_iff (e := (T.af d : T.KK →+* T.KK)) (fun _ => Iff.rfl) (T.lin.1 d) O x).1
      (by rwa [RingHom.coe_coe, (tower_mem_fixedField_top_iff T x).1 hx]))
    exact SetLike.ext_iff.1 this z
  obtain ⟨L, _, r, hr⟩ : ∃ (L : Type) (_ : Field L) (r : T.KK → L), NodalCurveReduction.IsResidueMap₂ R r := ⟨_, _, _, NodalCurveReduction.isResidueMap_residue_valuationSubring R⟩
  obtain ⟨c, hc⟩ := exists_residueField_hom_of_mem_iff hπ hr hR.1
  let _ : Algebra k₀ L := c.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k₀ L).injective
  choose ψ hψ using fun d => exists_residueField_hom_of_mem_iff hr hr (kp d)
  simp only [RingHom.coe_coe] at hψ kp
  have ψ1 : ∀ y, ψ 1 y = y := fun y => by
    obtain ⟨z, hz, rfl⟩ := hr.sur y
    rw [hψ _ _ hz, map_one]; rfl
  have ψm : ∀ d e y, ψ (d * e) y = ψ d (ψ e y) := fun d e y => by
    obtain ⟨z, hz, rfl⟩ := hr.sur y
    rw [hψ _ _ hz, hψ _ _ hz, hψ _ _ ((kp _ _).2 hz), map_mul]; rfl
  let af : Y.Q →* RingAut L :=
    { toFun := fun d => RingEquiv.ofRingHom (ψ d) (ψ d⁻¹) (RingHom.ext fun y => by simp [← ψm, ψ1]) (RingHom.ext fun y => by simp [← ψm, ψ1])
      map_one' := RingEquiv.ext ψ1
      map_mul' := fun d e => RingEquiv.ext (ψm d e) }
  have ha : ∀ d, ∀ z ∈ R, af d (r z) = r (T.af d z) := hψ
  clear_value af
  have hL : ProfiniteSurfaceGroupLocal.Lin k₀ af := by
    refine ⟨fun d a => ?_, fun y => ?_⟩
    · obtain ⟨a, h, rfl⟩ := hπ.sur a
      rw [show algebraMap k₀ L (π a) = _ from hc a h, ha _ _ ((hR.1 a).2 h), T.lin.1]
    · obtain ⟨z, hz, rfl⟩ := hr.sur y
      simp only [ha _ z hz]
      exact ((isLocallyConstant_orbit_map₂ T.lin.2 z).comp r).isOpen_fiber _
  have hi : Function.Injective af := (injective_iff_map_eq_one af).2 fun d hd => (gx2 R hR).2.2.1 d fun z hz =>
    (hr.eq_iff ((kp _ _).2 hz) hz).1 (by rw [← ha d z hz, hd]; rfl)
  have lev0 : ∀ N : OpenSubgroup Y.Q, ∃ (F : CoordinatisedFunctionField k₀) (j : F.F →ₐ[k₀] L), (∀ w, (∀ c ∈ N, af c w = w) ↔ ∃ f, j f = w) ∧ j F.x = r x ∧
      FunctionFieldAdelesRiemannRoch.gen k₀ F.F = N.toSubgroup.index * (Y.g - 1) + 1 ∧ F.IsEtaleOutside (insert 0 (B.image π)) := fun N => by
    obtain ⟨M, i, F, s, U, h1, h2, h3, hs, h4, h5, h6⟩ := lev N
    have h3 := h3 R hR
    obtain ⟨j, hj⟩ := exists_residueField_hom_of_mem_iff hs hr h3
    simp only [RingHom.coe_coe] at hj h3
    refine ⟨F, { j with commutes' := fun a => ?_ }, fun w => ⟨fun h => ?_, ?_⟩, ?_, h6⟩
    · obtain ⟨a, h, rfl⟩ := hπ.sur a
      have h7 : i (M.κ a) ∈ R := by rw [i.commutes]; exact (hR.1 a).2 h
      refine (congrArg j (h4 a h).symm).trans ((hj _ ((h3 _).1 h7)).trans ?_)
      rw [i.commutes]; exact (hc a h).symm
    · obtain ⟨z, hz, rfl⟩ := hr.sur w
      obtain ⟨w, hw, e, h7⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 hr N.toSubgroup z fun d hd => ⟨(kp _ _).2 hz, by rw [← ha d z hz, h d hd]⟩
      obtain ⟨f, rfl⟩ := (h1 w).2 h7
      exact ⟨s f, (hj f ((h3 f).1 hw)).trans e⟩
    · rintro ⟨y, rfl⟩ d hd
      obtain ⟨f, hf, rfl⟩ := hs.sur y
      show af d (j (s f)) = j (s f)
      rw [hj f hf, ha _ _ ((h3 f).2 hf), (h1 _).1 ⟨f, rfl⟩ d hd]
    · have h7 : x ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (hR.2 0 O.zero_mem).le)
      rw [← h2] at h7
      show j F.x = r x
      rw [← h5, ← h2]
      exact hj _ ((h3 _).1 h7)
  have gn : ∀ N : OpenSubgroup Y.Q, IsFunctionFieldOfGenus k₀ (fx k₀ af N) (N.toSubgroup.index * (Y.g - 1) + 1) := fun N => by
    obtain ⟨F, j, h1, -, h2, -⟩ := lev0 N
    have e : fx k₀ af N = j.fieldRange := by
      have e' : {z | ∀ d ∈ N.toSubgroup, af d z = z} = (j.fieldRange : Set L) := Set.ext fun w => (h1 w).trans AlgHom.mem_fieldRange.symm
      rw [fx, e', adjoin_self]
    rw [e]
    exact ((genusBasicProperties_holds k₀ F.F j.fieldRange _ ⟨_, inferInstance, inferInstance, h2⟩).1 (RingEquiv.refl _) (AlgEquiv.ofInjectiveField j).toRingEquiv
      (AlgEquiv.ofInjectiveField j).commutes _).2 rfl
  obtain ⟨M, i, h1, h2, -⟩ := lev0 ⊤
  let T₀ : BranchedGaloisCover k₀ Y.Q :=
    { KK := L, af := af, lin := hL, inj := hi, curveCondition := ⟨_, gn ⊤⟩
      ram := finite_branch_points_up_to_action hL hi M i (fun z => ⟨fun h => (h1 z).1 fun d _ => h d, fun h d => (h1 z).2 h d trivial⟩) fun w => by
        obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes hL.2 w
        obtain ⟨F, j, h3, h4, -, h5⟩ := lev0 N.toOpenSubgroup
        obtain ⟨f, e⟩ := (h3 w).1 hN
        exact ⟨F, j, f, e, h4.trans h2.symm, h5⟩ }
  refine ⟨R, T₀, r, uq, hr, fun a h => (hc a h).symm, ?_, fun d z hz => (ha d z hz).symm⟩
  exact ram_of p k₀ Y.Q _ _ (genusBasicProperties_holds k₀) (towerGaloisCorrespondence_holds k₀ Y.Q) (surface_group_torsion_free p Y.Q _ _) (rk_of p k₀ Y.Q _ _ (towerGaloisCorrespondence_holds k₀ Y.Q)) (sg_tp_generators Y) T₀
    ⟨⊤, isOpen_univ, fun V hV _ _ => ⟨_, le_rfl, gn ⟨V, hV⟩⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
