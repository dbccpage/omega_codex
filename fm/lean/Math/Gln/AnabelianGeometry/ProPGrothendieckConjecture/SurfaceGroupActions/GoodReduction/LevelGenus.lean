import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GaussExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ValuationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.LocalCoordinate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueFunctionField

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField)
theorem exists_composite_valuationSubring₃ {E L : Type} [Field E] [Field L] {R : ValuationSubring E} {r : E → L} (h : NodalCurveReduction.IsResidueMap₂ R r) (P : ValuationSubring L) :
    ∃ W : ValuationSubring E, ∀ z, z ∈ W ↔ z ∈ R ∧ r z ∈ P := by
  have m : ∀ z, z ∈ (P.toSubring.comap h.hom).map R.subtype ↔ z ∈ R ∧ r z ∈ P := fun z =>
    ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩, fun a => ⟨⟨z, a.1⟩, a.2, rfl⟩⟩
  refine ⟨.ofSubring ((P.toSubring.comap h.hom).map R.subtype) fun z => ?_, m⟩
  rw [m, m]
  have key : ∀ z ∈ R, (z ∈ R ∧ r z ∈ P) ∨ (z⁻¹ ∈ R ∧ r z⁻¹ ∈ P) := fun z hz => by
    by_cases h0 : r z = 0
    · exact .inl ⟨hz, h0 ▸ P.zero_mem⟩
    · exact (P.mem_or_inv_mem (r z)).imp (⟨hz, ·⟩) fun a => ⟨(h.inv hz h0).1, (h.inv hz h0).2 ▸ a⟩
  rcases R.mem_or_inv_mem z with hz | hz
  · exact key z hz
  · simpa only [inv_inv] using (key _ hz).symm
theorem riemannHurwitz_level_genus {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q)
    {n m : ℕ} (hT : T.IsFreeOnPlacesWithGenus n) (N : Subgroup Q) (hN : IsOpen (N : Set Q)) (hm : IsFunctionFieldOfGenus k (fx k T.af N) m) : 2 * (m : ℤ) - 2 = N.index * (2 * (n : ℤ) - 2) := by
  let _ : Algebra (fx k T.af ⊤) (fx k T.af N) := (inclusion (tower_fixedField_top_le T N)).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af ⊤) (fx k T.af N) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx k T.af ⊤) (fx k T.af N) := (tower_finrank_level_eq_index T N hN).1
  have hd : Module.finrank (fx k T.af ⊤) (fx k T.af N) = N.index := (tower_finrank_level_eq_index T N hN).2
  obtain ⟨_, _, _, e1⟩ := hm
  obtain ⟨_, _, _, e2⟩ := hT.1
  have h1 := (FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k (fx k T.af ⊤) (fx k T.af N) (fun _ => 1) fun P V t hV hu => (level_ord_eq_one_and_isUnif T hT _ hN P V t hV hu).1.symm).2
  rw [e1, e2, hd] at h1
  simpa only [sub_self, finsum_zero, add_zero] using h1
theorem levelGenus_of_g0_of_lv : G0 → SurfaceActionWeightCriterion.TowerLevelFields → StableValuationDirectionStatement := by
  intro g0 lv p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx R hR kp hW ⟨N, F, s, hs, h4, hg⟩
  have gx := ((gaussPointExtension_of_towerLevelFields g0 (le_V0 g0) lv p Y k T hF k₀ O π x hπ hx).2 R hR).2.2.1
  obtain ⟨L, _, r, hr⟩ : ∃ (L : Type) (_ : Field L) (r : T.KK → L), NodalCurveReduction.IsResidueMap₂ R r := ⟨_, _, _, NodalCurveReduction.isResidueMap_residue_valuationSubring R⟩
  obtain ⟨c, hc⟩ := exists_residueField_hom_of_mem_iff hπ hr hR.1
  let _ : Algebra k₀ L := c.toAlgebra
  replace hc : ∀ a ∈ O, algebraMap k₀ L (π a) = r (algebraMap k _ a) := hc
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k₀ L).injective
  choose ψ hψ using fun d => exists_residue_ringAut_of_preserves hr (T.af d) (kp d)
  let af : Y.Q →* RingAut L := MonoidHom.mk' ψ fun d e => RingEquiv.ext fun y => by
    obtain ⟨z, hz, rfl⟩ := hr.sur y
    rw [RingAut.mul_apply, hψ _ _ hz, hψ _ _ hz, hψ _ _ ((kp _ _).2 hz), map_mul]; rfl
  have ha : ∀ d, ∀ z ∈ R, af d (r z) = r (T.af d z) := hψ
  clear_value af
  have hL : ProfiniteSurfaceGroupLocal.Lin k₀ af := by
    refine ⟨fun d a => ?_, fun y => ?_⟩
    · obtain ⟨a, h, rfl⟩ := hπ.sur a
      rw [hc a h, ha _ _ ((hR.1 a).2 h), T.lin.1]
    · obtain ⟨z, hz, rfl⟩ := hr.sur y
      simp only [ha _ z hz]
      exact ((isLocallyConstant_orbit_map₂ T.lin.2 z).comp r).isOpen_fiber _
  have hi : Function.Injective af := (injective_iff_map_eq_one af).2 fun d hd => gx d fun z hz =>
    (hr.eq_iff ((kp _ _).2 hz) hz).1 (by rw [← ha d z hz, hd]; rfl)
  have fr : ∀ (P : Place k₀ L) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d P P → d = 1 := fun P d hd => by
    obtain ⟨W, m⟩ := exists_composite_valuationSubring₃ hr P.1
    refine hW W d ⟨lt_of_le_of_ne (fun z a => ((m z).1 a).1) fun e => P.2.2 (top_unique fun y _ => ?_), fun a h => (m _).2 ⟨(hR.1 a).2 h, hc a h ▸ P.2.1 _⟩⟩ fun z => ?_
    · obtain ⟨z, hz, rfl⟩ := hr.sur y
      exact ((m z).1 (e.ge hz)).2
    · rw [m, m, kp d z]
      exact and_congr_right fun hz => by rw [← ha d z hz, ← hd]
  obtain ⟨j₀, hj⟩ := exists_residueField_hom_of_mem_iff hs hr fun _ => Iff.rfl
  let j : F.F →ₐ[k₀] L := { j₀ with
    commutes' := fun a => by
      obtain ⟨a, h, rfl⟩ := hπ.sur a
      exact (congrArg j₀ (h4 a h).symm).trans ((hj _ ((hR.1 a).2 h)).trans (hc a h).symm) }
  have e : fx k₀ af N.toSubgroup = j.fieldRange := by
    have e' : {z | ∀ d ∈ N.toSubgroup, af d z = z} = (j.fieldRange : Set L) := Set.ext fun w => ⟨fun h => by
      obtain ⟨z, hz, rfl⟩ := hr.sur w
      obtain ⟨w, hw, e, h7⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 hr N.toSubgroup z fun d hd => ⟨(kp _ _).2 hz, by rw [← ha d z hz, h d hd]⟩
      exact ⟨s ⟨w, (tower_mem_fixedField_iff T _ w).2 h7⟩, (hj _ hw).trans e⟩, by
      rintro ⟨y, rfl⟩ d hd
      obtain ⟨f, hf, rfl⟩ := hs.sur y
      show af d (j₀ (s f)) = j₀ (s f)
      rw [hj f hf, ha _ _ hf]
      exact congrArg r ((tower_mem_fixedField_iff T _ _).1 f.2 d hd)⟩
    rw [fx, e', adjoin_self]
  have gn : IsFunctionFieldOfGenus k₀ (fx k₀ af N.toSubgroup) (N.toSubgroup.index * (Y.g - 1) + 1) := by
    rw [e]
    exact ((genusBasicProperties_holds k₀ F.F j.fieldRange _ ⟨_, inferInstance, inferInstance, hg⟩).1 (RingEquiv.refl _) (AlgEquiv.ofInjectiveField j).toRingEquiv
      (AlgEquiv.ofInjectiveField j).commutes _).2 rfl
  have xR : x ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (hR.2 0 O.zero_mem).le)
  have le : fx k₀ af ⊤ ≤ fx k₀ af N.toSubgroup := adjoin.mono _ _ _ fun z h d _ => h d trivial
  have x0 : r x ∈ fx k₀ af ⊤ := subset_adjoin _ _ fun d _ => by rw [ha d x xR, (tower_mem_fixedField_top_iff T x).1 hx]
  obtain ⟨n, -, hn, -⟩ := (genusBasicProperties_holds k₀ _ (fx k₀ af ⊤) _ gn).2 (inclusion le) fun h => by
    obtain ⟨a, h1⟩ := mem_bot.1 (h.le ⟨⟨_, x0⟩, rfl⟩)
    obtain ⟨a, h2, rfl⟩ := hπ.sur a
    have h3 : r x = r (algebraMap k _ a) := (congrArg Subtype.val h1).symm.trans (hc a h2)
    exact ((hr.eq_iff xR ((hR.1 a).2 h2)).1 h3).ne (hR.2 a h2)
  let T₀ : BranchedGaloisCover k₀ Y.Q := { KK := L, af := af, lin := hL, inj := hi, curveCondition := ⟨_, hn⟩, ram := ⟨∅, fun P d h0 h => (h0 (fr P d h)).elim⟩ }
  obtain rfl : n = Y.g := by
    have h1 := riemannHurwitz_level_genus T₀ ⟨hn, fr⟩ _ N.isOpen gn
    have : Finite (Y.Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    have h2 : (N.toSubgroup.index : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
    have h3 : 2 ≤ Y.g := Y.sf.1
    push_cast [Nat.cast_sub (show 1 ≤ Y.g by omega)] at h1
    exact_mod_cast mul_left_cancel₀ h2 (show (N.toSubgroup.index : ℤ) * n = _ * Y.g by linarith)
  refine ⟨T₀, r, hr, fun a h => (hc a h).symm, ⟨hn, fr⟩, fun d z hz => (ha d z hz).symm, fun σ τ κ σ₀ hτ kτ hσ => ?_⟩
  obtain ⟨τ₀, t⟩ := exists_residue_ringAut_of_preserves hr τ kτ
  refine ⟨τ₀, ⟨fun a => ?_, fun d y => ?_, by simp⟩, t⟩
  · obtain ⟨a, h, rfl⟩ := hπ.sur a
    have h1 := (hR.1 a).2 h
    have h2 := (hR.1 _).1 (hτ.1 a ▸ (kτ _).2 h1)
    show τ₀ (algebraMap k₀ L _) = algebraMap k₀ L _
    rw [← hσ a h, hc a h, hc _ h2, t _ h1, hτ.1]
  · obtain ⟨z, hz, rfl⟩ := hr.sur y
    show τ₀ (af d (r z)) = af (κ d) (τ₀ (r z))
    rw [ha d z hz, t _ ((kp d z).2 hz), t z hz, ha _ _ ((kτ z).2 hz), hτ.2.1]
end ProPGrothendieck.CurveFamilyReduction
