import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.EquivariantDescent

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical Topology
open scoped Pointwise Matrix IntermediateField
theorem m_eq : FiniteQuotientEquivariance := finiteQuotientEquivariance_of_fl_periodMatrix_rig_trn fl_holds₃ periodMatrixExists_holds periodRigidity_holds trn_holds
theorem exists_ne_zero_mul_mem_of_mem_pp_univ {p : ℕ} [Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} (t : X.Ω) [Algebra.IsAlgebraic (Qb p)⟮t⟯ X.Ω] (s : Finset X.Ω) :
    ∃ w : X.Ω, w ≠ 0 ∧ ∀ V ∈ X.PP t Set.univ, ∀ z ∈ s, w * z ∈ V := by
  have : Algebra.IsAlgebraic (Algebra.adjoin (Qb p) {t}) X.Ω := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  obtain ⟨y, y0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin (Qb p) {t}) s
  refine ⟨y, fun e => y0 (Subtype.ext e), fun V hV z hz => ?_⟩
  have le : ∀ a : Algebra.adjoin (Qb p) {t}, a.1 ∈ V := fun a => by
    obtain ⟨f, hf⟩ := Algebra.adjoin_eq_exists_aeval (Qb p) t a
    exact hf ▸ (aeval_mem_and_ev_aeval hV.1 hV.2.1 f).1
  have := (hy z hz).map_of_comp_eq ((Algebra.adjoin (Qb p) {t}).val.toRingHom.codRestrict V le) (RingHom.id X.Ω) rfl
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact (show a.1 = y.1 * z from ha) ▸ a.2
theorem m_rc : RelationsAlgebraicOnCurve := by
  intro p _ Y Z W G _ _ h r x X t₀ ρ F m t tS ht hL kk hw
  have ev := ev_holds₂
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨B0, B0f, hB⟩ := base_coordinate_statement_holds p Y Z W t (IntermediateField.subset_adjoin _ _ tS) ht
  obtain ⟨B, rfl⟩ := B0f.exists_finset_coe
  obtain ⟨n, c, co⟩ := cv_holds₂ p W.X Y.odd t B ht B0f
  obtain ⟨ot, vv, cov⟩ := chartsAsValueSets_holds p W.X Y.odd t B n c co
  have h2 : 2 ≤ h := by obtain ⟨x', -, hx⟩ := hL.2.2.1; exact hx.1
  have : Algebra.IsAlgebraic (Qb p)⟮t⟯ W.X.Ω := by
    have := ((ev p W.X Y.odd).2 t ht).1
    have le : ℚ_[p]⟮t⟯ ≤ ((Qb p)⟮t⟯).restrictScalars ℚ_[p] := IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self (Qb p) t)
    refine ⟨fun z => ?_⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) z).ringHom_of_comp_eq (IntermediateField.inclusion le).toRingHom (RingHom.id _) (RingHom.injective _) rfl
  obtain ⟨a, a0, a1, a2⟩ := cov _ fun R i hR => pj_holds p Y Z W G h r x t (c i) hL kk (fun V hV => ⟨(hw V hV).1, (hw V hV).2.1⟩) (by obtain ⟨a, b, e⟩ := co.2.1 i; exact adjoin_eq_adjoin_of_affine_or_inverse ht e)
    (fun V hV => hB V (co.2.2.2.1 ▸ Set.mem_iUnion.2 ⟨i, hV⟩)) X t₀ ρ F (B.image (io p)) R m (fun V hV => (hw V hV).2.2) (ot ▸ hR)
  obtain ⟨N, k, v, hv⟩ := A.rat_holds p ℂ_[p] (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]) (Qb p) W.X.Ω (io p) t _
    (UniformSpace.Completion.denseRange_coe (α := Qb p)) ht _ _ a a0 a1 a2
  obtain ⟨w, w0, hw'⟩ := exists_ne_zero_mul_mem_of_mem_pp_univ t (Finset.univ.image fun y : _ × _ => v y.1 y.2)
  refine ⟨k, fun b i => w * v b i, fun b i V hV => hw' V hV _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩), ?_⟩
  filter_upwards [((ev p W.X Y.odd).2 t ht).2.2 w w0, ((B.image (io p) ∪ N).finite_toSet.preimage (io p).injective.injOn).compl_mem_cofinite] with z z1 z2 V hV
  obtain ⟨u1, u2⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero hV.1).1 (z1 V hV)
  obtain ⟨v1, v2⟩ := hv V ⟨Pl_Qb_iff_Pl_padic.2 hV.1, hV.2.1, by rw [vv V t hV.1 hV.2.1, show W.X.ev V t = z from hV.2.2]; exact z2⟩
  have jb := (tower_gridRelationsBaseChange (Qb p) G h (4 * h - 4) h2 (Fin h) (ρ V) (F V) m).1 ℂ_[p] (io p)
  have e : GridRelations h (4 * h - 4) (ρ V) (F V) m = Submodule.span _ (Set.range fun b i => W.X.ev V (v b i)) := by
    refine gen_inj (io p) ?_
    rw [gen_span, ← jb, v2 (jb.le.trans (Submodule.span_mono ?_))]
    · congr 2; funext b i; exact vv V _ hV.1 (v1 b i)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨jb.ge (Submodule.subset_span ⟨y, hy, rfl⟩), fun i => ⟨_, rfl⟩⟩
  have e' : (fun b i => W.X.ev V (w * v b i)) = fun b => W.X.ev V w • fun i => W.X.ev V (v b i) := by
    funext b i; exact place_ev_mul hV.1 u1 (v1 b i)
  rw [e, e', Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ u2.isUnit]
theorem higherBaseCore_of_equivariantDescentAnySet : SmallSetProperties → RationalPointProperties → DecompositionGroupConj → RestrictionToLine₂ → RelationsAlgebraicOnCurve → FiniteQuotientEquivariance → AlgebraicOfAlgebraicOnLines → GenericPointStatement → ConclusionForAnySetOfPoints → M.HigherBaseCore := by
  intro sml pts lod res rc eq rtd gdd ena p _ Y Z W hw nf
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have := charZero_ambient_field W
  have := uncountable_algebraic_closure (p := p)
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨lev, smt, fix, -⟩ := frattiniTowerStatements_holds p Y
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := lev sg
  obtain ⟨X, c, -⟩ := me_holds₃ p
  have kk : ∀ (Z : Ac Y) l e q, r l (Z.κ e q) = 1 ↔ r l q = 1 := fun Z l e => (fs.2 l).2.1 _ (continuous_surface_action Z e)
  choose κ' hκ using fun l e => exists_mulAut_induced_of_surjective (r l) (fs.2 l).1.1 (Z.κ e) (kk Z l e)
  choose S hS _ using fun y => weightCriterion_fi_holds p Y Z _ (lod p Y Z W y).1 (hw y).1 (hw y).2 X _ c.tr
  choose ω ρ Φ hz using fun y l => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).1
  have h2 : ∀ l, 2 ≤ h l := fun l => by obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1; exact k.1
  have fo : ∀ l y, C.IsFormWithoutRadical (4 * h l - 4) (Φ y l) := fun l y => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).2 _ _ _ (hz y l)
  have ee := fun l n e y z (m : MovesPointTo₃ (W.π e) (Z.pr e) y z) => eq p Y Z _ (lod p Y Z W y).1 (G l) (h l) (r l) (x l) X _ e _ (κ' l e) _ _ _ _ _ _ _ _ n (fs.2 l).1 ((lod p Y Z W y).2 e z m)
    (lod p Y Z W z).1 (hw z).1 (hw z).2 (hκ l e) (hS y) (hS z) (hz y l) (hz z l)
  have gd := gdd p W.Ω Z.E W.d W.t (fun e => (W.π e).toRingEquiv) (fun e => (Z.pr e).toRingEquiv) G κ' h (fun l => 4 * h l - 4) ρ Φ W.tb (fun e => ⟨m_t W _, W.pr e⟩)
    fun l => ⟨h2 l, fo l, fun n => ⟨?_, ee l n⟩⟩
  · refine ena p Y W.Ω W.F Z.E Z.j W.π Z.κ sg Y.sf (m_emb W) Z.con.1 Z.con.2.1 W.con.1 W.con.2.1 W.con.2.2 (fun e q => (Z.inn e q).1) _ G r κ' h _ ρ Φ fs.1 hκ
      (fun l => ⟨h2 l, fo l⟩) (fun y => ?_) (fun I _ N hN => ?_) nf
    · by_cases z : (S y).k = 0
      · exact Or.inl (smt sg G r h x _ _ _ fs (fun l => ⟨dec l, _, hz y l⟩) z)
      · exact Or.inr (fix sg G r h x _ _ _ fs (fun l => ⟨dec l, _, hz y l⟩) z)
    · obtain ⟨s1, -, s3, -⟩ := sml (Qb p) W.d
      by_contra hc
      have := s3 I (fun i => tx '' N i) fun i => by_contra fun k => hc ⟨i, gd _ k⟩
      rw [← Set.image_iUnion, hN, Set.image_univ, Set.range_eq_univ.2 (pts (Qb p) W.d W.Ω W.t W.tb).1] at this
      exact s1 this
  choose q hq using (fs.2 l).1.1
  have kc (q) : Continuous fun e => Z.κ e q := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isEmbedding.continuous_iff]
    have : (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ := funext fun e => (Z.inn e q).1
    rw [this]; fun_prop
  obtain ⟨T, hT⟩ := m_near W (⋂ γ, {e | (q γ)⁻¹ * Z.κ e (q γ) ∈ (r l).ker}) (isOpen_iInter_of_finite fun γ => (fs.2 l).1.2.1.preimage (continuous_const.mul (kc _))) (by simp)
  refine rtd (Qb p) W.d W.Ω W.t W.tb _ _ T (fun s s1 s2 y z m => ?_) fun P i hP => ?_
  · obtain ⟨e, e0, e1, e2⟩ := hT s s1 s2
    have k : ∀ γ, κ' l e γ = γ := fun γ => by
      have := Set.mem_iInter.1 e0 γ
      rw [Set.mem_setOf_eq, MonoidHom.mem_ker, map_mul, map_inv, hκ, hq, inv_mul_eq_one] at this
      exact this.symm
    have := ee l n e y z (by rw [e1, e2]; exact m)
    simp only [k, e2] at this
    rw [← this]
    congr 1
    exact (MvPolynomial.map_id _).symm
  · obtain ⟨Z', W', φ, ξ, u1, u2, u3, u4, u5, u6⟩ := res p Y Z W P i hP
    obtain ⟨m, v, v1, v2⟩ := rc p Y Z' W' (G l) (h l) (r l) (x l) X _ (fun V => ρ (ξ V) l) (fun V => Φ (ξ V) l) n _ u1 u2 (fs.2 l).1 (kk Z' l) fun V hV =>
      ⟨we_of_germActsThrough (u6 V hV).2.2 (hw _).1, near_second_homology_of_germActsThrough (u6 V hV).2.2 (hw _).2, _, _, fi_of_germActsThrough (u6 V hV).2.1 (hS _), hz _ l⟩
    choose w hw' using fun b j => (u4 (v b j)).2 (u3 ▸ v1 b j)
    refine ⟨m, w, v2.mono fun a ha y hy e => ?_⟩
    rw [← u5] at hy
    obtain ⟨V, hV, rfl⟩ := hy
    have hV' := u3 ▸ hV
    rw [ha V ⟨hV'.1, hV'.2.1, ((u6 V hV).1 _).symm.trans e⟩, sp]
    congr 2; funext b j
    rw [(u6 V hV).1, ← hw' b j]; rfl
end ProPGrothendieck.SurfaceActionLimitTower.M
