import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Assembly

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.NodalFibres AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical Topology
open scoped Pointwise Matrix IntermediateField
theorem exists_point_edges_invariant {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : HigherBaseExtension Z) (hw : ∀ x, Z.HasWeightsZeroOne₂ (W.De x) ∧ Z.HoldsNearOne (W.De x) Z.H2) (X : SenTheoryCharts.ClosedCurveField p) (u : X.Ω)
    (S : RationalPoints₂ (Qb p) W.t → NodalCurveWithGroup p Y.Q Y.g) (hS : ∀ y, Z.IsBoundedFibreOverLine (W.De y) X u (S y)) : ∃ y, StabilizesCyclicConjugates Z (ed (S y)) := by
  have lod := decompositionGroupConj_holds
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have := charZero_ambient_field W
  have := uncountable_algebraic_closure (p := p)
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨lev, -⟩ := frattiniTowerStatements_holds p Y
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := lev sg
  have kk : ∀ (Z : Ac Y) l e q, r l (Z.κ e q) = 1 ↔ r l q = 1 := fun Z l e => (fs.2 l).2.1 _ (continuous_surface_action Z e)
  choose κ' hκ using fun l e => exists_mulAut_induced_of_surjective (r l) (fs.2 l).1.1 (Z.κ e) (kk Z l e)
  choose ω ρ Φ hz using fun y l => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).1
  have h2 : ∀ l, 2 ≤ h l := fun l => by obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1; exact k.1
  have fo : ∀ l y, C.IsFormWithoutRadical (4 * h l - 4) (Φ y l) := fun l y => (chx_holds p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 (S y)).2 _ _ _ (hz y l)
  have ee := fun l n e y z (m : MovesPointTo₃ (W.π e) (Z.pr e) y z) => m_eq p Y Z _ (lod p Y Z W y).1 (G l) (h l) (r l) (x l) X _ e _ (κ' l e) _ _ _ _ _ _ _ _ n (fs.2 l).1 ((lod p Y Z W y).2 e z m)
    (lod p Y Z W z).1 (hw z).1 (hw z).2 (hκ l e) (hS y) (hS z) (hz y l) (hz z l)
  have gd := genericPointStatement_holds p W.Ω Z.E W.d W.t (fun e => (W.π e).toRingEquiv) (fun e => (Z.pr e).toRingEquiv) G κ' h (fun l => 4 * h l - 4) ρ Φ W.tb (fun e => ⟨m_t W _, W.pr e⟩)
    fun l => ⟨h2 l, fo l, fun n => ⟨?_, ee l n⟩⟩
  · by_contra hc
    let N : ℕ → Set (RationalPoints₂ (Qb p) W.t) := fun l => {y | ¬ ∀ e, ∀ q ∈ C.ProjectiveFixedPointElements (ρ y l) (Φ y l), κ' l e q ∈ C.ProjectiveFixedPointElements (ρ y l) (Φ y l)}
    have hN : ⋃ l, N l = Set.univ := Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 <| not_forall.1 fun st => by
      obtain ⟨y1, y2⟩ := nodalFibres_fy_holds p Y G r h x (S y) _ _ fs fun l => ⟨dec l, _, hz y l⟩
      refine hc ⟨y, fun e i => y2 _ (fun c => ?_) fun l => hκ l e _ ▸ st l e _ (y1 i l)⟩
      have := ((S y).marking₂ _).2.2.1 (((Z.κ e).map_eq_one_iff.1 c).trans (map_one _).symm)
      simp at this
    obtain ⟨s1, -, s3, -⟩ := sml_holds₂ (Qb p) W.d
    have := s3 ℕ (fun l => tx '' N l) fun l => by_contra fun k => by
      obtain ⟨V, K, _, _, _, μ, U, ξ, ρ', F', -, -, -, hF, hτ⟩ := gd _ k
      have : ∀ᶠ i in U, ∀ q, q ∈ C.ProjectiveFixedPointElements (ρ (V i) l) (Φ (V i) l) ↔ q ∈ C.ProjectiveFixedPointElements (ρ' l) (F' l) := eventually_all.2 fun q => by
        by_cases c : q ∈ C.ProjectiveFixedPointElements (ρ' l) (F' l)
        · exact (((hF l).2.2.1 q).1 c).mono fun i a => iff_of_true a c
        · exact (Ultrafilter.eventually_not.2 (mt ((hF l).2.2.1 q).2 c)).mono fun i a => iff_of_false a c
      obtain ⟨i, hi⟩ := this.exists
      refine (V i).2 fun e q hq => (hi _).2 ?_
      obtain ⟨τ, -, hE⟩ := hτ e
      have := mem_fx_of_eqv (hE l) (mem_fx_map_ringEquiv τ ((hi q).1 hq))
      exact this
    rw [← Set.image_iUnion, hN, Set.image_univ, Set.range_eq_univ.2 (pts_holds₂ (Qb p) W.d W.Ω W.t W.tb).1] at this
    exact s1 this
  choose q hq using (fs.2 l).1.1
  obtain ⟨T, hT⟩ := m_near W (⋂ γ, {e | (q γ)⁻¹ * Z.κ e (q γ) ∈ (r l).ker}) (isOpen_iInter_of_finite fun γ => (fs.2 l).1.2.1.preimage (continuous_const.mul (continuous_kappa_apply₃ Z _))) (by simp)
  refine algebraicOfAlgebraicOnLines_holds₂ (Qb p) W.d W.Ω W.t W.tb _ _ T (fun s s1 s2 y z m => ?_) fun P i hP => ?_
  · obtain ⟨e, e0, e1, e2⟩ := hT s s1 s2
    have k : ∀ γ, κ' l e γ = γ := fun γ => by
      have := Set.mem_iInter.1 e0 γ
      rw [Set.mem_ofPred_eq, MonoidHom.mem_ker, map_mul, map_inv, hκ, hq, inv_mul_eq_one] at this
      exact this.symm
    have := ee l n e y z (by rw [e1, e2]; exact m)
    simp only [k, e2] at this
    rw [← this]
    congr 1
    exact (MvPolynomial.map_id _).symm
  · obtain ⟨Z', W', φ, ξ, u1, u2, u3, u4, u5, u6⟩ := restrictionToLine_holds p Y Z W P i hP
    obtain ⟨m, v, v1, v2⟩ := m_rc p Y Z' W' (G l) (h l) (r l) (x l) X _ (fun V => ρ (ξ V) l) (fun V => Φ (ξ V) l) n _ u1 u2 (fs.2 l).1 (kk Z' l) fun V hV =>
      ⟨we_of_germActsThrough (u6 V hV).2.2 (hw _).1, near_second_homology_of_germActsThrough (u6 V hV).2.2 (hw _).2, _, _, fi_of_germActsThrough (u6 V hV).2.1 (hS _), hz _ l⟩
    choose w hw' using fun b j => (u4 (v b j)).2 (u3 ▸ v1 b j)
    refine ⟨m, w, v2.mono fun a ha y hy e => ?_⟩
    rw [← u5] at hy
    obtain ⟨V, hV, rfl⟩ := hy
    have hV' := u3 ▸ hV
    rw [ha V ⟨hV'.1, hV'.2.1, ((u6 V hV).1 _).symm.trans e⟩, sp]
    congr 2; funext b j
    rw [(u6 V hV).1, ← hw' b j]; rfl
theorem auxiliaryStatement_holds₂ : ProPGrothendieck.MarkedSurfaceGroups.PointWithGlobalFiniteOrbits := by
  intro p _ Y Z W we h2
  by_cases ns : ∃ x, Z.HasNoStableCyclicClass (W.De x)
  · obtain ⟨x, hx⟩ := ns
    exact ⟨x, fun z hz f => absurd f (hx z hz.1)⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  choose S hS gd using fun y => ng_of_n1 (nodalFibre_N1 nodalFibres_tg_holds) p Y Z _ (decompositionGroupConj_holds p Y Z W y).1 (we y) h2 (fun a => ns ⟨y, a⟩) X _ c.tr
  obtain ⟨y, sb⟩ := exists_point_edges_invariant W (fun x => ⟨we x, ⊤, fun e _ _ => h2 e⟩) X _ S hS
  obtain ⟨k, G, -, good, mt, fin⟩ := gd y
  have sb' : StabilizesCyclicConjugates Z G.c := fun e i => by
    obtain ⟨i', e1⟩ := mt.1.ge ⟨i, rfl⟩
    obtain ⟨l, q, hq⟩ := sb e i'
    obtain ⟨l', e2⟩ := mt.1.le ⟨l, rfl⟩
    exact ⟨l', q, by rw [e2, ← e1]; exact hq⟩
  refine ⟨y, fun z hz f => ?_⟩
  obtain ⟨i, hi⟩ := fin z hz f
  exact (actionOnGraph_holds p Y Z k G good sb').2.1 i z hi
end ProPGrothendieck.MarkedSurfaceGroups
