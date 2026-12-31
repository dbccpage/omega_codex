import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMapGluing.ExhaustingSubfields

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J
theorem completeTargetForStructures_of_formMap (bz : FormMapOverConstants) (i3 : I3) : CompleteTargetForStructures := by
  intro p _ _ X t₀ B J Y S π hM k0 hD hK hR
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨T, i, t, D, D', A⟩ := GeometricIsomorphismCriterion.exists_isSmoothFibreTower S k0
  obtain ⟨G, _, _, r, h, x, fs, -⟩ := j_lev weightCriterion_sy_holds p Y sg
  obtain ⟨N, hN⟩ := tower_allTowerPrimeProperty p _ Y.Q _ _ sg T A.auxiliaryFullCondition
  choose ω ρ F c using fun l => (chx_holds p Y.Q _ Y.g _ _ _ Y.pro (fs.2 l).1 S).1
  choose w w0 w1 w2 using fun l => subfieldGluing_lev A (r l) (c l)
  obtain ⟨β, b1, b2⟩ := bz p X t₀ B J Y S π hM G r h x ω ρ F k0 fs (fun l => ⟨hD _ _ (x l) ⟨(fs.2 l).1.2.1, (fs.2 l).1.2.2.1⟩, c l⟩) hK hR
  have e0 : ∀ l j, ω l j 1 0 = i (w l j) := fun l j => by rw [w0]; simp [twistedEmbeddingPi_apply, twistedEmbedding_apply]
  simp only [e0] at b1 b2
  obtain ⟨l₀, h₀⟩ := eventually_atTop.1 (b2.and (fs.1.2 N))
  have h1 := fun l => h₀ (l + l₀) (Nat.le_add_left _ _)
  choose θ hθ using fun l => (i3 p X Y.odd t₀ B Y T _ (r _) _ (w _) _ _ _ hM.rc.1 (w2 _) (h1 l).1).2
  have rt' := fun l => hN _ _ _ _ _ (fs.1.1 _).2 (h1 l).2 (w1 _)
  have cf : ∀ N : OpenSubgroup Y.Q, ∀ᶠ l in atTop, (r (l + l₀)).ker ≤ N := fun N => (tendsto_add_atTop_nat l₀).eventually (fs.1.2 N)
  have h3 : ∀ z, ∀ᶠ m in atTop, z ∈ rt T (w (m + l₀)) := fun z => by
    obtain ⟨N, hN⟩ := one_lev T z
    exact (cf N).mono fun m h => rt' m ▸ one_le T h hN
  obtain ⟨τ, hτ⟩ := glued_fieldMap_equivariant (fun l => w (l + l₀)) (fun l => rt T (w (l + l₀))) (fun _ => rfl) (β.comp i.toLinearMap) θ hθ h3 fun l => by
    filter_upwards [cf ⟨_, (fs.1.1 (l + l₀)).2⟩] with m e
    exact ⟨by rw [rt', rt']; exact one_le T e, subfieldGluing_mono A (w0 _ ▸ c (l + l₀)) (w0 _ ▸ c (m + l₀)) e⟩
  have eq : ∀ s ∈ J, ∀ z, s (τ z) = τ (T.af (π s) z) := fun s hs => hτ (s : X.Ω →+* X.Ω) (T.af (π s) : T.KK →+* T.KK) (T.lin.1 _) (fun a => mem_Fx_iff_forall_apply_eq.1 (hM.rc.2.2.1 hs) _ ⟨a, rfl⟩)
    (fun l => by rw [rt']; exact fun z => af_apply_mem_fx_of_normal T inferInstance _) fun l j => ⟨_, (w2 _).2.1 _ j, b1 _ j s hs⟩
  have tr : Transcendental (Qb p) (τ t) := fun a => S.tr (A.it ▸ ((isAlgebraic_algHom_iff τ τ.injective).1 a).algHom i)
  obtain ⟨Θ, hΘ⟩ := GeometricIsomorphismCriterion.exists_algEquiv_extending_of_isAlgebraic τ i .refl (isAlgebraic_of_mem_of_transcendental ⟨t, rfl⟩ tr) (isAlgebraic_of_mem_of_transcendental ⟨t, A.it⟩ S.tr)
  refine ⟨Θ, fun s hs => ?_⟩
  let s' : S.X.Au := ((Θ.restrictScalars ℚ_[p]).trans s).trans (Θ.symm.restrictScalars ℚ_[p])
  have e1 : ∀ z, s (Θ z) = Θ (s' z) := fun z => (Θ.apply_symm_apply _).symm
  have e2 : ∀ z, s' (i z) = i (T.af (π s) z) := fun z => Θ.injective (by rw [← e1, hΘ, hΘ]; exact eq s hs z)
  have m : s' ∈ S.X.PointwiseFixingSubgroup (S.M 0) := mem_Fx_iff_forall_apply_eq.2 (by
    rw [← A.img]
    rintro _ ⟨z, m, rfl⟩
    exact (e2 z).trans (congrArg i ((tower_mem_fixedField_top_iff T z).1 m _)))
  exact ⟨s', m, e1, T.inj (RingEquiv.ext fun z => i.injective ((A.eqv s' m z).trans (e2 z)))⟩
end ProPGrothendieck.HyperbolicCurves
