import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise Topology
def layerRepresentationCorner : Prop := ForAllMapsToLayers fun p _ _ X t B J Y π O h x => (∀ n (ρ : Y.Q → Matrix (Fin n) (Fin n) ℂ_[p]),
    (ContinuousOn ρ O ∧ ρ 1 = 1 ∧ ∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) → IsUnramifiedContinuousRep X t B J fun s => ρ (π s)) ∧
  ∀ (α : Ix h → ℂ_[p]) V (w : Ix h → PowerSeries ℂ_[p]) (M : ℝ), ‖α‖ ≤ 1 → (∀ i, Bd (p : ℝ)⁻¹ M (w i)) → sy (dd α 1) w = 0 →
    ∃ E : PowerSeries ℂ_[p], (∃ M', Bd (p : ℝ)⁻¹ M' E) ∧ ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → ∀ ψ c : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c →
      (∀ i, ψ (x i) = exp (z * α i) ∧ c (x i) = sv (w i) z) → CocycleForm X t B π ψ c V = sv E z
theorem layerRepresentationCorner_of_hypothesis (co : RestrictionCompositionFormRules) : layerRepresentationCorner := by
  intro p _ _ X t B J Y S π mπ O h x sy' hO
  have hp := Y.odd
  have a3 := ((systemsCocyclesSecondHomology_holds p Y _).2 h x sy').1
  obtain ⟨⟨J', eJ, hR, -⟩, cz⟩ := co p X hp t B J Y.Q π mπ O.toOpenSubgroup
  obtain rfl : J = J' := Subgroup.ext fun s => ⟨fun u => (eJ s).2 ⟨u, hO s u⟩, fun u => ((eJ s).1 u).1⟩
  refine ⟨fun n ρ k => hR n ρ k.1 k.2.1 k.2.2, fun α V ω M hα hω hs => ?_⟩
  obtain ⟨-, x, ex', a2⟩ := sy'
  obtain rfl := funext ex'
  have w := padicSimpson_w0
  have mp := lp_MP w
  obtain ⟨_, hm⟩ := homomorphismsWithGivenValues_of_cocycles w kz_holds₂ p hp
  obtain ⟨_, ks⟩ := seriesCocycleProperties_of_cocyclesWithGivenValues w kz_holds₂ p hp
  obtain ⟨m1, m2, -⟩ := hm Y.Q _ h S O x Y.pro a2 a3
  obtain ⟨k1, -, -⟩ := ks Y.Q _ h S O x Y.pro a2 a3
  obtain ⟨zl, lx, nl⟩ := m1 α
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r0 := inv_pos.2 p0
  obtain ⟨c, cx, hc⟩ := k1 α _ M ω r0 (by rwa [inv_mul_cancel_right₀ p0.ne']) hω hs
  have n1 : ∀ a ∈ O.toSubgroup, ‖NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Y.Q)) α a‖ ≤ 1 := fun a u => (nl a u).1.trans hα
  clear nl m1 k1
  generalize NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Y.Q)) α = l at *
  have ad : ∀ a ∈ O.toSubgroup, ∀ b ∈ O.toSubgroup, l (a * b) = l a + l b := fun a u b v => by simpa using (zl.2.2.2 a u b v).2
  have l1 : l 1 = 0 := twistedCocycle_apply_one₂ zl
  have c1 : c 1 = 0 := by simpa [l1, expSeries_zero₃] using (hc 1 (one_mem _)).2.1 1 (one_mem _)
  have R : IsUnramifiedContinuousRep X t B J fun s => !![1, l (π s); 0, 1] := hR 2 _ (twistedCocycle_upperTriangular_rep zl).1 (twistedCocycle_upperTriangular_rep zl).2.1 (twistedCocycle_upperTriangular_rep zl).2.2
  have cc : ∀ s ∈ J, ∀ s' ∈ J, c (π (s * s')) = c (π s) + ex (l (π s)) * c (π s') :=
    fun s u s' v => by rw [← (hc _ (hO s u)).2.1 _ (hO s' v), mπ.mul s u s' v]
  have gc : ∀ δ > 0, AutomorphismCondition X fun s => Bd ‖(p : ℂ_[p])‖ δ (c (π s)) := fun δ e => by
    have := (hc 1 (one_mem _)).2.2 δ e
    simp only [c1, sub_zero] at this
    obtain ⟨A, a, o, m⟩ := mem_nhds_iff.1 this
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    rw [norm_prime_eq_inv₂]
    exact automorphismCondition_mono (mπ.con N.toOpenSubgroup) fun s u => a (hN u)
  obtain ⟨E, M', b, v, -⟩ := corner_analytic_on_disc (c := fun s => c (π s)) R cc fieldNaturality_holds an_holds₃ hp mπ.ft (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) gc
    (fun W u s v e => by simp only [mπ.ur W u s v e, c1]) V.2
  rw [norm_prime_eq_inv₂] at b v
  refine ⟨E, ⟨_, b⟩, fun z hz ψ c' zc hx => ?_⟩
  have nz : ∀ a ∈ O.toSubgroup, ‖z * l a‖ ≤ (p : ℝ)⁻¹ := fun a u => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (n1 a u)).trans hz.le
  have xp := fun a u b v => ((w.1 p ℂ_[p] hp norm_one.le).1 _ _ (nz a u) (nz b v)).2
  have m := fun f N (k : Bd (p : ℝ)⁻¹ N f) => (mp p f _ N hp k).2 z hz
  have := m2 ψ c' (fun a => exp (z * l a)) (fun a => sv (c a) z) zc ⟨fun a u => ?_, continuousOn_of_eventually_norm_sub_le fun a u δ e => ((hc a u).2.2 δ e).mono fun b k => ?_, by simp [l1], fun a u b v => ⟨?_, ?_⟩⟩
    (funext fun i => (hx i).1.trans (by rw [← lx]; rfl)) (funext fun i => (hx i).2.trans (by rw [← cx]; rfl))
  · rw [(cz ψ c' zc).1 _ _ (fun a u => (this a u).1) (fun a u => (this a u).2), ← v z hz]; rfl
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 ((zl.2.1 a u).tendsto.const_mul z)).congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun b k => (xp b k a u).1.symm
  · have := ((m _ _ k).2.1 _ _ (hc a u).1).1
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]; exact (m _ _ k).1
  · simp only [ad a u b v, mul_add]; exact (xp a u b v).2 (Commute.all _ _)
  · have q := (m _ _ (hc a u).1).2.2 (l a) (by rw [inv_mul_cancel_right₀ p0.ne']; exact n1 a u)
    simp only [(hc a u).2.1 b v]
    rw [((m _ _ (hc a u).1).2.1 _ _ (bd_one_mul r0.le q.1 (hc b v).1)).1, ((m _ _ q.1).2.1 _ _ (hc b v).1).2, q.2]
end ProPGrothendieck.HyperbolicCurves
