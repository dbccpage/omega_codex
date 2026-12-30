import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower
set_option linter.unusedVariables false in
theorem mapOfPreservedKernels_of_layer_properties (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) : MapOfPreservedKernels := by
  have th : NonabelianMapGeometricIff := th_head.1
  have fz : FZ := fz_of co_holds f1_holds (f3_of f1_holds f2_holds)
  have rp : ExistsUnramifiedContinuousMap := existsUnramifiedContinuousMap_holds
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na H
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A₀.t ∧ B₁ = A₀.B ∧ J₁ = A₀.J ∧ π₁ = φ ∘ A₀.π := cm
  set A₁ : Cu X Q := ⟨_, _, _, _, mp₁⟩
  obtain ⟨s₁, -, s₂, -, ne⟩ := na
  obtain ⟨K, -, rk, -⟩ := H ⊤
  have kp : ∀ (U : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → A.bz 1 l = 0 → A₁.bz 1 l = 0 := fun U l z b => by
    obtain ⟨O, le, -, h⟩ := H U
    exact h l (d1_mono (fun u hu => le hu) z fun _ _ => rfl) b
  obtain ⟨M', C', k', g', j', i'⟩ := tg
  obtain ⟨M, C, k, g, j, i⟩ := tg₀
  obtain ⟨_, _, -⟩ := rp p X hp M C P k g
  have F : ∀ (U : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → (pl p φ U.toSubgroup (fun u => l u) ∈ HodgeTateWeightZeroPart p k _ ↔ A₁.bz 1 l = 0) := fun U l z =>
    fz p X hp _ _ _ P _ A₀.mp X M C k .refl g i (U.comap φ cφ) (l ∘ φ) (continuousHom_comp_of_map_mul z cφ.continuousOn (fun _ _ _ _ => map_mul φ _ _) fun _ h => h)
  obtain ⟨f, ⟨θ, h1, h2⟩, -⟩ := (th p X.Ω P Q M M' C C' k k' φ hp g g' cφ ⟨A₀.π s₁, A₀.π s₂, by rw [map_mul, map_mul]; exact ne⟩).1 ⟨fun U ψ m => by
    obtain ⟨l, z, rfl⟩ := th_ext.1 (th_fz m)
    exact (F U l z).2 (kp U l z ((fz p X hp _ _ _ Q _ A.mp X M' C' k' .refl g' i' U l z).1 m)), by
    obtain ⟨l, z, li⟩ := rk
    have := th_ext.2 ⟨l 0, z 0, rfl⟩
    exact ⟨K, _, this.1, this.2, fun m => li.ne_zero 0 ((F K _ (z 0)).1 m)⟩⟩
  refine ⟨θ, fun s hs => ?_⟩
  let s' : X.Au := (θ.restrictScalars ℚ_[p])⁻¹ * s * θ.restrictScalars ℚ_[p]
  have e : ∀ z, s (θ z) = θ (s' z) := fun z => (θ.apply_symm_apply _).symm
  have m : s' ∈ A.J := by
    rw [j']
    refine mem_pointwiseFixer_iff.2 fun z hz => θ.injective ?_
    have hs' : s ∈ X.PointwiseFixingSubgroup M := j ▸ hs
    rw [← e, h1 ⟨z, hz⟩]
    exact mem_pointwiseFixer_iff.1 hs' _ (f ⟨z, hz⟩).2
  obtain ⟨u, u1, u2⟩ := i s hs
  obtain ⟨u', v1, v2⟩ := i' s' m
  refine ⟨s', m, e, ?_⟩
  rw [← v2, ← h2 u u' fun z => ((u1 _).symm.trans (e z)).trans (congrArg θ (v1 z)), u2]
  rfl
end ProPGrothendieck.HyperbolicCurves
