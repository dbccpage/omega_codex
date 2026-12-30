import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.SymplecticForm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Matrix
theorem field_map_lemma_of_lemmas (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (iq : ProPGrothendieck.HyperbolicCurves.KernelIsotropy) (nq : ProPGrothendieck.HyperbolicCurves.PairingMatrixExists) : ProPGrothendieck.HyperbolicCurves.DW' := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, rj, cq⟩ := hY
  intro p _ Y S O h x sy' ch X A tg cs
  obtain ⟨N, hN⟩ := nq p Y S O h x sy' ch
  have rj := rj p Y S O h x sy' ch X A
  have cq := cq p Y S O h x sy' ch X A tg cs
  have iq := (iq p Y S O h x sy' ch X A tg cs).1
  let ev : CharacterSpace₂ p O → AnalyticFunctionAlgebra₂ p O →+* ℂ_[p] := fun ψ => (Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val.toRingHom
  have ad : ∀ ψ, N.adjugate.map (·.1 ψ) = (N.map (·.1 ψ)).adjugate := fun ψ => (ev ψ).map_adjugate N
  have dt : ∀ ψ, N.det.1 ψ = (N.map (·.1 ψ)).det := fun ψ => (ev ψ).map_det N
  refine ⟨N.adjugate, N.det, fun ζ ⟨m, t⟩ d V i => ?_, fun ψ o => ⟨by rw [ad, (hN ψ).1 o, Matrix.adjugate_one], by
    rw [dt, (hN ψ).1 o, Matrix.det_one]; exact one_ne_zero⟩⟩
  obtain ⟨ξ, e⟩ := exists_character_inv ζ
  have t' : ∀ u ∈ O, ξ.1 u ^ p ^ m = 1 := fun u o => by simp [e, t u o]
  have b := ((rj i i).2.2.2 0 ⟨duality_isCocycle_aux, by simp⟩).1 m 0 ξ ⟨by simp, fun u o => by rw [pow_add, pow_mul, t' u o]; simp⟩
  have c' := cq ξ ⟨m, t'⟩
  rw [e] at b c'
  rw [ad]
  refine adjugate_mulVec_mem_span_of_symplectic_orthogonal _ (dt ζ ▸ d) (cq ζ ⟨m, t⟩) c' ?_ ?_
  · rintro _ ⟨c, z, rfl, a⟩ _ ⟨c', z', rfl, a'⟩
    exact (iq ζ c c' ⟨m, t⟩ z z' a a').elim ((hN ζ).2.2 c c')
  · rintro _ ⟨c, z, rfl, a⟩
    rw [← (rj i i).2.1 _ c V z (by rw [b, zero_smul]; rfl), a]
    exact mul_zero _
end ProPGrothendieck.HyperbolicCurves
