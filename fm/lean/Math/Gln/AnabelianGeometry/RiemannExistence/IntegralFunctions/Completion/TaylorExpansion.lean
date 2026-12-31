import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Completion.Statement
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Completion.TaylorLemmas

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

theorem taylorApproxAlongSection_proof : TaylorApproxAlongSection := by
  unfold TaylorApproxAlongSection
  intro n h hh Y _ p hp hfin b hb x V s hV hxV hs hps N
  obtain ⟨hbc, d, Nn, a, hbroot⟩ := hb
  have hVh : ∀ w ∈ V, eval w h ≠ 0 := by
    intro w hw
    have := (p (s w)).2
    simp only [NonvanishingLocus₃, Set.mem_ofPred_eq] at this
    rwa [hps w hw] at this
  have hg : ContinuousOn (fun w => b (s w)) V := hbc.comp_continuousOn hs
  have hroot : ∀ w ∈ V, b (s w) ^ d + ∑ i : Fin d, (eval w (a i) / eval w h ^ Nn) * b (s w) ^ (i : ℕ) = 0 := by
    intro w hw
    have := hbroot (s w)
    beta_reduce at this
    rwa [hps w hw] at this
  obtain ⟨R0, hR0, hball⟩ := Metric.isOpen_iff.1 hV _ hxV
  have hR : 0 < R0 / 2 := by linarith
  have hcb : Metric.closedBall (x : Fin n → ℂ) (R0 / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨P, C, hPC⟩ := taylor_completion_lemma11 (fun w => b (s w)) (x : Fin n → ℂ) (R0 / 2) hR (hg.mono hcb)
    (fun ζ hζ i => completion_lemma7 h d Nn a _ V hV hg hVh hroot ζ (hcb hζ) i) N
  exact ⟨P, C, R0 / 2 / 2, by linarith, fun w hw => hPC w hw⟩

end NonPolarizableAndCovers

end
