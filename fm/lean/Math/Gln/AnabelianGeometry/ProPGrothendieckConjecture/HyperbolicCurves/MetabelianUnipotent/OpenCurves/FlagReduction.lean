import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.HomomorphismsDetectCusps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem x5_of (fl : FillUnseenCusps) (nb : ExistsModelOfSeenCusps) (m : ThreeMatchedPointsOfLift) (u5 : U5) (h5 : H5) : X5 := by
  rintro p _ X hp Q _ _ _ _ _ _ A ok P _ _ _ _ _ _ A₂ t₂ u uq ⟨S, fS, ub⟩ ai
  have g := forAllCurveGroups_inf_kernel hp ok.1 P A₂ t₂
  have g₂ : A₂.IsStableHomTrivialSubgroup (A₂.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup) := inf_comm A₂.HomTrivialGaloisSubgroup A.HomTrivialGaloisSubgroup ▸ forAllCurveGroups_inf_kernel hp t₂ Q A ok.1
  obtain ⟨R, _, _, _, _, _, _, ⟨t₀, B₀, J, π, mp⟩, φ, v, tg, cm, q, g₀, b, se, e⟩ := fl p X hp Q A ok P A₂ t₂ u uq _ g₂ g ⟨S, fS, fun l f => (ub l f.1.1).imp fun β h => ⟨h.1, h.2.1, fun s o μ κ a c =>
    h.2.2 s o.2 μ κ a c ((exists_isTrivialOnHoms_of_mem_kernel o.1.1).elim fun ν d => (galoisActionAndLayers_holds p X hp _ A₂ t₂).2.1 s ν μ d.1 a ▸ d.2)⟩⟩ ai
  obtain ⟨⟨t, B, J', π', mp'⟩, e1, e2, n⟩ := nb p X hp Q A ok R _ tg v q se
  dsimp only at e1 e2
  subst e1 e2
  have K : ∀ {T}, A5 T → T p X R Q ⟨t, B, _, _, mp'⟩ A v := fun H => H p X hp Q A ok R ⟨t, B, _, _, mp'⟩ tg v q
  obtain ⟨ψ, A₁, θ, c, im, z⟩ := K u5 n (K m _ g₀ g b ai)
  exact ⟨ψ.comp φ, A₁, θ, c.2.2.1.trans cm.2.2.1, c.2.2.2.trans (congrArg (ψ ∘ ·) cm.2.2.2), im, fun l y => (e l y).symm.trans (congrArg (· ∘ φ) (K h5 _ g₀ g b ai n ψ A₁ θ c im z l y))⟩
end ProPGrothendieck.HyperbolicCurves
