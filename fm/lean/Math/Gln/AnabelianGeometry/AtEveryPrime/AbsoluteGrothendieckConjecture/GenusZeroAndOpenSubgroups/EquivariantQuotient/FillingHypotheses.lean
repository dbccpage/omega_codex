import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
variable {H0 : Subgroup (padicInertiaSubgroup p)}

theorem quo_transfer_atEveryPrime (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E)
    (hπ : Continuous π) (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    {g n m : ℕ} (α β : Fin g → F) (x : Fin n → F) (J : Fin m → Fin n) (hJ : StrictMono J)
    (hm : 1 ≤ m) (hgm : 3 ≤ 2 * g + m) (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) (hG1 : openSubgroupHomologyHodgeTate p H0 E ρ')
    (hAct : isJointlyContinuousAction p H0 E ρ') (hkill : ∀ b, b ∉ Set.range J → π (x b) = 1)
    (hker : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t0 : F →* P,
      IsLocallyConstant t0 → (∀ b, b ∉ Set.range J → t0 (x b) = 1) → ∀ z, π z = 1 → t0 z = 1) :
    MarkedGaloisHypothesesAtEveryPrime p H0 E ρ' (fun j => π (α j)) (fun j => π (β j)) (fun a => π (x (J a))) := by
  have hM := quo_mark π hπ hs α β x J hJ hm hgm hyp.2.1 hkill hker
  have hF : IsFreeProP p (⊤ : Subgroup E) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact quo_free _ _ _ hM
  exact ⟨⟨hyp.1.1, hyp.1.2.1, proP_of_continuous_surjective π hπ hs hyp.1.2.2.1, hF, hAct, hG1⟩, hM,
    quo_marked ρ ρ' π hπ he x J hyp.2.2⟩

end

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
