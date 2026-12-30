import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingHypotheses

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem quo_main_atEveryPrime : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspFillingAtEveryPrime p := by
  intro hG1Q H0 F _ _ _ _ _ _ ρ g n α β x hyp m J hJ hm hgm
  have hA := hyp.1.2.2.2.2.1
  have hM := hyp.2.2
  let S : Set (Fin n) := (Set.range J)ᶜ
  let π : F →* F ⧸ quo_N x S := QuotientGroup.mk' (quo_N x S)
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have he : ∀ σ z, π (ρ σ z) = quo_rho ρ hA x hM S σ (π z) :=
    fun σ z => (quo_rho_mk ρ hA x hM S σ z).symm
  have hkill : ∀ b, b ∉ Set.range J → π (x b) = 1 := by
    intro b hb
    refine (QuotientGroup.eq_one_iff _).2 ((quo_N_mem x S _).2 fun W _ _ hW => hW b hb)
  refine ⟨F ⧸ quo_N x S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, quo_rho ρ hA x hM S, fun j => π (α j), fun j => π (β j), fun a => π (x (J a)),
    π, ?_, hπ, hs, he, fun j => ⟨rfl, rfl⟩, fun a => rfl, hkill⟩
  refine quo_transfer_atEveryPrime ρ _ π hπ hs he α β x J hJ hm hgm hyp
    (hG1Q H0 F ρ _ _ π hπ hs he hyp.1).1 (quo_rho_act ρ hA x hM S) hkill ?_
  intro P _ _ _ t0 h00 h0x z hz
  have hz' : z ∈ quo_N x S := (QuotientGroup.eq_one_iff z).1 hz
  exact (quo_N_mem x S z).1 hz' t0.ker (h00 {1}) inferInstance fun b hb => h0x b hb

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
