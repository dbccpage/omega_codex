import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.InversionAtIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
noncomputable section
namespace ArtinGaloisProofs.a5e_perform
open ArtinGalois.EllipticWhittakerLocal

theorem main (hE : EllipticLevelIsSupercuspidal) (hS : SupercuspidalWhittakerMirabolicSupport) : PerFormSt := by
  intro F k _ _ _ _ _ G Q m e ϖ ψ₀ β L σ₁ σ₂ Λ₁ Λ₂ _ hDy he hu hψ hβ hL hc _ hD h₁ h₂ hn₁ hn₂
  have hs : σ₁.SC := hE _ _ e σ₁ (by omega) (ArtinGaloisProofs.WhittakerPeriodBounds.ell_of_isCInd_of_irreducible_charpoly he hu hψ hβ hL hc)
  refine ⟨ArtinGaloisProofs.WhittakerPeriodBounds.periodBilinForm Q hS hs h₁ h₂, fun h0 => ?_,
    fun g a b => ArtinGaloisProofs.WhittakerPeriodBounds.periodBilinForm_invariant Q hS hs hD h₁ h₂ g a b,
    fun a b => ⟨fun g => ArtinGaloisProofs.WhittakerPeriodBounds.phi_eq Q σ₂ _ Λ₂ b g, fun s h => ?_⟩⟩
  · obtain ⟨a, ha⟩ : ∃ a, Λ₁ a ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hn₁ (LinearMap.ext hh)
    obtain ⟨b, hb⟩ : ∃ b, Λ₂ b ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hn₂ (LinearMap.ext hh)
    have key := ArtinGaloisProofs.SplitInversionFormula.at_one Q hS hDy hs hD (ArtinGaloisProofs.WhittakerPeriodBounds.Wf_mem h₁ a) (ArtinGaloisProofs.WhittakerPeriodBounds.Wf_mem h₂ b)
    have hz : ∀ s, Q.SplitTestFunctionOfWhittaker (ArtinGaloisProofs.WhittakerPeriodBounds.WhittakerFunctionOfVector₂ σ₁ Λ₁ a) (ArtinGaloisProofs.WhittakerPeriodBounds.WhittakerFunctionOfVector₂ σ₂ Λ₂ b) s = 0 := fun s => by
      by_cases hs0 : s.det = 0
      · exact ArtinGaloisProofs.WhittakerPeriodBounds.phi_zero Q _ _ hs0
      · obtain ⟨g, rfl⟩ : ∃ g : Q.x.G (m + 1), g.val = s := ⟨GeneralLinearGroup.mkOfDetNeZero s hs0, rfl⟩
        rw [ArtinGaloisProofs.WhittakerPeriodBounds.phi_eq, ← ArtinGaloisProofs.WhittakerPeriodBounds.periodBilinForm_apply Q hS hs h₁ h₂, h0]
        rfl
    simp only [hz, zero_mul, integral_zero] at key
    simp [ArtinGaloisProofs.WhittakerPeriodBounds.WhittakerFunctionOfVector₂, ha, hb] at key
  · refine ArtinGaloisProofs.WhittakerPeriodBounds.phi_zero Q _ _ ?_
    by_contra hne
    exact h (isUnit_iff_ne_zero.2 hne)

end ArtinGaloisProofs.a5e_perform

theorem ArtinGalois.EllipticWhittakerLocal.d6PerForm_holds : ArtinGalois.EllipticWhittakerLocal.D6PerForm := by
  unfold ArtinGalois.EllipticWhittakerLocal.D6PerForm
  exact fun hE hS _ _ => ArtinGaloisProofs.a5e_perform.main hE hS
