import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.RowwiseSmoothing
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
noncomputable section
namespace ArtinGaloisProofs.RankinSelbergIndexShift
open LocalCorrespondence LocalCorrespondence.LF

theorem quot_congr' {x : LocalCorrespondence.LF} {P Ψ Ψ' e : ℂ → ℂ} (h : LocalCorrespondence.Quot x P Ψ e) (c : ℝ)
    (hc : ∀ s : ℂ, c < s.re → Ψ s = Ψ' s) : LocalCorrespondence.Quot x P Ψ' e := by
  obtain ⟨h1, c', h2⟩ := h
  refine ⟨h1, max c c', fun s hs => ?_⟩
  rw [h2 s (lt_of_le_of_lt (le_max_right _ _) hs), hc s (lt_of_le_of_lt (le_max_left _ _) hs)]

theorem index_shift_of_smoothing_identities (hA : ArtinGalois.EllipticWhittakerLocal.BoxSmoothingZetaIdentity) (hB : ArtinGalois.EllipticWhittakerLocal.BoxSmoothingDualZetaIdentity) : ArtinGalois.EllipticWhittakerLocal.JShiftSt := by
  intro x D n m σ τ P Pd ε hm hmn hσ hτ hLE ω hω V hV W' hW'
  obtain ⟨l₀, c, hA'⟩ := hA x D n m σ τ hm hmn hσ hτ V hV W' hW'
  obtain ⟨c', hB'⟩ := hB x D n m σ τ hm hmn hσ hτ V hV W' hW'
  obtain ⟨l, hl, hdual⟩ := hB' l₀
  obtain ⟨hmem, hpsi⟩ := hA' l hl
  obtain ⟨e, e', q, q', fe⟩ := ((hLE ω hω).1 hmn).2.2
    (LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (ArtinGalois.EllipticWhittakerLocal.boxSmoothing D n m l V) W',
      LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (ArtinGalois.EllipticWhittakerLocal.boxSmoothing D n m l V))) (LocalCorrespondence.tilde W'))
    ⟨_, hmem, W', hW', rfl⟩
  exact ⟨e, e', quot_congr' q c hpsi, quot_congr' q' c' hdual, fun s => fe s⟩

end ArtinGaloisProofs.RankinSelbergIndexShift

theorem ArtinGalois.EllipticWhittakerLocal.jShift3_holds : ArtinGalois.EllipticWhittakerLocal.JShift3 := by
  unfold ArtinGalois.EllipticWhittakerLocal.JShift3
  exact ArtinGaloisProofs.RankinSelbergIndexShift.index_shift_of_smoothing_identities
