import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem cm_field_half_places_suffice_of_lemmas : NumberFieldExtensionPair → ExtensionPairSecondProperty → ExtensionPairComparison → LocalGaloisLemmaAtPrime → CMFieldHalfPlacesSuffice := by
  intro hAE hTR hGF hCI p _ K Ω _ _ _ _ _ P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ n s M M' l F hF hC hs hl h
  have := isProfiniteGroup_galoisGroup K Ω
  let S : Set (Ideal (𝓞 Ω)) := {w | w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w ∧ ∃ J : Subgroup (Ω ≃ₐ[K] Ω),
    J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ β, Eqv M M' l J β}
  have key : ∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ w ∈ S,
      (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v := by
    intro v hv hp
    obtain ⟨w, J, hw, rfl, hJ, hL⟩ := h v hv hp
    exact ⟨w, ⟨hw, by simpa [Ideal.mem_comap] using hp, J, hJ, (hTR p _ P E P' E' n _ s M M' l J).1 hL⟩, rfl⟩
  choose J hJ hE using fun w : S => w.2.2.2
  obtain ⟨v, hv, hp⟩ := gal_place (maximalRealSubfield K) p
  obtain ⟨w₀, h₀, -⟩ := key v hv hp
  obtain ⟨α, hα⟩ := hE ⟨w₀, h₀⟩
  obtain ⟨g, -, hg⟩ := hCI p K Ω w₀ h₀.1 h₀.2.1
  exact hGF p _ P E P' E' n _ s M M' l α ⟨g, hg⟩ (hAE p K Ω P E P' E' n s M M' l S J ⟨w₀, h₀⟩ α hl
    (fun w => ⟨w.2.1, w.2.2.1, hJ w, hE w⟩) hα (Or.inr ⟨⟨F, hF, hC, hs⟩, key⟩))
end ProPGrothendieck.MeasureValuedCocycles
