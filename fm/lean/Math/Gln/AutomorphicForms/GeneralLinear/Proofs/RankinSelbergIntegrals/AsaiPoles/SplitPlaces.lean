import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.GaloisPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.Avoidance
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.InfiniteOrderCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.ArchimedeanComponent
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.IdeleClassCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesSplitPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Hk

theorem core (hgal : Hk.St_gal) (hhk : Hk.St_hecke) (hsplit : IsobaricUniqueness.St_split) : RankinSelbergIntegrals.St_alpha := by
  intro hok k k' _ _ _ _ _ κ S S' h2 hlaw hov
  haveI : Algebra.IsQuadraticExtension k k' := ⟨h2⟩
  haveI : IsGalois k k' := inferInstance
  obtain ⟨w₀, hw₀, w₁, hne, hu⟩ := hsplit satakeSystemTheory hok k k' κ S S' hlaw hov
  have G := hgal k k'
  obtain ⟨σ, hσ⟩ := G.trans w₀ w₁ hu
  obtain ⟨μ, hconj, hpart⟩ := hhk k k' w₀
  have api := hok.api k'
  have hμ : satakeSystemTheory.Cusp ∅ (ch μ) := by
    have h := hconj 1
    have e : (fun x => μ (gal (1 : Gal(k'/k)) x)) = μ := by funext x; rw [G.one]
    rwa [e] at h
  have hinv : ∀ w, conj (μ w) = (μ w)⁻¹ := by
    intro w
    have h := (api.uni ∅ (ch μ) hμ w (Finset.notMem_empty w)).1
    simp only [ch, Multiset.map_singleton, Multiset.singleton_inj] at h
    exact h.symm
  have hne0 : ∀ w, μ w ≠ 0 := fun w =>
    (api.nrm ∅ (ch μ) hμ w (Finset.notMem_empty w)).2 (μ w) (by simp [ch])
  have hcj : satakeSystemTheory.Cusp ∅ (ch fun w => conj (μ w)) := by
    have h := api.cj ∅ (ch μ) hμ
    have e : cj (ch μ) = ch fun w => conj (μ w) := by funext w; simp [cj, ch]
    rwa [e] at h
  refine ⟨fun w => μ (gal σ w) * conj (μ w), ?_, ?_, w₀, hw₀, ?_⟩
  · have h := api.tw ∅ _ _ (hconj σ) hcj
    have e : tw (ch fun x => μ (gal σ x)) (fun w => conj (μ w)) = ch fun w => μ (gal σ w) * conj (μ w) := by
      funext w; simp [tw, ch]
    rw [e] at h
    exact api.mono ∅ S' _ (Finset.empty_subset _) h
  · intro w hw hκ
    have hv : w.under (𝓞 k) ∉ S := fun h => hw ((hov w).2 h)
    rcases hlaw _ hv with ⟨h1, -⟩ | ⟨-, u, hu', -⟩
    · exact absurd h1 hκ
    · have e1 : gal σ w = u := (hu' _).1 (G.under σ w).1
      have e2 : w = u := (hu' _).1 rfl
      show μ (gal σ w) * conj (μ w) = 1
      rw [e1, ← e2, hinv, mul_inv_cancel₀ (hne0 w)]
  · have h := hpart σ 1 (by rw [G.one, hσ]; exact hne.symm)
    rw [G.one] at h
    show ¬ IsOfFinOrder (μ (gal σ w₀) * conj (μ w₀))
    rw [hinv, ← div_eq_mul_inv]
    exact h

theorem main : NumberFieldPlaces.St_up → TwistsAndConjugates.UniformiserAndDetCompatibility → IsobaricUniqueness.St_ord → IsobaricUniqueness.St_split → RankinSelbergIntegrals.St_alpha := fun hup hpl hord hsplit =>
  core (GeneralLinearForms.Proofs₂.HeckeGaloisPlaces.main hup)
    (GeneralLinearForms.Proofs₂.HeckeCharacterExistence.main GeneralLinearForms.Proofs₂.HeckeCharacterAvoidance.main GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter.main
      (GeneralLinearForms.Proofs₂.IdeleClassCharacterExistence.main hpl hord (GeneralLinearForms.Proofs₂.HeckeArchimedeanComponent.main hpl))) hsplit

end GeneralLinearForms.Proofs₂.AsaiPolesSplitPlaces
