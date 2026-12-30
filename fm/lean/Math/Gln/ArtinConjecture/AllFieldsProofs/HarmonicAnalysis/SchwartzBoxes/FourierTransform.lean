import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.BoxFourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.InducedPlaces
import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.SchwartzBoxes.FourierTransformOneBox

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open Matrix NumberField IsDedekindDomain
open scoped Classical

namespace ArtinAllFieldsLemmas.FourierTransformBoxes

open ArtinAllFieldsProofs.Z in
theorem P_eq {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
    (hs : Std ι E ιE) (K : Type) [Field K] [NumberField K] [Algebra E K] :
    P ι E ιE K = ArtinSoluble.X.Katz.MatrixCoordinates₂.above K (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) := by
  ext w
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨ιE, Finset.mem_singleton_self _, ?_⟩
    have := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w h
    rwa [(Finset.mem_filter.1 hσ).2] at this
  · rintro ⟨τ, hτ, h⟩
    obtain rfl := Finset.mem_singleton.1 hτ
    have hp : (p : 𝓞 K) ∈ w.asIdeal := by
      have m : (p : 𝓞 E) ∈ (w.under (𝓞 E)).asIdeal := (ArtinSoluble.Z.K.Ad.exists_induces ι _).1 ⟨τ, h⟩
      have m' : algebraMap (𝓞 E) (𝓞 K) (p : 𝓞 E) ∈ w.asIdeal := m
      rwa [map_natCast] at m'
    obtain ⟨σ, hσ⟩ := (ArtinSoluble.Z.K.Ad.exists_induces ι w).2 hp
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hσ⟩
    have h' := ArtinAllFieldsProofs.Z.X.headInduces_holds E K p ι σ w hσ
    obtain ⟨x, h1, h2⟩ := hs.split
    have hne : τ ≠ ComplexEmbedding.conjugate τ := fun e => by rw [← e] at h2; exact absurd h1 (not_lt.2 h2)
    have all : ({τ, ComplexEmbedding.conjugate τ} : Finset (E →+* ℂ)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, Embeddings.card, hs.quad])
    have m : σ.comp (algebraMap E K) ∈ ({τ, ComplexEmbedding.conjugate τ} : Finset (E →+* ℂ)) := by
      rw [all]; exact Finset.mem_univ _
    rcases Finset.mem_insert.1 m with e | e
    · exact e
    · rw [Finset.mem_singleton.1 e] at h'
      exact absurd ((h' x).1 ((h x).2 h1)) (not_lt.2 h2)

end ArtinAllFieldsLemmas.FourierTransformBoxes

theorem ArtinAllFieldsProofs.Z.X.fourierTransformOfBoxes_holds : ArtinAllFieldsProofs.Z.X.FourierTransformOfBoxes := by
  unfold ArtinAllFieldsProofs.Z.X.FourierTransformOfBoxes
  intro p _ ι E _ _ ιE hs X _ K _ _ _ n _ _ B m c x mm hmm y
  rw [ArtinAllFieldsLemmas.FourierTransformBoxes.P_eq hs K]
  exact ArtinAllFieldsLemmas.FourierTransformBoxes.fourier_sum_boxes_eq_vol_mul_sum B (ArtinAllFieldsProofs.Z.X.EmbeddingInducedPlaces ι E ιE) c x mm hmm y
