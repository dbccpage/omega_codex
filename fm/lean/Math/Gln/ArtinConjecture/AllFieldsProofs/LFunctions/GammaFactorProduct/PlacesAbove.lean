import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.PlacesAboveStatement
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LevelAbove
import Gln.ArtinConjecture.AllFieldsProofs.Lattices.SelfDualVolume.CompletionEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open ArtinSoluble.Z.K (Induces)

namespace ArtinAllFieldsLemmas.PlacesAbovePrime₂

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K]

omit [NumberField E] in
theorem finite_P : (ArtinAllFieldsProofs.Z.P ι E ιE K).Finite := by
  have hex : ∀ σ : K →+* ℂ, ∃! w, Induces ι σ w := ArtinSoluble.Z.K.Ad.existsUnique_induces ι
  refine (Set.finite_range fun σ : K →+* ℂ => (hex σ).exists.choose).subset ?_
  rintro w ⟨σ, -, hw⟩
  exact ⟨σ, (hex σ).unique (hex σ).exists.choose_spec hw⟩

variable {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁]

theorem mem_P_iff (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) (Q : ArtinAllFieldsProofs.Z.FinitePlaceType K₁) :
    Q ∈ ArtinAllFieldsProofs.Z.P ι E ιE K₁ ↔ ∃ w ∈ ArtinAllFieldsProofs.Z.P ι E ιE K, ArtinAllFieldsProofs.Z.Over K K₁ Q w := by
  constructor
  · rintro ⟨τ, hτ, hQ⟩
    obtain ⟨w, hw, hi⟩ := ArtinAllFieldsLemmas.IdeleNormLevelAbove.exists_under ι (K := K) hQ
    exact ⟨w, ⟨_, (ArtinAllFieldsLemmas.IdeleNormLevelAbove.restrict_mem_iff E ιE τ).2 hτ, hi⟩, hw⟩
  · rintro ⟨w, hw, hQw⟩
    unfold ArtinAllFieldsProofs.Z.Over at hQw
    obtain ⟨σ, -, hσ⟩ := id hw
    have hp : (p : 𝓞 K) ∈ w.asIdeal := (ArtinSoluble.Z.K.Ad.exists_induces ι w).1 ⟨σ, hσ⟩
    rw [← hQw, Ideal.mem_comap, map_natCast] at hp
    obtain ⟨τ, hτ⟩ := (ArtinSoluble.Z.K.Ad.exists_induces ι Q).2 hp
    obtain ⟨w', hw', hi⟩ := ArtinAllFieldsLemmas.IdeleNormLevelAbove.exists_under ι (K := K) hτ
    have he : w' = w := HeightOneSpectrum.ext (hw'.symm.trans hQw)
    subst he
    exact ⟨τ, (ArtinAllFieldsLemmas.IdeleNormLevelAbove.restrict_mem_iff E ιE τ).1
      (ArtinAllFieldsLemmas.CompletionEmbeddings.induces_mem_phi hs hw hi), hτ⟩

end ArtinAllFieldsLemmas.PlacesAbovePrime₂

theorem ArtinAllFieldsProofs.Z.B.headPAbove_holds : ArtinAllFieldsProofs.Z.B.HeadPAbove := by
  unfold ArtinAllFieldsProofs.Z.B.HeadPAbove
  intro p _ ι E _ _ ιE hs K _ _ _ K₁ _ _ _ _ _
  exact ⟨ArtinAllFieldsLemmas.PlacesAbovePrime₂.finite_P, ArtinAllFieldsLemmas.PlacesAbovePrime₂.mem_P_iff hs⟩
