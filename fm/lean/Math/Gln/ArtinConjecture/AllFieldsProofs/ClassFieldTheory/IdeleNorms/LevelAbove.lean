import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LevelAboveStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain

namespace ArtinAllFieldsLemmas.IdeleNormLevelAbove

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K]
  {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

theorem exists_under {τ : K₁ →+* ℂ} {Q : ArtinAllFieldsProofs.Z.FinitePlaceType K₁} (h : ArtinSoluble.Z.K.Induces ι τ Q) :
    ∃ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) = w.asIdeal ∧
      ArtinSoluble.Z.K.Induces ι (τ.comp (algebraMap K K₁)) w := by
  refine ⟨⟨Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)), inferInstance,
    Ideal.IsIntegral.comap_ne_bot (R := 𝓞 K) Q.ne_bot⟩, rfl, fun x => ?_⟩
  exact h (algebraMap (𝓞 K) (𝓞 K₁) x)

theorem above_finite {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hS : S.Finite) : (ArtinAllFieldsProofs.Z.above K K₁ S).Finite := by
  refine (hS.biUnion (t := fun w => {Q : ArtinAllFieldsProofs.Z.FinitePlaceType K₁ |
    Q.asIdeal ∣ w.asIdeal.map (algebraMap (𝓞 K) (𝓞 K₁))}) fun w _ => ?_).subset ?_
  · exact Ideal.finite_factors
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 K₁)) |>.not.2 w.ne_bot)
  · rintro Q ⟨w, hw, hQ⟩
    exact Set.mem_biUnion hw (Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 hQ.ge))

variable (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) [Algebra E K] [Algebra E K₁]
  [IsScalarTower E K K₁]

theorem restrict_mem_iff (τ : K₁ →+* ℂ) :
    τ.comp (algebraMap K K₁) ∈ ArtinAllFieldsProofs.Z.Φ E ιE K ↔ τ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K₁ := by
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and, RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq E K K₁]

theorem isLevel_above {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (h : ArtinAllFieldsProofs.Z.IsLevel ι E ιE K S) :
    ArtinAllFieldsProofs.Z.IsLevel ι E ιE K₁ (ArtinAllFieldsProofs.Z.above K K₁ S) := by
  refine ⟨above_finite h.finite, ?_, ?_⟩
  · rintro Q ⟨τ, hτ, hQ⟩
    obtain ⟨w, hw, hi⟩ := exists_under ι (K := K) hQ
    exact ⟨w, h.P_sub ⟨_, (restrict_mem_iff E ιE τ).2 hτ, hi⟩, hw⟩
  · rintro Q ⟨τ, hτ, hQ⟩
    obtain ⟨w, hw, hi⟩ := exists_under ι (K := K) hQ
    exact ⟨w, h.ConjugatePlaces_subset ⟨_, fun hc => hτ ((restrict_mem_iff E ιE τ).1 hc), hi⟩, hw⟩

end ArtinAllFieldsLemmas.IdeleNormLevelAbove

theorem ArtinAllFieldsProofs.Z.B.headAboveLevel_holds : ArtinAllFieldsProofs.Z.B.HeadAboveLevel := by
  unfold ArtinAllFieldsProofs.Z.B.HeadAboveLevel
  intro p _ ι E _ _ ιE K _ _ _ K₁ _ _ _ _ _ S hS
  exact ArtinAllFieldsLemmas.IdeleNormLevelAbove.isLevel_above ι E ιE hS
