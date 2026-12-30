import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.RegularParameters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.GaugedNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {𝔩 : Ideal (𝔹 O D)}

theorem gaugeIdeal_le (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) : gaugeIdeal O γ ≤ ordinaryBlockComponent O D := by
  rw [Uniserial.ordinaryBlockComponent_eq U γ hγ]
  refine le_trans ?_ (le_sat U.prime)
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro _ ⟨v, i, k, ho, rfl⟩
  exact Set.mem_insert_of_mem _ ⟨v, Or.inr ⟨i, k, ho, rfl⟩⟩

theorem w_mem_ordinaryBlocks_of_uniserial (U : Uniserial 𝔩) : (uB O D).w ∈ ordinaryBlockComponent O D := by
  obtain ⟨V, hV⟩ := U.exists_isLocal
  have := (hV.toIsRibbon.pow_mul 1 0 1).2 (by rw [hV.zero]; trivial)
  rw [← hV.one]
  simpa using this

theorem exists_isLocal_gauge (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ V, IsLocal V 𝔩 ∧ ∀ m, gaugeIdeal O γ ≤ V m := by
  obtain ⟨hJ, -⟩ := U.regAt
  obtain ⟨hJ', hn⟩ := regAt_gauge U γ hγ
  obtain ⟨V, hR, hF, hl⟩ := exists_ribbon hJ hJ' (uniserial_ordinaryBlockComponent (O := O) (D := D)).prime (gaugeIdeal_le U γ hγ) (w_mem_ordinaryBlocks_of_uniserial U) hn
  exact ⟨V, ⟨hR, fun m => le_sup_left.trans (hl m), hF⟩, hl⟩

end ArtinAllFieldsProofs.GaugedNormalField
