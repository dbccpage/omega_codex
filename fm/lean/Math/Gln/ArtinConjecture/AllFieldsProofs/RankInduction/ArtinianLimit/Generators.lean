import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DerivationArtinianLimit
open IsLocalRing ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA
open scoped ArtinAllFields.EF.RankInduction₂.Rep

theorem exists_gens {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} (F : Fld E) (n : ℕ)
    (S : F.Lev) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → 𝒰 O F n), (∀ i, u i ∈ maximalIdeal (𝒰 O F n)) ∧
      ∀ z, ∃ (o : O) (r : ι → 𝒰 O F n), z - algebraMap O (𝒰 O F n) o - ∑ i, r i * u i ∈ sols O n S := by
  classical
  have hne : Fact (sols O n S ≠ ⊤) := ⟨Ideal.Quotient.nontrivial_iff.1 inferInstance⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal (𝒰 O F n ⧸ sols O n S))
  let u : T → 𝒰 O F n := fun i => Function.surjInv Ideal.Quotient.mk_surjective (i : 𝒰 O F n ⧸ sols O n S)
  have hu : ∀ i, Ideal.Quotient.mk (sols O n S) (u i) = i := fun i => Function.surjInv_eq _ _
  refine ⟨T, inferInstance, u, fun i => ?_, fun z => ?_⟩
  · have hi : (i : 𝒰 O F n ⧸ sols O n S) ∈ maximalIdeal _ := hT ▸ Submodule.subset_span i.2
    rw [mem_maximalIdeal, mem_nonunits_iff] at hi ⊢
    exact fun h => hi (hu i ▸ h.map _)
  · set w := z - algebraMap O (𝒰 O F n) (Ser.const O z) with hw
    have hw1 : w ∈ maximalIdeal (𝒰 O F n) := Ser.mem_max_iff.2 (by simp [hw])
    have hw2 : Ideal.Quotient.mk (sols O n S) w ∈ Submodule.span (𝒰 O F n ⧸ sols O n S)
        (Set.range fun i : T => (i : 𝒰 O F n ⧸ sols O n S)) := by
      rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
      exact hT ▸ map_nonunit _ _ hw1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw2
    refine ⟨Ser.const O z, fun i => Function.surjInv Ideal.Quotient.mk_surjective (c i), ?_⟩
    rw [← hw, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hc, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hu, Function.surjInv_eq Ideal.Quotient.mk_surjective, smul_eq_mul]

end ArtinAllFieldsProofs.DerivationArtinianLimit
