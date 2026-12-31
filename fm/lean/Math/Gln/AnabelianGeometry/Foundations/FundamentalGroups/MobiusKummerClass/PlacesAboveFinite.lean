import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G


theorem finite_valuationSubring_comap_eq_of_isGalois (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (V : ValuationSubring K) :
    {W : ValuationSubring L | W.comap (algebraMap K L) = V}.Finite := by
  rcases Set.eq_empty_or_nonempty {W : ValuationSubring L | W.comap (algebraMap K L) = V} with h | ⟨W₀, hW₀⟩
  · rw [h]; exact Set.finite_empty
  let f : (L ≃ₐ[K] L) → ValuationSubring L := fun σ => W₀.comap (σ.symm : L →+* L)
  refine (Set.finite_range f).subset ?_
  intro W hW
  have htr : ∀ a : K, algebraMap K L a ∈ W₀ ↔ algebraMap K L a ∈ W := by
    intro a
    have h1 : a ∈ W₀.comap (algebraMap K L) ↔ a ∈ W.comap (algebraMap K L) := by
      rw [hW₀, (hW : W.comap (algebraMap K L) = V)]
    simpa [ValuationSubring.mem_comap] using h1
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K L inferInstance W₀ W htr
  refine ⟨σ, ?_⟩
  ext x
  change σ.symm x ∈ W₀ ↔ x ∈ W
  rw [← hσ (σ.symm x)]
  simp

theorem pow_mem_valuationSubring_iff₂ {L : Type} [Field L] (W : ValuationSubring L) (x : L) {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ W ↔ x ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hn

theorem valuationSubring_eq_of_isPurelyInseparable (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] (W₁ W₂ : ValuationSubring L)
    (h : W₁.comap (algebraMap K L) = W₂.comap (algebraMap K L)) : W₁ = W₂ := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  have := hq
  ext x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K q x
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos K q).ne'
  rw [← pow_mem_valuationSubring_iff₂ W₁ x hqn, ← pow_mem_valuationSubring_iff₂ W₂ x hqn, ← hy]
  have h1 : y ∈ W₁.comap (algebraMap K L) ↔ y ∈ W₂.comap (algebraMap K L) := by rw [h]
  simpa [ValuationSubring.mem_comap] using h1


theorem finite_places_above : PadicSections.G.ValuationRingsAboveFinsetFinite := by
  intro K' _ M hM S hS
  let Ω := HE.Cl K'
  let N := IntermediateField.normalClosure K' M Ω
  let Sp := separableClosure K' N
  have hN : ∀ V : ValuationSubring K',
      {W : ValuationSubring N | W.comap (algebraMap K' N) = V}.Finite := by
    intro V
    let r : ValuationSubring N → ValuationSubring Sp := fun W => W.comap (algebraMap Sp N)
    refine Set.Finite.of_finite_image ?_ ?_ (f := r)
    · refine (finite_valuationSubring_comap_eq_of_isGalois K' Sp V).subset ?_
      rintro _ ⟨W, hW, rfl⟩
      change (W.comap (algebraMap Sp N)).comap (algebraMap K' Sp) = V
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact hW
    · intro W₁ _ W₂ _ h
      exact valuationSubring_eq_of_isPurelyInseparable Sp N W₁ W₂ h
  have hNS : {W : ValuationSubring N | W.comap (algebraMap K' N) ∈ S}.Finite := by
    refine (hS.biUnion fun V _ => hN V).subset ?_
    intro W hW
    exact Set.mem_biUnion hW rfl
  refine (hNS.image fun W => W.comap (algebraMap M N)).subset ?_
  intro u hu
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₇ (algebraMap M N) u
  refine ⟨W, ?_, hW⟩
  change W.comap (algebraMap K' N) ∈ S
  rw [IsScalarTower.algebraMap_eq K' M N, ← ValuationSubring.comap_comap, hW]
  exact hu

end G
end PadicSections
