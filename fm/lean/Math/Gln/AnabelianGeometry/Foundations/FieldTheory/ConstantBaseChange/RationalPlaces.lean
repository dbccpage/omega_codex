import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.FinitelyManyPlaces

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem hasRationalPlaceData_constantExtension (hAb : FiniteValuationsAbove) (p : ℕ) (hp : p.Prime) {K' : Type} [Field K']
    (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k] [Algebra k K2] [Finite k]
    [FiniteDimensional K' K2] (n : ℕ) (hn : 1 ≤ n)
    (S : Set (ValuationSubring K2)) (hS' : ∀ v ∈ S, v ≠ ⊤) {ι : Type} (ys : ι → K2) (i0 : ι)
    (hy0 : Transcendental k (ys i0)) (P0 : k[X]) (hP0 : P0 ≠ 0)
    (hpow0 : ∀ a : Cl K', P0.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (Q : ι → k[X]) (hQ : ∀ i, Q i ≠ 0)
    (hpowQ : ∀ i, ∀ a : Cl K', (Q i).eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a)
    (N5 : ι → k[X]) (hN5P0 : N5 i0 ∣ P0) (hN5Q : ∀ i, N5 i ∣ Q i) (th5 : ι → K2)
    (hth5 : ∀ i, ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
      B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
      (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a (N5 i) = 0 →
        ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
      IsMonogenicModelData k3 (constantExtensionInclusion₂ K2 p n (ys i)) Fs (constantExtensionInclusion₂ K2 p n (th5 i)))
    (N6 : ι → k[X]) (hN6Q : ∀ i, N6 i ∣ Q i)
    (hG : ∀ i, ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
      B.IsFunField k3 (constantExtensionInClosure K2 p n) → ∀ Fs : Finset k3, (0 : k3) ∉ Fs →
      (∀ b ∈ Fs, Polynomial.eval₂ (constantsEmbedding₂ K2 k)
        ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') (Q i) = 0) →
      (∀ a : Cl K', a ≠ 0 → Polynomial.eval₂ (constantsEmbedding₂ K2 k) a (N6 i) = 0 →
        ∃ b ∈ Fs, ((algebraMap k3 (constantExtensionInClosure K2 p n) b : constantExtensionInClosure K2 p n) : Cl K') = a) →
      ∃ Kt : IntermediateField (constantExtensionInClosure K2 p n) (AlgebraicClosure (constantExtensionInClosure K2 p n)),
        FiniteDimensional (constantExtensionInClosure K2 p n) Kt ∧
        IsGalois (IntermediateField.adjoin k3
          {(algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i)))}) Kt ∧
        B.IsFunField k3 Kt ∧
        (∃ tht : Kt, IsMonogenicModelData k3 (algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i))) Fs tht) ∧
        ∀ v ∈ NonUnitPlacesOfTranslates k3 (algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i))) Fs,
          Nat.card (IsLocalRing.ResidueField v) = Nat.card k3)
    (U : Set (ValuationSubring K2)) (hU : U.Finite)
    (hUdef : ∀ u : ValuationSubring K2, u ≠ ⊤ →
      (u.valuation (ys i0) ≠ 1 ∨ u.valuation (aeval (ys i0) P0) ≠ 1) → u ∈ U)
    (hS0 : ∀ v ∈ S, ys i0 ∈ v → v.valuation (aeval (ys i0) P0) < 1)
    (hQU : ∀ i, ∀ u : ValuationSubring K2, u ≠ ⊤ → (u ∈ S ∨ u ∈ U) → ys i ∈ u →
      u.valuation (aeval (ys i) (Q i)) < 1) :
    ∃ T : Set (ValuationSubring (constantExtensionInClosure K2 p n)), T.Finite ∧ (∀ v ∈ T, v ≠ ⊤) ∧
      (∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
        B.IsFunField k3 (constantExtensionInClosure K2 p n) →
        ∃ (F₀ : Finset k3) (th₀ : constantExtensionInClosure K2 p n), IsMonogenicModelData k3 (constantExtensionInclusion₂ K2 p n (ys i0)) F₀ th₀ ∧
          placesOverSet₂ (le_constantExtension K2 p n) S ∪ T = NonUnitPlacesOfTranslates k3 (constantExtensionInclusion₂ K2 p n (ys i0)) F₀) ∧
      ∀ i, ∀ (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)], Finite k3 →
        B.IsFunField k3 (constantExtensionInClosure K2 p n) →
        ∃ (Fs : Finset k3) (th : constantExtensionInClosure K2 p n), IsMonogenicModelData k3 (constantExtensionInclusion₂ K2 p n (ys i)) Fs th ∧
          placesOverSet₂ (le_constantExtension K2 p n) S ∪ T ⊆ NonUnitPlacesOfTranslates k3 (constantExtensionInclusion₂ K2 p n (ys i)) Fs ∧
          ∃ Kt : IntermediateField (constantExtensionInClosure K2 p n) (AlgebraicClosure (constantExtensionInClosure K2 p n)),
            FiniteDimensional (constantExtensionInClosure K2 p n) Kt ∧
            IsGalois (IntermediateField.adjoin k3
              {(algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i)))}) Kt ∧
            B.IsFunField k3 Kt ∧
            (∃ tht : Kt, IsMonogenicModelData k3 (algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i))) Fs tht) ∧
            ∀ v ∈ NonUnitPlacesOfTranslates k3 (algebraMap (constantExtensionInClosure K2 p n) Kt (constantExtensionInclusion₂ K2 p n (ys i))) Fs,
              Nat.card (IsLocalRing.ResidueField v) = Nat.card k3 := by
  have hy00 : ys i0 ≠ 0 := ne_zero_of_transcendental_field _ hy0
  have hP0y : aeval (ys i0) P0 ≠ 0 := aeval_ne_zero_of_transcendental₂ _ hy0 P0 hP0
  have hpre : placesOverSet₂ (le_constantExtension K2 p n) S ⊆ extraPlacesOfRoots K2 k p n (ys i0) P0 := by
    rintro w ⟨hw, hv⟩
    by_cases h : w.valuation (constantExtensionInclusion₂ K2 p n (ys i0)) = 1
    · have hm : ys i0 ∈ w.comap (constantExtensionInclusion₂ K2 p n) :=
        ValuationSubring.mem_comap.2 ((w.valuation_le_one_iff _).1 h.le)
      exact mem_extraPlacesOfRoots_of_valuation_lt_one K2 k p n hp hn P0 hP0 hpow0 (ys i0) w hw (hS0 _ hv hm)
    · exact ⟨hw, Or.inl h⟩
  refine ⟨extraPlacesOfRoots K2 k p n (ys i0) P0,
    extraPlacesOfRoots_finite K2 k p n hAb hp hn (ys i0) hy00 P0 hP0y hpow0 U hU hUdef,
    fun v hv => hv.1, ?_, ?_⟩
  · intro k3 _ _ hk3f hk3F
    have hfin := nonzeroRootsInExtension_finite K2 k p n P0 hP0
    refine ⟨constantsPreimage K2 p n k3 _ hfin, constantExtensionInclusion₂ K2 p n (th5 i0),
      hth5 i0 k3 hk3f hk3F _ (zero_notMem_constantsPreimage K2 p n k3 _ hfin (fun h => h.1 rfl))
        (exists_constant_coe_eq_nonzero_root K2 k p n hp hn P0 (N5 i0) hN5P0 hP0 hpow0 k3 hk3F), ?_⟩
    rw [SS_constantsPreimage_eq K2 p n k3 _ _ hfin (nonzeroRootsInExtension_subset_range K2 k p n hp hn P0 hpow0 k3 hk3F)]
    exact Set.union_eq_right.2 hpre
  · intro i k3 _ _ hk3f hk3F
    have hfin := nonzeroRootsInExtension_finite K2 k p n (Q i) (hQ i)
    refine ⟨constantsPreimage K2 p n k3 _ hfin, constantExtensionInclusion₂ K2 p n (th5 i),
      hth5 i k3 hk3f hk3F _ (zero_notMem_constantsPreimage K2 p n k3 _ hfin (fun h => h.1 rfl))
        (exists_constant_coe_eq_nonzero_root K2 k p n hp hn (Q i) (N5 i) (hN5Q i) (hQ i) (hpowQ i) k3 hk3F), ?_, ?_⟩
    · rw [SS_constantsPreimage_eq K2 p n k3 _ _ hfin
        (nonzeroRootsInExtension_subset_range K2 k p n hp hn (Q i) (hpowQ i) k3 hk3F)]
      intro w hw
      have hw0 : w ≠ ⊤ := hw.elim (fun h => h.1) (fun h => h.1)
      have hu : w.comap (constantExtensionInclusion₂ K2 p n) ≠ ⊤ ∧
          (w.comap (constantExtensionInclusion₂ K2 p n) ∈ S ∨ w.comap (constantExtensionInclusion₂ K2 p n) ∈ U) := by
        rcases hw with ⟨-, hv⟩ | hT
        · exact ⟨hS' _ hv, Or.inl hv⟩
        · obtain ⟨h1, h2⟩ := comap_ne_top_and_valuation_ne_one K2 k p n hp hn P0 hpow0 (ys i0) hy00 hP0y w hT
          exact ⟨h1, Or.inr (hUdef _ h1 h2)⟩
      by_cases h : w.valuation (constantExtensionInclusion₂ K2 p n (ys i)) = 1
      · have hm : ys i ∈ w.comap (constantExtensionInclusion₂ K2 p n) :=
          ValuationSubring.mem_comap.2 ((w.valuation_le_one_iff _).1 h.le)
        exact mem_extraPlacesOfRoots_of_valuation_lt_one K2 k p n hp hn (Q i) (hQ i) (hpowQ i) (ys i) w hw0
          (hQU i _ hu.1 hu.2 hm)
      · exact ⟨hw0, Or.inl h⟩
    · exact hG i k3 hk3f hk3F _ (zero_notMem_constantsPreimage K2 p n k3 _ hfin (fun h => h.1 rfl))
        (fun b hb => ((mem_constantsPreimage_iff K2 p n k3 _ hfin b).1 hb).2)
        (exists_constant_coe_eq_nonzero_root K2 k p n hp hn (Q i) (N6 i) (hN6Q i) (hQ i) (hpowQ i) k3 hk3F)

end KummerReductionSourceData
end G
end PadicSections
