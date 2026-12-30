import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RationalPlaces

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem exists_finite_places_constantExtension (hRA : ResidueAlgebraicOverConstants) (hFZ : FiniteZerosAndPoles) (hAb : FiniteValuationsAbove)
    (hMD : ModelConstantExtension) (hGal : ExistsGaloisClosureRationalPlaces) (p : ℕ) (hp : p.Prime) (K' : Type) [Field K']
    (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k] [Algebra k K2] [Finite k] [CharP k p]
    (hk : B.IsFunField k K2) [FiniteDimensional K' K2]
    (S : Set (ValuationSubring K2)) (hS : S.Finite) (hS' : ∀ v ∈ S, v ≠ ⊤)
    {ι : Type} [Fintype ι] (ys : ι → K2)
    (hys : ∀ i, Transcendental k (ys i) ∧ Algebra.IsSeparable (IntermediateField.adjoin k {ys i}) K2)
    (i0 : ι) : ∃ n : ℕ, 1 ≤ n ∧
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
  classical
  obtain ⟨r, hr1, hr⟩ := exists_natCard_eq_char_pow (k := k) p
  have hMDi := fun i => hMD p hp K' K2 k ‹_› ‹_› hk ‹_› (ys i) (hys i).1 (hys i).2
  choose N5 hN5 th5 hth5 using hMDi
  have hGi := fun i => hGal p hp K' K2 k ‹_› ‹_› hk ‹_› (ys i) (hys i).1 (hys i).2
  choose N6 hN6 hG6 using hGi
  let g : K2 → ValuationSubring K2 → k[X] := fun y v =>
    if h : v ≠ ⊤ ∧ y ∈ v then Classical.choose (hRA k K2 ‹_› hk v h.1 y h.2) else 1
  have hg0 : ∀ (y : K2) (v : ValuationSubring K2), g y v ≠ 0 := by
    intro y v
    simp only [g]
    split_ifs with h
    · exact (Classical.choose_spec (hRA k K2 ‹_› hk v h.1 y h.2)).1
    · exact one_ne_zero
  have hg1 : ∀ (y : K2) (v : ValuationSubring K2), v ≠ ⊤ → y ∈ v → v.valuation (aeval y (g y v)) < 1 := by
    intro y v hv hy
    simp only [g, dif_pos (show v ≠ ⊤ ∧ y ∈ v from ⟨hv, hy⟩)]
    exact (Classical.choose_spec (hRA k K2 ‹_› hk v hv y hy)).2
  have hy00 : ys i0 ≠ 0 := ne_zero_of_transcendental_field _ (hys i0).1
  set P0 : k[X] := N5 i0 * ∏ v ∈ hS.toFinset, g (ys i0) v with hyp240
  have hP0 : P0 ≠ 0 := mul_ne_zero (hN5 i0) (Finset.prod_ne_zero_iff.2 fun v _ => hg0 _ _)
  have hP0y : aeval (ys i0) P0 ≠ 0 := aeval_ne_zero_of_transcendental₂ _ (hys i0).1 P0 hP0
  set U : Set (ValuationSubring K2) := {u | u ≠ ⊤ ∧
    (u.valuation (ys i0) ≠ 1 ∨ u.valuation (aeval (ys i0) P0) ≠ 1)} with hUdef
  have hU : U.Finite := by
    refine ((hFZ k K2 ‹_› hk _ hy00).union (hFZ k K2 ‹_› hk _ hP0y)).subset ?_
    rintro u ⟨hu, h | h⟩
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  set Uf : Finset (ValuationSubring K2) := hS.toFinset ∪ hU.toFinset with hUf
  set P : ι → k[X] := fun i => N5 i * ∏ u ∈ Uf, g (ys i) u with hPdef
  have hP : ∀ i, P i ≠ 0 := fun i =>
    mul_ne_zero (hN5 i) (Finset.prod_ne_zero_iff.2 fun v _ => hg0 _ _)
  have hn0 := fun i => hG6 i (P i) (hP i)
  choose n0 hn01 hn0s using hn0
  set Q : ι → k[X] := fun i => P i * N6 i with hQdef
  have hQ : ∀ i, Q i ≠ 0 := fun i => mul_ne_zero (hP i) (hN6 i)
  obtain ⟨m0, hm01, hm0⟩ := exists_forall_root_pow_pow_eq_self p (constantsEmbedding₂ K2 k) P0 hP0
  have hmi := fun i => exists_forall_root_pow_pow_eq_self p (constantsEmbedding₂ K2 k) (Q i) (hQ i)
  choose m hm1 hm using hmi
  set n : ℕ := r * (∏ i, n0 i) * m0 * ∏ i, m i with hndef
  have hprod1 : 0 < ∏ i, n0 i := Finset.prod_pos fun i _ => hn01 i
  have hprod2 : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm1 i
  have hn : 1 ≤ n := by
    have : 0 < n := by
      apply Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hprod1) (by omega)) hprod2
    omega
  have hrn : r ∣ n := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_right r _) _) _
  have hn0n : ∀ i, n0 i ∣ n := fun i =>
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem n0 (Finset.mem_univ i)) _) _) _
  have hm0n : m0 ∣ n := Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl m0) _) _
  have hmn : ∀ i, m i ∣ n := fun i => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _
  have hpow0 : ∀ a : Cl K', P0.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a := by
    intro a ha
    obtain ⟨t, ht⟩ := hm0n
    rw [ht]
    exact pow_pow_mul_eq_self_of_fixed₃ p m0 t a (hm0 a ha)
  have hpowQ : ∀ i, ∀ a : Cl K', (Q i).eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a := by
    intro i a ha
    obtain ⟨t, ht⟩ := hmn i
    rw [ht]
    exact pow_pow_mul_eq_self_of_fixed₃ p (m i) t a (hm i a ha)
  have hS0 : ∀ v ∈ S, ys i0 ∈ v → v.valuation (aeval (ys i0) P0) < 1 := fun v hv hy =>
    valuation_aeval_mul_prod_lt_one v (ys i0) hy (N5 i0) hS.toFinset (g (ys i0)) v (hS.mem_toFinset.2 hv)
      (hg1 _ v (hS' v hv) hy)
  have hQU : ∀ i, ∀ u : ValuationSubring K2, u ≠ ⊤ → (u ∈ S ∨ u ∈ U) → ys i ∈ u →
      u.valuation (aeval (ys i) (Q i)) < 1 := by
    intro i u hu hSU hy
    apply valuation_aeval_mul_lt_one u _ hy (P i) (N6 i)
    exact valuation_aeval_mul_prod_lt_one u _ hy (N5 i) Uf (g (ys i)) u
      (Finset.mem_union.2 (hSU.imp hS.mem_toFinset.2 hU.mem_toFinset.2)) (hg1 _ u hu hy)
  exact ⟨n, hn, hasRationalPlaceData_constantExtension hAb p hp K2 k n hn S hS' ys i0 (hys i0).1 P0 hP0 hpow0 Q hQ hpowQ
    N5 (dvd_mul_right _ _) (fun i => Dvd.dvd.mul_right (dvd_mul_right _ _) _) th5
    (fun i => hth5 i r n hr hrn hn) N6 (fun i => dvd_mul_left _ _)
    (fun i => hn0s i n (hn0n i)) U hU (fun u h1 h2 => ⟨h1, h2⟩) hS0 hQU⟩

end KummerReductionSourceData
end G
end PadicSections
