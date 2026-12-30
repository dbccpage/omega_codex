import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Defs

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def connectionLowerBoundOtherClasses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (c : ℝ) (q : ℕ), 0 < c →
    ∃ c' : ℝ → ℝ, (∀ K, 0 < c' K) ∧
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (XX : Finset Cp) (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf)),
      (∀ u ∈ W, ∀ i, u i ∈ S.A n ⊤) → (∀ u ∈ W, naA u ∈ W) →
      (∀ f ∈ S.A n ⊤, ∀ u ∈ W, naA (f • u) = Y.dA n f • u + f • naA u) →
      (∀ x ∈ XX, ∀ x' ∈ XX, x' ≠ x → ∀ F ∈ S.A n ⊤, ∀ w ∈ S.A n ⊤, w ≠ 0 →
        c * (S.snorm F * S.snorm w) ≤
          S.snorm (Y.dA n F * w - F * Y.dA n w + S.mono 0 (MvPowerSeries.C (x' - x)) * (F * w))) →
      ∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp),
        orthogonalizationState S Y n W naA XX P b cls K →
        ∀ x ∈ XX, ∀ x' ∈ XX, x' ≠ x → ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
        (∀ j, cls j ≠ x' → h j = 0) → ∀ D ∈ S.A n ⊤,
        c' K * (vectorSpectralNorm S (∑ j, h j • b j) * S.snorm D) ≤
          vectorSpectralNorm S (D • (naA (∑ j, h j • b j) - S.mono 0 (MvPowerSeries.C x) • ∑ j, h j • b j) -
            Y.dA n D • ∑ j, h j • b j)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
