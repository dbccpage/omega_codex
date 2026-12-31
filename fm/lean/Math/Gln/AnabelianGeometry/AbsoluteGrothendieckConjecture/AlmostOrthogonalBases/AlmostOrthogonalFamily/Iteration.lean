import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.Defs

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def orthogonalizationTerminates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (la C0 cx : ℝ) (c' : ℝ → ℝ) (q : ℕ), 0 ≤ la → 0 ≤ C0 → 0 ≤ cx → (∀ K, 0 < c' K) →
    ∃ Kf : ℝ, 1 ≤ Kf ∧
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (XX : Finset Cp) (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (m : ℕ) (ws : Fin m → Fin q → S.Ainf) (wcl : Fin m → Cp),
      (∀ u ∈ W, ∀ i, u i ∈ S.A n ⊤) → (∀ u ∈ W, ∀ u' ∈ W, u + u' ∈ W) →
      (∀ f ∈ S.A n ⊤, ∀ u ∈ W, f • u ∈ W) → (∀ u ∈ W, naA u ∈ W) →
      (∀ f ∈ S.A n ⊤, ∀ u ∈ W, naA (f • u) = Y.dA n f • u + f • naA u) →
      (∀ u ∈ W, vectorSpectralNorm S (naA u) ≤ la * vectorSpectralNorm S u) →
      (∀ f ∈ S.A n ⊤, S.snorm (Y.dA n f) ≤ C0 * S.snorm f) →
      (∀ x' ∈ XX, ∀ u ∈ W, P x' u ∈ W ∧ P x' (naA u) = naA (P x' u)) →
      (∀ x' ∈ XX, ∀ f ∈ S.A n ⊤, ∀ u ∈ W, P x' (f • u) = f • P x' u) →
      (∀ u ∈ W, ∑ x' ∈ XX, P x' u = u) →
      (∀ x' ∈ XX, ∀ u ∈ W, P x' (P x' u) = P x' u) →
      (∀ x' ∈ XX, ∀ x'' ∈ XX, x' ≠ x'' → ∀ u ∈ W, P x' (P x'' u) = 0) →
      (∀ x ∈ XX, ‖x‖ ≤ cx) →
      (∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp),
        orthogonalizationState S Y n W naA XX P b cls K →
        ∀ x ∈ XX, ∀ x' ∈ XX, x' ≠ x → ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
        (∀ j, cls j ≠ x' → h j = 0) → ∀ D ∈ S.A n ⊤,
        c' K * (vectorSpectralNorm S (∑ j, h j • b j) * S.snorm D) ≤
          vectorSpectralNorm S (D • (naA (∑ j, h j • b j) - S.mono 0 (MvPowerSeries.C x) • ∑ j, h j • b j) -
            Y.dA n D • ∑ j, h j • b j)) →
      (∀ l, wcl l ∈ XX ∧ ws l ∈ W ∧ P (wcl l) (ws l) = ws l ∧
        (∀ x' ∈ XX, x' ≠ wcl l → P x' (ws l) = 0) ∧
        naA (ws l) = S.mono 0 (MvPowerSeries.C (wcl l)) • ws l) →
      ∃ (k : ℕ) (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp),
        orthogonalizationState S Y n W naA XX P b cls Kf ∧
        ∀ l, ∀ R : Fin (k + 1) → Fin q, (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b (ws l) c) (R a)).det = 0

end

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
