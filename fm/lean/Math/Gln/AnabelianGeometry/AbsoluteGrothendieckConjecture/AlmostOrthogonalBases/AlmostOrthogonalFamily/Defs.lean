import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def orthogonalizationState (S : W4Base p Cp G) {L : LeafData S} (Y : leafFunctionData S L) (n : ℕ) {q k : ℕ}
    (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (XX : Finset Cp)
    (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf)) (b : Fin k → Fin q → S.Ainf)
    (cls : Fin k → Cp) (K : ℝ) : Prop :=
  (∀ j, b j ∈ W ∧ cls j ∈ XX) ∧
  (∀ j, ∀ x' ∈ XX, (cls j = x' → P x' (b j) = b j) ∧ (cls j ≠ x' → P x' (b j) = 0)) ∧
  (∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) → ∀ j,
    S.snorm (h j) * vectorSpectralNorm S (b j) ≤ K * vectorSpectralNorm S (∑ i, h i • b i)) ∧
  (∀ j, ∃ dj ∈ S.A n ⊤, dj ≠ 0 ∧ ∃ ej ∈ S.A n ⊤, ej ≠ 0 ∧ ∃ cc : Fin k → S.Ainf,
    (∀ i, cc i ∈ S.A n ⊤) ∧ (∀ i, cls i ≠ cls j → cc i = 0) ∧
    ej • (dj • naA (b j) - Y.dA n dj • b j - S.mono 0 (MvPowerSeries.C (cls j)) • (dj • b j)) =
      ∑ i ∈ Finset.univ.filter (fun i => i < j), cc i • b i ∧
    ∀ i, i < j → S.snorm (cc i) * vectorSpectralNorm S (b i) ≤
      K * (S.snorm ej * S.snorm dj * vectorSpectralNorm S (b j))) ∧
  ∃ R : Fin k → Fin q, (Matrix.of fun (a j : Fin k) => b j (R a)).det ≠ 0

end

def orthogonalizationStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (K la C0 c' cx : ℝ), 1 ≤ K → 0 ≤ la → 0 ≤ C0 → 0 < c' → 0 ≤ cx →
    ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (n : ℕ), S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (q k : ℕ) (W : Set (Fin q → S.Ainf)) (naA : (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (XX : Finset Cp) (P : Cp → (Fin q → S.Ainf) →+ (Fin q → S.Ainf))
      (b : Fin k → Fin q → S.Ainf) (cls : Fin k → Cp) (x : Cp) (v : Fin q → S.Ainf),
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
      orthogonalizationState S Y n W naA XX P b cls K →
      (∀ x' ∈ XX, x' ≠ x → ∀ h : Fin k → S.Ainf, (∀ j, h j ∈ S.A n ⊤) →
        (∀ j, cls j ≠ x' → h j = 0) → ∀ D ∈ S.A n ⊤,
        c' * (vectorSpectralNorm S (∑ j, h j • b j) * S.snorm D) ≤
          vectorSpectralNorm S (D • (naA (∑ j, h j • b j) - S.mono 0 (MvPowerSeries.C x) • ∑ j, h j • b j) -
            Y.dA n D • ∑ j, h j • b j)) →
      x ∈ XX → ‖x‖ ≤ cx → v ∈ W → P x v = v → (∀ x' ∈ XX, x' ≠ x → P x' v = 0) →
      naA v = S.mono 0 (MvPowerSeries.C x) • v →
      (∃ R : Fin (k + 1) → Fin q, (Matrix.of fun (a c : Fin (k + 1)) =>
          (Fin.snoc (α := fun _ => Fin q → S.Ainf) b v c) (R a)).det ≠ 0) →
      ∃ b' : Fin q → S.Ainf,
        orthogonalizationState S Y n W naA XX P (Fin.snoc (α := fun _ => Fin q → S.Ainf) b b')
          (Fin.snoc (α := fun _ => Cp) cls x) K'


end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
