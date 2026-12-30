import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem hasPieceDecomposition_combine (B : polydiscConnectionBundle p C' g act d) (κ : Type) [Fintype κ]
    (E : κ → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))
    (hEo : ∀ r ∈ admissibleNormRadii C' p, ∀ b c, b ≠ c → E b r * E c r = 0)
    (hEs : ∀ r ∈ admissibleNormRadii C' p, ∑ b, E b r = B.e r)
    (ι : κ → Type) [∀ b, Fintype (ι b)] (X : ∀ b, ι b → C')
    (F : ∀ b, ι b → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))
    (hF : ∀ b, ∀ r ∈ admissibleNormRadii C' p, ∀ i,
      (∀ a c, F b i r a c ∈ tateAlgebraEqualRadius C' g r) ∧ F b i r * F b i r = F b i r ∧
      E b r * F b i r = F b i r ∧ F b i r * E b r = F b i r ∧
      (∀ j, j ≠ i → F b i r * F b j r = 0) ∧
      (∀ w ∈ idempotentBundleSections (B.e r) r, (F b i r).mulVec w = w → w ∈ sectionsOfGrowthLe B (X b i) p r) ∧
      (∀ w ∈ idempotentBundleSections (B.e r) r, (F b i r).mulVec w = w → (F b i r).mulVec (B.na w) = B.na w))
    (hFc : ∀ b, ∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ i,
      F b i r * F b i r' = F b i r' ∧ F b i r' * F b i r = F b i r)
    (hFs : ∀ b, ∀ r ∈ admissibleNormRadii C' p, ∑ i, F b i r = E b r)
    (heE : ∀ r ∈ admissibleNormRadii C' p, ∀ b, B.e r * E b r = E b r ∧ E b r * B.e r = E b r) :
    hasPieceDecomposition B := by
  classical
  refine ⟨(b : κ) × ι b, inferInstance, fun q => X q.1 q.2, fun q => F q.1 q.2, ⟨?_, ?_, ?_⟩⟩
  · intro r hr q
    obtain ⟨b, i⟩ := q
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hF b r hr i
    refine ⟨h1, h2, ?_, ?_, ?_, h6, h7⟩
    · show B.e r * F b i r = F b i r
      rw [← h3, ← Matrix.mul_assoc, (heE r hr b).1]
    · show F b i r * B.e r = F b i r
      rw [← h4, Matrix.mul_assoc, (heE r hr b).2]
    · rintro ⟨c, j⟩ hne
      show F b i r * F c j r = 0
      by_cases hbc : b = c
      · subst hbc
        have hij : j ≠ i := fun h => hne (by subst h; rfl)
        exact h5 j hij
      · have h4' := (hF c r hr j).2.2.1
        calc F b i r * F c j r = (F b i r * E b r) * (E c r * F c j r) := by rw [h4, h4']
          _ = F b i r * (E b r * E c r) * F c j r := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hEo r hr b c hbc]; simp
  · rintro r hr r' hr' hle ⟨b, i⟩
    exact hFc b r hr r' hr' hle i
  · intro r hr
    show ∑ q : (b : κ) × ι b, F q.1 q.2 r = B.e r
    rw [Fintype.sum_sigma, ← hEs r hr]
    exact Finset.sum_congr rfl fun b _ => hFs b r hr

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
