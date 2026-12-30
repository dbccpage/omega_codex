import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BundleProjectors

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem one_piece (B : polydiscConnectionBundle p C' g act d) (x la' : C') (t : ℝ) (R : Finset C')
    (E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C'))
    (himg : ∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R, ∀ w,
      (w ∈ idempotentBundleSections (B.e r) r ∧ (E b r).mulVec w = w) ↔ w ∈ sectionsOfGrowthLe B (x + la' * b) t r)
    (hsum : ∀ r ∈ admissibleNormRadii C' p, ∑ b ∈ R, E b r = B.e r)
    {b₀ : C'} (hb₀ : b₀ ∈ R) (hzero : ∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R, b ≠ b₀ → E b r = 0) :
    ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ idempotentBundleSections (B.e r) r, w ∈ sectionsOfGrowthLe B (x + la' * b₀) t r := by
  intro r hr w hw
  have hE : E b₀ r = B.e r := by
    rw [← hsum r hr, Finset.sum_eq_single b₀ (fun b hb hbb => hzero r hr b hb hbb)
      (fun h => absurd hb₀ h)]
  exact (himg r hr b₀ hb₀ w).1 ⟨hw, by rw [hE]; exact hw.2⟩

theorem pieces_dichotomy (R : Finset C') {n : ℕ}
    (E : C' → ℝ → Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (S : Set ℝ) :
    (∃ b₀ ∈ R, ∀ r ∈ S, ∀ b ∈ R, b ≠ b₀ → E b r = 0) ∨
      (∃ b₁ ∈ R, ∃ b₂ ∈ R, b₁ ≠ b₂ ∧ (∃ r ∈ S, E b₁ r ≠ 0) ∧ ∃ r ∈ S, E b₂ r ≠ 0) ∨
      (∀ r ∈ S, ∀ b ∈ R, E b r = 0) := by
  classical
  by_cases h : ∃ b ∈ R, ∃ r ∈ S, E b r ≠ 0
  · obtain ⟨b₁, hb₁, r₁, hr₁, h₁⟩ := h
    by_cases h' : ∃ b ∈ R, b ≠ b₁ ∧ ∃ r ∈ S, E b r ≠ 0
    · obtain ⟨b₂, hb₂, hne, hr⟩ := h'
      exact Or.inr (Or.inl ⟨b₁, hb₁, b₂, hb₂, Ne.symm hne, ⟨r₁, hr₁, h₁⟩, hr⟩)
    · push Not at h'
      exact Or.inl ⟨b₁, hb₁, fun r hr b hb hbb => h' b hb hbb r hr⟩
  · push Not at h
    exact Or.inr (Or.inr fun r hr b hb => h b hb r hr)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
