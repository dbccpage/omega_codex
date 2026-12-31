import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.GenerationModuloParameter

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def annihilatorLemmaAtRadius (N : leafBundle S L Y) : Prop :=
  ∀ r ∈ admissibleNormRadii Cp p, ∀ E : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
    (∀ i j, E i j ∈ tateAlgebraEqualRadius Cp S.g r) → E * E = E → N.B.e r * E = E → E * N.B.e r = E →
    (∀ w ∈ subbundleSections N E r, N.B.na w ∈ subbundleSections N E r) →
    ∀ (y : Cp) (k : ℕ) (hs : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp),
    (∀ j, hs j ∈ subbundleSections N E r ∧
      N.B.na (hs j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • hs j) →
    (∀ w ∈ subbundleSections N E r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp, ∃ m ∈ subbundleSections N E r,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • hs j + Y.sF • m) →
    ∀ w ∈ subbundleSections N E r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
      (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • hs j

def annihilatorLemma (N : leafBundle S L Y) : Prop :=
  ∀ (Ex : ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (y : Cp),
    (∀ r ∈ admissibleNormRadii Cp p,
      (∀ i j, Ex r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ Ex r * Ex r = Ex r ∧
      N.B.e r * Ex r = Ex r ∧ Ex r * N.B.e r = Ex r ∧
      (∀ w ∈ subbundleSections N (Ex r) r, N.B.na w ∈ subbundleSections N (Ex r) r)) →
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r →
      Ex r * Ex r' = Ex r' ∧ Ex r' * Ex r = Ex r) →
    (∀ t : ℝ, 0 < t → ∀ r ∈ admissibleNormRadii Cp p, imageGeneratedBy N (Ex r) r (sectionGrowthLe N r y t)) →
    (∀ r ∈ admissibleNormRadii Cp p, ∃ k : ℕ, ∃ hs : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
      (∀ j, hs j ∈ subbundleSections N (Ex r) r ∧
        N.B.na (hs j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • hs j) ∧
      ∀ w ∈ subbundleSections N (Ex r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
        ∃ m ∈ subbundleSections N (Ex r) r, (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧
          w = ∑ j, f j • hs j + Y.sF • m) →
    ∀ r ∈ admissibleNormRadii Cp p, imageGeneratedBy N (Ex r) r
      (fun w => N.B.na w = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • w)

theorem ann_of_annR (N : leafBundle S L Y) (hA : annihilatorLemmaAtRadius N) : annihilatorLemma N := by
  intro Ex y h1 _ _ h4 r hrad
  obtain ⟨hE, hEE, heE, hEe, hst⟩ := h1 r hrad
  obtain ⟨k, hs, hhs, hmod⟩ := h4 r hrad
  exact ⟨k, hs, hhs, hA r hrad (Ex r) hE hEE heE hEe hst y k hs hhs hmod⟩

theorem horizontalGeneration_of_annihilatorLemma (N : leafBundle S L Y) (hA : annihilatorLemma N) : horizontalGeneration N :=
  fun Ex y h1 h2 h3 => hA Ex y h1 h2 h3 fun _ hrad => horizontal_generate_subbundleSections_mod_parameter N Ex y h1 h3 hrad

theorem horizontalGeneration_of_annihilatorLemmaAtRadius (N : leafBundle S L Y) (hA : annihilatorLemmaAtRadius N) : horizontalGeneration N :=
  horizontalGeneration_of_annihilatorLemma N (ann_of_annR N hA)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
