import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FibreSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ScalarCase

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem leafBundleDecomposes_of_exponentDecompositionExists (N : leafBundle S L Y) (hN : W4Norm S) (hD : S.sDom)
    (hna : levelConnectionProps N) (h6 : projectorLimitOfTriangular N) (h2 : fibreBijectiveOfTriangular N) (hdec : exponentDecompositionExists N) :
    leafBundleDecomposes N := by
  obtain ⟨XX, E, mx, hS, h1, h4⟩ := hdec
  obtain ⟨n6, hn6, H6⟩ := h6 hN XX E mx hS h1
  obtain ⟨n2, hn2, H2⟩ := h2 hN hD XX E mx hS h1
  obtain ⟨hsep, hpos, hsum, hblk, hcomp, hes⟩ := hS
  refine ⟨XX, hsep, E, mx, hpos, hsum, hblk, hcomp, hes, h1, h4, ?_⟩
  refine ⟨max n6 n2, le_trans hn6 (le_max_left _ _), fun n hn => ?_⟩
  have hn0 : L.n0 ≤ n := le_trans hn6 (le_trans (le_max_left _ _) hn)
  obtain ⟨hA1, hA2, hA3, -⟩ := hna n hn0
  refine ⟨levelConnection N n, hA1, hA2, hA3, ?_, ?_⟩
  · exact H6 n (le_trans (le_max_left _ _) hn)
  · exact H2 n (le_trans (le_max_right _ _) hn)

end

def leafDecompositionParts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L), openSubgroupLatticeActionStatement S → ∀ N : leafBundle S L Y,
      levelConnectionProps N ∧ projectorLimitOfTriangular N ∧ fibreBijectiveOfTriangular N ∧ exponentDecompositionExists N

theorem L_of_pieces (h : leafDecompositionParts) : leafBundleSplittingTheorem := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hN hD hT L Y hTT N
  obtain ⟨h1, h2, h3, h4⟩ := h p Cp G S hN hD hT L Y hTT N
  exact leafBundleDecomposes_of_exponentDecompositionExists N hN hD h1 h2 h3 h4

def leafDecompositionRemainder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L), openSubgroupLatticeActionStatement S → ∀ N : leafBundle S L Y,
      projectorLimitOfTriangular N ∧ fibreInjective N ∧ exponentDecompositionExists N

theorem leaf_decomposition_of_remainder (h : leafDecompositionRemainder) : leafBundleSplittingTheorem := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hN hD hT L Y hTT N
  obtain ⟨h2, h3, h4⟩ := h p Cp G S hN hD hT L Y hTT N
  exact leafBundleDecomposes_of_exponentDecompositionExists N hN hD (levelConnectionProps_thm N) h2 (fibre_bijective_of_injective N h3) h4

def leafDecompositionInjectivePart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables)
    (L : LeafData S) (Y : leafFunctionData S L), openSubgroupLatticeActionStatement S → ∀ N : leafBundle S L Y,
      fibreInjective N ∧ exponentDecompositionExists N

theorem leaf_decomposition_of_injective_part (h : leafDecompositionInjectivePart) : leafBundleSplittingTheorem := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hN hD hT L Y hTT N
  obtain ⟨h3, h4⟩ := h p Cp G S hN hD hT L Y hTT N
  exact leafBundleDecomposes_of_exponentDecompositionExists N hN hD (levelConnectionProps_thm N) (six_thm N) (fibre_bijective_of_injective N h3) h4

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
