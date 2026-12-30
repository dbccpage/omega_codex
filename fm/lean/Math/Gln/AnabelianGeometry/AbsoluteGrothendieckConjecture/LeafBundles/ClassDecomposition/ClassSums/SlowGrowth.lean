import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthUnderAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.SectionIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Statement

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem vectorGrowthLe_rho (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) {c : Cp} {t : ℝ} {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e r) r) (hs : sectionGrowthLe N r c t w) :
    N.B.ρ σ w ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (chiTwistedAction S σ c) t (N.B.ρ σ w) :=
  vectorGrowthLe_rho_shift N σ hrad hw hs

theorem uniq_slow (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {ι : Type*} (s : Finset ι) (c : ι → Cp) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ < ‖c i - c j‖)
    (w : ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp) (hw : ∀ i ∈ s, w i ∈ idempotentBundleSections (N.B.e r) r)
    (hs : ∀ i ∈ s, sectionGrowthLe N r (c i) μ (w i)) (hsum : ∑ i ∈ s, w i = 0) :
    ∀ i ∈ s, w i = 0 :=
  uniq_sec N.B (Fact.out : p.Prime).pos hrad s c hμ hsep w
    (fun i hi => ⟨hw i hi, hs i hi⟩) hsum

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
