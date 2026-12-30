import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.InfinitelyManyValues
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.VanishingAtLevelZero
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.TorsionBasis

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf
theorem nz_holds : ZeroMapOnlyConstants := by
  intro l _ Ω κ F _ _ _ _ b a ε k₀ τ T _ hs _ k Λ M c u J hJ h0 i
  obtain ⟨hU, hI, hSr, n, v, v', N, hBl⟩ := c.ok
  have : IsAlgClosed κ := b.ok.1.2.1
  have nl : FieldPairCondition k k := ⟨le_rfl, fun σ g z => ⟨fun m => by
    have e : σ z = z := σ.injective (g.2 _ m)
    rwa [e] at m, fun m => by rwa [g.2 z m]⟩⟩
  have gc : GoodChartCondition M k k τ a := ⟨c.X.pl.1.1, nl, fun σ g => (c.X.pl.1.2 σ g).1, hSr, n, v, v', N, hBl⟩
  have z0 : ∑ i, J i = 0 := by
    refine eq_zero_of_mem_span_of_level_zero hU4 hK1 hY0 hU0 Λ.E Λ.Y c.X gc _ (sum_mem fun i _ => Submodule.subset_span (AddSubgroup.subset_closure ⟨i, u i, hJ i⟩)) fun z hz => ?_
    obtain ⟨w, hw⟩ := exists_torsionBasis_of_level_zero hD2 c.X T z hz
    have m : w ∈ c.U := (hU w).2 fun n => (hw n).fst
    have e : c.ι ⟨w, m⟩ = z := Subtype.ext (funext fun n => Subtype.ext ((hI ⟨w, m⟩ n).snd.trans (hw n).snd.symm))
    rw [← e]
    exact LinearMap.congr_fun h0 ⟨w, m⟩
  exact (hE2 κ (M.Fb i) a (M.rd i).1 hs.1 (u i)).2.2.2 (pu_eq_zero_of_sum_inducedByPoint_eq_zero hY0 hU0 hU2 hX2 hT0 hT1 hE2 auxiliaryLemma_Iz hG4 c.X Λ.E Λ.Y hBl u J hJ z0 i)
end ProPGrothendieck.AbsoluteGenusZero.N
