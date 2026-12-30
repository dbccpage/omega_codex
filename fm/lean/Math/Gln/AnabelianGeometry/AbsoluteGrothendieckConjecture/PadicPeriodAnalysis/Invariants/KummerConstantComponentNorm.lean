import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.GaussFieldSeriesMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem restricted_le_restricted_top (F : Subfield Cp) : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra ⊤ := fun k hk =>
  Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hk).1, fun _ => Subfield.mem_top _⟩

theorem snorm_mono_zero_eq_gauss₃ (hW : W4Norm S) (F : Subfield Cp) :
    ∀ k ∈ S.PolydiscTateAlgebra F, S.snorm (S.mono 0 k) = S.gauss k := fun k hk =>
  snorm_mono S hW 0 (restricted_le_restricted_top S F hk)

def restrictedToGaussField : polyradiusTateAlgebra Cp S.g S.rad →+* polydiscGaussField S where
  toFun f := seriesToGaussField S f
  map_one' := by
    have := seriesToGaussField_poly S 1
    simpa using this
  map_mul' f g := seriesToGaussField_mul S f.2 g.2
  map_zero' := by
    have := seriesToGaussField_poly S 0
    simpa using this
  map_add' f g := seriesToGaussField_add S f.2 g.2

theorem norm_Φr (f : polyradiusTateAlgebra Cp S.g S.rad) :
    ‖restrictedToGaussField S f‖ = polyradiusGaussNorm S.rad (f : S.PS) := norm_seriesMap_eq_polyradiusGaussNorm S f.2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
