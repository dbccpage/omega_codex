import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem baseTaylorMap_comm_one_add_X_mul_pderiv (P : discreteValuedGaloisData p Cp G) (f : (rankOneBase P).integralPowerSeries)
    (hf : vectorFieldDerivation invariantDerivationCoeff (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) ∈ (rankOneBase P).integralPowerSeries)
    (I : Fin (rankOneBase P).g →₀ ℕ) :
    ((coeff I (baseTaylorMap P ⟨_, hf⟩) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      vectorFieldDerivation invariantDerivationCoeff ((coeff I (baseTaylorMap P f) : (rankOneBase P).integralPowerSeries) :
        MvPowerSeries (Fin (rankOneBase P).g) Cp) :=
  formalGroupTaylorMap_lemma2 P invariantDerivationCoeff invariantDerivation_apply f hf I

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De
