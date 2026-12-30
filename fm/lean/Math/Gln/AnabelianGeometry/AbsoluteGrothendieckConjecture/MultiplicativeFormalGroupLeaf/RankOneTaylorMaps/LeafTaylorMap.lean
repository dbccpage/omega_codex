import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.CoefficientMembership

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def levelTaylorRestrict (n : ℕ) :
    (rankOneBase P).A n ⊤ →+* MvPowerSeries (Fin (rankOneBase P).g) (rankOneBase P).Ainf :=
  ((levelTaylorMap P n).comp ((rankOneBase P).A n ⊤).subtype :
    (rankOneBase P).A n ⊤ →+* MvPowerSeries (Fin 1) (rankOneBase P).Ainf)

theorem levelTaylorRestrict_apply (n : ℕ) (x : (rankOneBase P).A n ⊤) :
    levelTaylorRestrict P n x = levelTaylorMap P n (x : (rankOneBase P).Ainf) := rfl

theorem levelTaylorRestrict_mem (n : ℕ) (x : (rankOneBase P).A n ⊤) (I : Fin (rankOneBase P).g →₀ ℕ) :
    coeff I (levelTaylorRestrict P n x) ∈ (rankOneBase P).A n ⊤ :=
  levelTaylorMap_mem P n x x.2 I

theorem levelTaylorRestrict_const (n : ℕ) (x : (rankOneBase P).A n ⊤) :
    constantCoeff (levelTaylorRestrict P n x) = x :=
  levelTaylorMap_const P n x

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
