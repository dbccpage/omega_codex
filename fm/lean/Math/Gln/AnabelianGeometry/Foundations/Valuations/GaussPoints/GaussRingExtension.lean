import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.RootValue
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_valuationSubring_comap_algebraMap_eq₂ {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (W : ValuationSubring F) : ∃ W' : ValuationSubring F', W'.comap (algebraMap F F') = W := by
  obtain ⟨B, hB⟩ := PadicSections.Z.exists_valuationSubring_lying_over (F' := F') W
  exact ⟨B, by ext a; exact hB a⟩

theorem valuation_algebraMap_eq_one_iff_of_comap_eq₂ {F F' : Type} [Field F] [Field F'] [Algebra F F']
    (W : ValuationSubring F) (W' : ValuationSubring F') (h : W'.comap (algebraMap F F') = W)
    (x : F) : W'.valuation (algebraMap F F' x) = 1 ↔ W.valuation x = 1 := by
  subst h
  have hlt := CRdSixC2SecResVal_comap_lt (algebraMap F F') W' x
  have hle : (W'.comap (algebraMap F F')).valuation x ≤ 1 ↔ W'.valuation (algebraMap F F' x) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap]
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, hle, hlt]

theorem comap_algebraMap_eq_of_comap_tower {k₁ F F' : Type} [Field k₁] [Field F] [Field F'] [Algebra k₁ F]
    [Algebra F F'] [Algebra k₁ F'] [IsScalarTower k₁ F F'] (O : ValuationSubring k₁)
    (W : ValuationSubring F) (W' : ValuationSubring F') (h : W'.comap (algebraMap F F') = W)
    (hO : W.comap (algebraMap k₁ F) = O) : W'.comap (algebraMap k₁ F') = O := by
  rw [← hO, ← h]
  ext x
  simp only [ValuationSubring.mem_comap]
  rw [IsScalarTower.algebraMap_apply k₁ F F' x]

theorem gauss_of_comap_eq {k₁ F F' : Type} [Field k₁] [Field F] [Field F'] [Algebra k₁ F]
    [Algebra F F'] [Algebra k₁ F'] [IsScalarTower k₁ F F'] (O : ValuationSubring k₁) (z : F)
    (W : ValuationSubring F) (W' : ValuationSubring F') (h : W'.comap (algebraMap F F') = W)
    (hW : GrdGauss O z W) : GrdGauss O (algebraMap F F' z) W' := by
  obtain ⟨h1, h2⟩ := hW
  refine ⟨comap_algebraMap_eq_of_comap_tower O W W' h h1, fun P hP hP1 => ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, valuation_algebraMap_eq_one_iff_of_comap_eq₂ W W' h]
  exact h2 P hP hP1

end G
end PadicSections
