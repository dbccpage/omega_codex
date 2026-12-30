import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.TowerFields
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def KummerCoverPairData (p l : ℕ) {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') : Prop :=
  ∀ (h : F) (A B : HDiv k F) (m j : ℕ), IsPrimeDegreePair l A B m → IsDivOf k F h (A - B) → m < l ^ j →
    ∃ (C : KummerCover k F (l ^ j) h) (f' : F') (N' : HDiv k' F') (C' : KummerCover k' F' (l ^ j) f') (g : ℤ),
      IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N') ∧
      HasRiemannRochGenus k C.E g ∧ HasRiemannRochGenus k' C'.E g ∧
      ∃ (n₁ : ℕ) (β₁ : HPlace k C.E ≃ HPlace k' C'.E) (mp₁ : WGa k C.E n₁ →+ Pic k' C'.E),
        (∃ a : ℕ, n₁ = l ^ a) ∧ p < n₁ ∧ CoreField p k C.E ∧ CoreField p k' C'.E ∧
        TIn p l n₁ β₁ mp₁ ∧
        ∃ (y : C.E) (Z B₀ : HDiv k C.E), IsDivOf k C.E y (Z - B₀) ∧ 0 ≤ Z ∧
          (∀ V, Z V = 0 ∨ B₀ V = 0) ∧ (∀ V, B₀ V = 0 ∨ B₀ V = 1) ∧ B₀ ≠ 0 ∧
          ∀ c c' : k, c ≠ c' → ∀ D : HDiv k C.E,
            IsDivOf k C.E ((y - algebraMap k C.E c) / (y - algebraMap k C.E c')) D →
            divisorEquivOfPlaceEquiv β₁ D ∈ Prin k' C'.E → ∃ z : C'.E, FunctionFieldElementDegree k' C'.E z = m

def KummerCoverDataOnAllLevels : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        KummerCoverPairData p l β ∧ KummerCoverPairData p l β.symm

theorem partnerKummerCovers_of_cov (p l : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hl : l.Prime) (hlp : l ≠ p)
    (hC : ∀ n : ℕ, FibreDifferenceConclusion p l n) {k F k' F' : Type} [Field k] [Field F] [Algebra k F]
    [Field k'] [Field F'] [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F')
    (hd : KummerCoverPairData p l β) : PartnerKummerCovers l k F k' F' β := by
  refine ⟨fun h A B m j hAB hh hml => ?_⟩
  obtain ⟨C, f', N', C', g, hdiv, hR, hR', n₁, β₁, mp₁, hn₁, hpn, hF, hF', hT, y, Z, B₀, hy, hZ,
    hZB, hB₀, hB₀0, hz⟩ := hd h A B m j hAB hh hml
  obtain ⟨c, c', hcc, D, hD, hP⟩ :=
    hC n₁ k C.E k' C'.E β₁ mp₁ hp hp2 hl hlp hn₁ hpn hF hF' hT y Z B₀ hy hZ hZB hB₀ hB₀0
  exact ⟨C, f', N', C', g, hdiv, hR, hR', hz c c' hcc D hD hP⟩

theorem partnerKummerCoversBothWays_of (hC : ∀ p l n : ℕ, FibreDifferenceConclusion p l n) (hcov : KummerCoverDataOnAllLevels) : PartnerKummerCoversBothWays := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hp hp2 hH hK hA H hHo β hβ
  have hH0 := hH
  obtain ⟨hl, hl₁, -, -, -, -, -⟩ := hH0
  have hlp : l ≠ p := by
    intro e
    subst e
    exact hl₁ (CharP.cast_eq_zero ka₁ l)
  obtain ⟨h1, h2⟩ := hcov p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hH hK hA H hHo β hβ
  exact ⟨partnerKummerCovers_of_cov p l hp hp2 hl hlp (hC p l) β h1, partnerKummerCovers_of_cov p l hp hp2 hl hlp (hC p l) β.symm h2⟩

end G
end PadicSections

end
