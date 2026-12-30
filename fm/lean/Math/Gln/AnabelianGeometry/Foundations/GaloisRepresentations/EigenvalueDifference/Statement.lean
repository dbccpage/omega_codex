import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.OpenSubgroup

noncomputable section

namespace PadicSections
namespace G

open HR

def UnitMultisetGroupRingSum {k : Type} [Field k] (B : Multiset kˣ) : MonoidAlgebra ℤ kˣ :=
  (B.map fun b => MonoidAlgebra.single b (1 : ℤ)).sum

def EigenvalueDifferenceAlmostAllPlaces : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (Fm : PlaceCalculusFamily K) (m b : ℕ), IsOpen (Fm.Gla m b : Set (HE.GK K)) →
  ∀ e : PlaceDegreeTuple K 0 → UnitsGroupRing₂,
    (∀ x ∈ Dat Fm p 0 m b, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) →
    (∀ x ∈ Dat Fm p 0 m b, ∀ j, 1 ≤ j → e (x.1, x.2.1 * j, x.2.2) = groupRingPowerMap j (e x)) →
  ∀ (N : Type) [Field N] [Algebra ℚ_[l] N] [FiniteDimensional ℚ_[l] N] [TopologicalSpace N]
    [IsModuleTopology ℚ_[l] N] (ι : Qb →+* AlgebraicClosure N) (d₁ d₂ : ℕ)
    (R₁ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin d₁) N)
    (R₂ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin d₂) N),
    (∀ i j, Continuous fun g => (R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j) →
    (∀ i j, Continuous fun g => (R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j) →
    (∀ g i j, IsIntegralOverPadicInt l ((R₁ g : Matrix (Fin d₁) (Fin d₁) N) i j)) →
    (∀ g i j, IsIntegralOverPadicInt l ((R₂ g : Matrix (Fin d₂) (Fin d₂) N) i j)) →
    (∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ s : ValuationSubring (HE.Cl K), s ≠ ⊤ →
      HE.below s ∉ S → ∀ g : Fm.Gla m b, HE.InertAt (g : HE.GK K) s → R₁ g = 1 ∧ R₂ g = 1) →
    (∀ x ∈ Dat Fm p 0 m b, ∀ g : Fm.Gla m b, HE.Fr p (g : HE.GK K) x.1 x.2.1 →
      ∃ A₁ A₂ : Multiset Qbˣ, e x = ofUnitsMultiset A₁ - ofUnitsMultiset A₂ ∧
        ((R₁ g⁻¹ : Matrix (Fin d₁) (Fin d₁) N).charpoly.map (algebraMap N (AlgebraicClosure N)) =
          (A₁.map fun a => Polynomial.X - Polynomial.C (ι a)).prod) ∧
        ((R₂ g⁻¹ : Matrix (Fin d₂) (Fin d₂) N).charpoly.map (algebraMap N (AlgebraicClosure N)) =
          (A₂.map fun a => Polynomial.X - Polynomial.C (ι a)).prod)) →
    (∃ Nn : Subgroup (HE.GK K), HE.OpenNormalIn (Fm.Gla m b) Nn ∧ ∃ (m₁ m₂ : ℕ)
      (U₁ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin m₁) (IsLocalRing.ResidueField PP))
      (U₂ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin m₂) (IsLocalRing.ResidueField PP)),
      (∀ g : Fm.Gla m b, (g : HE.GK K) ∈ Nn → U₁ g = 1 ∧ U₂ g = 1) ∧
      ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ x ∈ Dat Fm p 0 m b, HE.below x.1 ∉ S →
        ∀ g : Fm.Gla m b, HE.Fr p (g : HE.GK K) x.1 x.2.1 →
          ∃ B₁ B₂ : Multiset (IsLocalRing.ResidueField PP)ˣ,
            (U₁ g⁻¹ : Matrix (Fin m₁) (Fin m₁) _).charpoly =
              (B₁.map fun a => Polynomial.X - Polynomial.C (a : IsLocalRing.ResidueField PP)).prod ∧
            (U₂ g⁻¹ : Matrix (Fin m₂) (Fin m₂) _).charpoly =
              (B₂.map fun a => Polynomial.X - Polynomial.C (a : IsLocalRing.ResidueField PP)).prod ∧
            uMap PP (e x) = UnitMultisetGroupRingSum B₁ - UnitMultisetGroupRingSum B₂) ∧
    (∀ c : ℕ, 1 ≤ c → ∃ Nc : Subgroup (HE.GK K), HE.OpenNormalIn (Fm.Gla m b) Nc ∧ ∃ (m₁ m₂ : ℕ)
      (U₁ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin m₁) (PP ⧸ Ideal.span {((p : PP) ^ c)}))
      (U₂ : Fm.Gla m b →* Matrix.GeneralLinearGroup (Fin m₂) (PP ⧸ Ideal.span {((p : PP) ^ c)})),
      (∀ g : Fm.Gla m b, (g : HE.GK K) ∈ Nc → U₁ g = 1 ∧ U₂ g = 1) ∧
      ∃ S : Set (ValuationSubring K), S.Finite ∧ ∀ x ∈ Dat Fm p 0 m b, HE.below x.1 ∉ S →
        ∀ g : Fm.Gla m b, HE.Fr p (g : HE.GK K) x.1 x.2.1 →
          reduceModPrimePow₃ PP p c (groupRingSumHom (e x)) =
            (U₁ g⁻¹ : Matrix (Fin m₁) (Fin m₁) _).trace - (U₂ g⁻¹ : Matrix (Fin m₂) (Fin m₂) _).trace)

def EigenvalueDifferenceImplication : Prop := UnitRootOpenSubgroup → EigenvalueDifferenceAlmostAllPlaces

end G
end PadicSections
