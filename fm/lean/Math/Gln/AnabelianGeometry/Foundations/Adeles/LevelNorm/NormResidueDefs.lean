import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.FiniteSeparable

namespace PadicSections
namespace G

open Classical

section
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

noncomputable def residueOrZero₂ {F : Type} [Field F] (O : ValuationSubring F) (x : F) :
    IsLocalRing.ResidueField O :=
  if h : x ∈ O then IsLocalRing.residue O ⟨x, h⟩ else 0

noncomputable def residueDegreeOrderSum (O : ValuationSubring K) (S : Finset (ValuationSubring K'))
    (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O) (o : ValuationSubring K' → ℤ) : ℤ :=
  ∑ O' ∈ S.attach, (residueDegreeOver O O'.1 ((hS O'.1).1 O'.2) : ℤ) * o O'.1

def normOrderResidueFormula (O : ValuationSubring K) (t : K) (S : Finset (ValuationSubring K'))
    (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O) (a' : K') (o : ValuationSubring K' → ℤ) :
    Prop :=
  O.valuation (Algebra.norm K a') = O.valuation t ^ residueDegreeOrderSum O S hS o ∧
  residueOrZero₂ O (Algebra.norm K a' * t ^ (-residueDegreeOrderSum O S hS o)) =
    ∏ O' ∈ S.attach, residueNormOver O O'.1 ((hS O'.1).1 O'.2)
      (residueOrZero₂ O'.1 (a' * algebraMap K K' t ^ (-(o O'.1))))

def hasOrdersAbove (t : K) (S : Finset (ValuationSubring K')) (a' : K')
    (o : ValuationSubring K' → ℤ) : Prop :=
  a' ≠ 0 ∧ ∀ O' ∈ S, O'.valuation a' = O'.valuation (algebraMap K K' t) ^ (o O')

def isUnramifiedDVRSetting (O : ValuationSubring K) (t : K) (S : Finset (ValuationSubring K')) :
    Prop :=
  FiniteDimensional K K' ∧ Algebra.IsSeparable K K' ∧ IsDiscreteValuationRing O ∧
  Finite (IsLocalRing.ResidueField O) ∧ O.valuation t < 1 ∧
  (∀ a : K, O.valuation a < 1 → O.valuation a ≤ O.valuation t) ∧
  ∀ O' ∈ S, IsDiscreteValuationRing O' ∧ O'.valuation (algebraMap K K' t) < 1 ∧
    ∀ a : K', O'.valuation a < 1 → O'.valuation a ≤ O'.valuation (algebraMap K K' t)

noncomputable def singleOrderAt (O₁ : ValuationSubring K') : ValuationSubring K' → ℤ :=
  fun O' => if O' = O₁ then 1 else 0

end

def NormFormulaForUnits : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O),
    isUnramifiedDVRSetting O t S →
    ∀ u : K', hasOrdersAbove t S u 0 → normOrderResidueFormula O t S hS u 0

def NormFormulaForUniformizers : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O),
    isUnramifiedDVRSetting O t S →
    ∀ O₁ ∈ S, ∃ p : K', hasOrdersAbove t S p (singleOrderAt O₁) ∧
      normOrderResidueFormula O t S hS p (singleOrderAt O₁)

end G
end PadicSections
