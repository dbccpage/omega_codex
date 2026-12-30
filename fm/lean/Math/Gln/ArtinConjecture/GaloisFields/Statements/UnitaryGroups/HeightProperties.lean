import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.QuasiSplitModel
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.QuasiSplitUnitaryReduction
open NumberField Matrix MeasureTheory Filter IsDedekindDomain ArtinGalois.UGrp

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ} {D : Datum Kp (Fin N)}
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

def RadicalRootLowerBound (u : QuasiSplitBorel D) : Prop := ∀ μ : Measure (UnitaryAdelicPoints₂ D), μ.IsHaarMeasure → ∀ α ∈ UnitaryTestFunctions₂ D, ∃ K2, IsCompact K2 ∧
  ∀ Ω c (r : ℝ), u.IsΩ Ω → ∃ r' : ℝ, ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ → ∀ j ν F,
    1 ≤ j → j ≤ u.n → SymplecticTransfer.IsQ (ΓU D) (unitaryUnipotentRadical₂ D (u.maximalParabolicCocharacter₃ j)) ν F → ∀ g t (s : ℝ), u.Sieg Ω c g t →
    (∀ a b, u.maximalParabolicCocharacter₃ j b < u.maximalParabolicCocharacter₃ j a → s ≤ t a - t b) →
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ g - ∫ x in F, LocalHarmonicAnalysis.CuspFormDecay.cv μ α φ (x.1 * g) ∂ν‖ ≤ C * B * Real.exp (r' * ‖t‖ - M * s)

variable (D) in
def AdelicSizeHeightProperties : Prop :=
  (∀ g : UnitaryAdelicPoints₂ D, 1 ≤ ArtinGalois.SmallHeckeOperators.adelicSize D g) ∧ (∀ g h : UnitaryAdelicPoints₂ D, ArtinGalois.SmallHeckeOperators.adelicSize D (g * h) ≤ ArtinGalois.SmallHeckeOperators.adelicSize D g * ArtinGalois.SmallHeckeOperators.adelicSize D h) ∧
  Continuous (ArtinGalois.SmallHeckeOperators.adelicSize D) ∧ (∀ g : UnitaryAdelicPoints₂ D, ArtinGalois.SmallHeckeOperators.adelicSize D g⁻¹ = ArtinGalois.SmallHeckeOperators.adelicSize D g) ∧
  (∀ R, IsCompact {g : UnitaryAdelicPoints₂ D | ArtinGalois.SmallHeckeOperators.adelicSize D g ≤ R}) ∧ ∃ C r : ℝ, ∀ R ≥ (1 : ℝ),
    {γ : UnitaryAdelicPoints₂ D | γ ∈ ΓU D ∧ ArtinGalois.SmallHeckeOperators.adelicSize D γ ≤ R}.Finite ∧
    ({γ : UnitaryAdelicPoints₂ D | γ ∈ ΓU D ∧ ArtinGalois.SmallHeckeOperators.adelicSize D γ ≤ R}.ncard : ℝ) ≤ C * R ^ r

def QuasiSplitAuxiliaryBound : Prop := ForallQuasiSplit fun _ _ _ _ _ u => RadicalRootLowerBound u
def SizeHeightPropertiesForAllData : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)), AdelicSizeHeightProperties D

def MeasOf : Prop := QuasiSplitSiegelSets → QuasiSplitMeasures
def AuxiliaryBoundOfReduction : Prop := QuasiSplitIwasawa → QuasiSplitSiegelSets → SizeHeightPropertiesForAllData → QuasiSplitMeasures → QuasiSplitAuxiliaryBound
def DecOf : Prop := QuasiSplitIwasawa → QuasiSplitSiegelSets → SizeHeightPropertiesForAllData → QuasiSplitMeasures → QuasiSplitAuxiliaryBound → TDec

end ArtinGalois.QuasiSplitUnitaryReduction
