import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.HeightProperties
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.QuasiSplitUnitaryReduction
open NumberField Matrix MeasureTheory Filter IsDedekindDomain ArtinGalois.UGrp

variable (Kp : Type) [Field Kp] [NumberField Kp] {N : ℕ} (D : Datum Kp (Fin N))
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

def StHtU2 : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  (∀ g : UnitaryAdelicPoints₂ D, c ≤ ArtinGalois.SmallHeckeOperators.adelicSize D g) ∧ (∀ g h : UnitaryAdelicPoints₂ D, ArtinGalois.SmallHeckeOperators.adelicSize D (g * h) ≤ C * ArtinGalois.SmallHeckeOperators.adelicSize D g * ArtinGalois.SmallHeckeOperators.adelicSize D h) ∧
  Continuous (ArtinGalois.SmallHeckeOperators.adelicSize D) ∧ (∀ g : UnitaryAdelicPoints₂ D, ArtinGalois.SmallHeckeOperators.adelicSize D g⁻¹ = ArtinGalois.SmallHeckeOperators.adelicSize D g) ∧
  (∀ R, IsCompact {g : UnitaryAdelicPoints₂ D | ArtinGalois.SmallHeckeOperators.adelicSize D g ≤ R}) ∧ ∃ C' r : ℝ, ∀ R ≥ (1 : ℝ),
    {γ : UnitaryAdelicPoints₂ D | γ ∈ ΓU D ∧ ArtinGalois.SmallHeckeOperators.adelicSize D γ ≤ R}.Finite ∧
    ({γ : UnitaryAdelicPoints₂ D | γ ∈ ΓU D ∧ ArtinGalois.SmallHeckeOperators.adelicSize D γ ≤ R}.ncard : ℝ) ≤ C' * R ^ r

def ComparableSizeHeightForAllData : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)), StHtU2 Kp D
def QuasiSplitAuxiliaryBoundOfHeight : Prop := QuasiSplitIwasawa → QuasiSplitSiegelSets → ComparableSizeHeightForAllData → QuasiSplitMeasures → QuasiSplitAuxiliaryBound
def DecOf2 : Prop := QuasiSplitIwasawa → QuasiSplitSiegelSets → ComparableSizeHeightForAllData → QuasiSplitMeasures → QuasiSplitAuxiliaryBound → TDec

def AdIso : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N)) (K : Type) [Field K]
  [NumberField K] [Algebra Kp K] (E : Ext D K), ∃ φ : AKd D.d ≃+* AdeleRing (𝓞 K) K, Continuous φ ∧ Continuous φ.symm ∧
    ∀ z : Q Kp D.d, φ (φd D.d z) = algebraMap K (AdeleRing (𝓞 K) K) (Ext.toK D E z)

def IwasawaOfAdeleIso : Prop := AdIso → QuasiSplitIwasawa
def SiegOf : Prop := AdIso → QuasiSplitIwasawa → QuasiSplitSiegelSets

end ArtinGalois.QuasiSplitUnitaryReduction
