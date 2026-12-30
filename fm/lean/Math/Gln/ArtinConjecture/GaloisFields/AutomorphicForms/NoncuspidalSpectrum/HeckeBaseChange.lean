import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.ConditionalStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.QuasiSplitModel

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.HeckeBaseChangeUnitary
open ArtinGalois.UGrp ArtinGalois.UGrpF ArtinGalois.SmallHeckeOperators ArtinGalois.NoncuspidalSpectrum ArtinGalois.NoncuspidalSmallHeckeInputs MeasureTheory

def HeckeBaseChangePartner : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (K : Type) [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K) (𝒱 : Set (RamanujanSelberg.Pl Kp)), (∀ v ∈ 𝒱, Split D v) → ∃ C : ℕ,
    ∀ h : SphericalHeckeElement K n, h.IsSupportedAt₂ {w | ∃ v ∈ 𝒱, w = wOf D E v ∨ IsConjugatePlaceUnderInvolution D E (wOf D E v) w} →
      ∃ h' : SphericalHeckeElement Kp n, h'.IsSupportedAt₂ 𝒱 ∧ h'.cost ≤ C * h.cost ∧
        ∀ x : Pt K, IsConjugateDualPoint D E 𝒱 x → (∀ v ∈ 𝒱, (0 : ℂ) ∉ x (wOf D E v)) → h'.ev (pointOverRealSubfield D E x) = h.ev x

def HeckeBaseChangeOfSatakeMul : Prop := ArtinGalois.SatakeNonzeroParameters.SatakeMulNonzero → HeckeBaseChangePartner

def UnitaryReductionTheory : Prop := ArtinGalois.QuasiSplitUnitaryReduction.QuasiSplitIwasawa ∧ ArtinGalois.QuasiSplitUnitaryReduction.QuasiSplitSiegelSets ∧ ArtinGalois.QuasiSplitUnitaryReduction.QuasiSplitMeasures ∧ ArtinGalois.QuasiSplitUnitaryReduction.TDec ∧ ArtinGalois.QuasiSplitUnitaryReduction.OddUnitaryIsoQuasiSplitTotallyComplex

def MaximalCompactAtInfinity {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n)) {K : Type} [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K) : Subgroup (ud D).H :=
  Subgroup.closure ({g | ∃ w u, g = (inf D E).jR w u} ∪
    {g | ∃ w, ∃ u : GL (Fin (ud D).N) ℂ, (u : Matrix (Fin (ud D).N) (Fin (ud D).N) ℂ) ∈ Matrix.unitaryGroup (Fin (ud D).N) ℂ ∧
      g = (inf D E).complexPlaceEmbedding₃ w u})

def IsKFiniteAtInfinity {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n)) {K : Type} [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K) (φ : (ud D).H → ℂ) : Prop :=
  ∃ V : Submodule ℂ ((ud D).H → ℂ), FiniteDimensional ℂ V ∧ φ ∈ V ∧
    ∀ k ∈ MaximalCompactAtInfinity D E, ∀ ψ ∈ V, (fun g => ψ (g * k)) ∈ V

def CuspidalOfNonEisensteinKFinite : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (K : Type) [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K), IsOddUnramifiedStandardSetting (K := K) D → ∀ (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H)
    (μ : Measure (ud D).H) (Fd : Set (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)), IsStandardDataUnitary D E 𝒱 J μ Fd ν → ParabolicPartsEisensteinUnitary D E 𝒱 J ν →
    ∀ φ, ArtinGalois.UnitaryDescentEigenforms.IsUnitaryAutomorphicForm D φ → φ ∈ RightInvariantFunctions₂ J → HasInfU D E φ → IsKFiniteAtInfinity D E φ → ∀ x : Pt K, IsConjugateDualPoint D E 𝒱 x →
      (∀ h : {h : SphericalHeckeElement Kp n // h.IsSupportedAt₂ 𝒱}, heckeActionUnitary D h.1 φ = evU D E h.1 x • φ) → ¬ Eis x →
      SymplecticTransfer.Cuspidal (ud D).Γ (ud D).𝒩 φ

def NoncuspidalUnitaryOfBaseChange : Prop := L4 → SmallOperatorLemmasAndSatake → HeckeBaseChangePartner → UnitaryReductionTheory → NoncuspidalEisensteinUnitary

def CuspidalUnitaryOfBaseChange : Prop := L4 → SmallOperatorLemmasAndSatake → HeckeBaseChangePartner → UnitaryReductionTheory → CuspidalOfNonEisensteinKFinite

end ArtinGalois.HeckeBaseChangeUnitary

end
