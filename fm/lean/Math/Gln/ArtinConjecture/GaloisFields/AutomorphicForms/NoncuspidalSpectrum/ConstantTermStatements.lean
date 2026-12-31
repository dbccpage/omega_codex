import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.SeminormDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.NoncuspidalSpectrum.InertSphericalForms

set_option autoImplicit false

noncomputable section

namespace ArtinGalois.NoncuspidalSpectrum
open ArtinGalois.UGrp ArtinGalois.UGrpF ArtinGalois.SmallHeckeOperators MeasureTheory Filter NumberField

def RightInvariantFunctions₂ {H : Type} [Group H] (J : Subgroup H) : Set (H → ℂ) := {u | ∀ j ∈ J, ∀ g, u (g * j) = u g}

def L2S {H : Type} [Group H] [MeasurableSpace H] (Γ : Subgroup H) (μ : Measure H) (Fd : Set H) : Set (H → ℂ) :=
  {u | (∀ γ ∈ Γ, ∀ g, u (γ * g) = u g) ∧ MemLp u 2 (μ.restrict Fd)}

def HasConstantParameterCard {K : Type} [Field K] [NumberField K] (N : ℕ) (x : Pt K) : Prop := ∀ w, (x w).card = N

def IsEisensteinSubspace {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {K F : Type} [Field K] [NumberField K] (N : ℕ)
    (nrm : (H → ℂ) → ℝ) (V : Set (H → ℂ)) (act : F → (H → ℂ) → H → ℂ) (ev : F → Pt K → ℂ) (I : Subgroup H)
    (ν : Measure I) (Tst : (I → ℂ) → Prop) : Prop :=
  ∀ x : Pt K, HasConstantParameterCard N x → Present nrm V act ev I ν Tst x → Eis x

section gl
variable {K : Type} [Field K] [NumberField K]

def LevelGL {m : ℕ} (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m))) : Prop :=
  (∀ g ∈ J, g.1 = 1) ∧ IsOpen {f : SimpleTraceFormula.GF K m | ((1, f) : AutomorphicRepresentationsGL.GA K (Fin m)) ∈ J} ∧
  IsCompact {f : SimpleTraceFormula.GF K m | ((1, f) : AutomorphicRepresentationsGL.GA K (Fin m)) ∈ J} ∧ ∀ w ∈ 𝒲, ∀ g : AutomorphicRepresentationsGL.GA K (Fin m), g.1 = 1 → (∀ w', w' ≠ w → SimpleTraceFormula.cp w' g.2 = 1) →
    SimpleTraceFormula.cp w g.2 ∈ RamanujanSelberg.KO w m → g ∈ J

def heckeActionAtPlacesGL {m : ℕ} (𝒲 : Set (RamanujanSelberg.Pl K)) (h : {h : SphericalHeckeElement K m // h.IsSupportedAt₂ 𝒲}) (φ : AutomorphicRepresentationsGL.GA K (Fin m) → ℂ) :
    AutomorphicRepresentationsGL.GA K (Fin m) → ℂ := heckeActionGL h.1 φ

def evW {m : ℕ} (𝒲 : Set (RamanujanSelberg.Pl K)) (h : {h : SphericalHeckeElement K m // h.IsSupportedAt₂ 𝒲}) (x : Pt K) : ℂ := h.1.ev x

def IsStandardDataGL (m : ℕ) (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m))) (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin m)))
    (Fd : Set (AutomorphicRepresentationsGL.GA K (Fin m))) (ν : Measure (ArchimedeanGL K m)) : Prop :=
  Large 𝒲 ∧ LevelGL 𝒲 J ∧ μ.IsHaarMeasure ∧ IsFundamentalDomain (Gam K m) Fd μ ∧ ν.IsHaarMeasure

def ParabolicPartsEisensteinGL (m : ℕ) (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m))) (ν : Measure (ArchimedeanGL K m)) : Prop :=
  ∀ U ∈ SimpleTraceFormula.AdelicUnipotentRadicals K m, ∀ [MeasurableSpace (AutomorphicRepresentationsGL.GA K (Fin m) ⧸ UnipotentParabolicJoin (Gam K m) U)] [BorelSpace (AutomorphicRepresentationsGL.GA K (Fin m) ⧸ UnipotentParabolicJoin (Gam K m) U)]
    (ρ : Measure (AutomorphicRepresentationsGL.GA K (Fin m) ⧸ UnipotentParabolicJoin (Gam K m) U)), IsInvariantQuotientMeasure (UnipotentParabolicJoin (Gam K m) U) ρ → IsFiniteMeasureOnCompacts ρ →
    IsEisensteinSubspace m (quotientL2Norm (UnipotentParabolicJoin (Gam K m) U) ρ) (ParabolicQuotientL2 (UnipotentParabolicJoin (Gam K m) U) ρ ∩ RightInvariantFunctions₂ J) (heckeActionAtPlacesGL 𝒲) (evW 𝒲) (ArchimedeanGL K m) ν IsArchTestFunctionGL

def NoncuspidalEisensteinGL : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m)))
    (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin m))) (Fd : Set (AutomorphicRepresentationsGL.GA K (Fin m))) (ν : Measure (ArchimedeanGL K m)), IsStandardDataGL m 𝒲 J μ Fd ν →
    ParabolicPartsEisensteinGL m 𝒲 J ν →
    IsEisensteinSubspace m (l2 μ Fd) (Vnc (Gam K m) (SimpleTraceFormula.AdelicUnipotentRadicals K m) μ Fd ∩ RightInvariantFunctions₂ J) (heckeActionAtPlacesGL 𝒲) (evW 𝒲) (ArchimedeanGL K m) ν IsArchTestFunctionGL

def OnlyIsobaricPresentGL (K : Type) [Field K] [NumberField K] (m : ℕ) : Prop :=
  ∀ (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m))) (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin m))) (Fd : Set (AutomorphicRepresentationsGL.GA K (Fin m)))
    (ν : Measure (ArchimedeanGL K m)), IsStandardDataGL m 𝒲 J μ Fd ν → ∀ x : Pt K, HasConstantParameterCard m x →
    Present (l2 μ Fd) (L2S (Gam K m) μ Fd ∩ RightInvariantFunctions₂ J) (heckeActionAtPlacesGL 𝒲) (evW 𝒲) (ArchimedeanGL K m) ν IsArchTestFunctionGL x → IsIsobaric x

def ParabolicEisensteinOfIsobaricGL : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), (∀ m' < m, 0 < m' → OnlyIsobaricPresentGL K m') →
    ∀ (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m))) (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin m))) (Fd : Set (AutomorphicRepresentationsGL.GA K (Fin m)))
      (ν : Measure (ArchimedeanGL K m)), IsStandardDataGL m 𝒲 J μ Fd ν → ParabolicPartsEisensteinGL m 𝒲 J ν

def CuspGL : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (𝒲 : Set (RamanujanSelberg.Pl K)) (J : Subgroup (AutomorphicRepresentationsGL.GA K (Fin m)))
    (μ : Measure (AutomorphicRepresentationsGL.GA K (Fin m))) (Fd : Set (AutomorphicRepresentationsGL.GA K (Fin m))) (ν : Measure (ArchimedeanGL K m)), 0 < m → IsStandardDataGL m 𝒲 J μ Fd ν →
    ∀ x : Pt K, HasConstantParameterCard m x → Present (l2 μ Fd) (L2S (Gam K m) μ Fd ∩ RightInvariantFunctions₂ J) (heckeActionAtPlacesGL 𝒲) (evW 𝒲) (ArchimedeanGL K m) ν IsArchTestFunctionGL x →
      ¬ Present (l2 μ Fd) (Vnc (Gam K m) (SimpleTraceFormula.AdelicUnipotentRadicals K m) μ Fd ∩ RightInvariantFunctions₂ J) (heckeActionAtPlacesGL 𝒲) (evW 𝒲) (ArchimedeanGL K m) ν IsArchTestFunctionGL x →
      IsIsobaricOfLength 1 x

end gl

section u
variable {Kp : Type} [Field Kp] [NumberField Kp] {n : ℕ} (D : Datum Kp (Fin n))
  {K : Type} [Field K] [NumberField K] [Algebra Kp K] (E : Ext D K)

def VOk (𝒱 : Set (RamanujanSelberg.Pl Kp)) : Prop :=
  (∀ v ∈ 𝒱, Split D v) ∧ Large {w : RamanujanSelberg.Pl K | ∃ v ∈ 𝒱, w = wOf D E v ∨ IsConjugatePlaceUnderInvolution D E (wOf D E v) w}

def LevelU (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) : Prop :=
  (∀ g ∈ J, locInf D g = 1) ∧
  IsOpen ((Subtype.val : {g : (ud D).H // locInf D g = 1} → (ud D).H) ⁻¹' (J : Set (ud D).H)) ∧
  IsCompact (J : Set (ud D).H) ∧ ∀ v ∈ 𝒱, ∀ g : UnitaryAdelicPoints₂ D, locInf D g = 1 → (∀ w, w ≠ v → loc D w g = 1) →
    (∃ k ∈ RamanujanSelberg.KO v n, prS D v (loc D v g) = k.val) → g ∈ J

def actV (𝒱 : Set (RamanujanSelberg.Pl Kp)) (h : {h : SphericalHeckeElement Kp n // h.IsSupportedAt₂ 𝒱}) (φ : (ud D).H → ℂ) : (ud D).H → ℂ := heckeActionUnitary D h.1 φ
def evV (𝒱 : Set (RamanujanSelberg.Pl Kp)) (h : {h : SphericalHeckeElement Kp n // h.IsSupportedAt₂ 𝒱}) (x : Pt K) : ℂ := evU D E h.1 x

def IsConjugateDualPoint (𝒱 : Set (RamanujanSelberg.Pl Kp)) (x : Pt K) : Prop :=
  HasConstantParameterCard n x ∧ ∀ v ∈ 𝒱, ∀ w, IsConjugatePlaceUnderInvolution D E (wOf D E v) w → x w = (x (wOf D E v)).map (·⁻¹)

def IsEisensteinSpaceUnitary (𝒱 : Set (RamanujanSelberg.Pl Kp)) (nrm : ((ud D).H → ℂ) → ℝ) (V : Set ((ud D).H → ℂ)) (ν : Measure (ArchimedeanSubgroup₂ D)) : Prop :=
  ∀ x : Pt K, IsConjugateDualPoint D E 𝒱 x → Present nrm V (actV D 𝒱) (evV D E 𝒱) (ArchimedeanSubgroup₂ D) ν (IsArchTestFunctionUnitary D) x → Eis x

def IsStandardDataUnitary (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (μ : Measure (ud D).H) (Fd : Set (ud D).H)
    (ν : Measure (ArchimedeanSubgroup₂ D)) : Prop :=
  VOk D E 𝒱 ∧ LevelU D 𝒱 J ∧ μ.IsHaarMeasure ∧ IsFundamentalDomain (ud D).Γ Fd μ ∧ ν.IsHaarMeasure

def ParabolicPartsEisensteinUnitary (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)) : Prop :=
  ∀ U ∈ (ud D).𝒩, ∀ [MeasurableSpace ((ud D).H ⧸ UnipotentParabolicJoin (ud D).Γ U)] [BorelSpace ((ud D).H ⧸ UnipotentParabolicJoin (ud D).Γ U)]
    (ρ : Measure ((ud D).H ⧸ UnipotentParabolicJoin (ud D).Γ U)), IsInvariantQuotientMeasure (UnipotentParabolicJoin (ud D).Γ U) ρ → IsFiniteMeasureOnCompacts ρ →
    IsEisensteinSpaceUnitary D E 𝒱 (quotientL2Norm (UnipotentParabolicJoin (ud D).Γ U) ρ) (ParabolicQuotientL2 (UnipotentParabolicJoin (ud D).Γ U) ρ ∩ RightInvariantFunctions₂ J) ν

def NoncuspidalEisensteinUnitary : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (K : Type) [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K) (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (μ : Measure (ud D).H)
    (Fd : Set (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)), IsStandardDataUnitary D E 𝒱 J μ Fd ν → ParabolicPartsEisensteinUnitary D E 𝒱 J ν →
    IsEisensteinSpaceUnitary D E 𝒱 (l2 μ Fd) (Vnc (ud D).Γ (ud D).𝒩 μ Fd ∩ RightInvariantFunctions₂ J) ν

def HasInfU (φ : (ud D).H → ℂ) : Prop :=
  (∀ w, ∃ l, HasUnitaryInfinitesimalCharacter₂ ((inf D E).jR w) φ l) ∧ (∀ w, ∃ l, HasComplexInfinitesimalCharacter ((inf D E).complexPlaceEmbedding₃ w) φ l) ∧
  ∀ w, ∃ l, HasComplexInfinitesimalCharacter (fun A => (inf D E).complexPlaceEmbedding₃ w (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) A)) φ l

def CuspidalOfNonEisensteinUnitary : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (K : Type) [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K) (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (μ : Measure (ud D).H)
    (Fd : Set (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)), IsStandardDataUnitary D E 𝒱 J μ Fd ν → ParabolicPartsEisensteinUnitary D E 𝒱 J ν →
    ∀ φ, ArtinGalois.UnitaryDescentEigenforms.IsUnitaryAutomorphicForm D φ → φ ∈ RightInvariantFunctions₂ J → HasInfU D E φ → ∀ x : Pt K, IsConjugateDualPoint D E 𝒱 x →
      (∀ h : {h : SphericalHeckeElement Kp n // h.IsSupportedAt₂ 𝒱}, heckeActionUnitary D h.1 φ = evU D E h.1 x • φ) → ¬ Eis x →
      SymplecticTransfer.Cuspidal (ud D).Γ (ud D).𝒩 φ

def OnlyIsobaricPresentUnitary : Prop :=
  ∀ (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (μ : Measure (ud D).H) (Fd : Set (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)),
    IsStandardDataUnitary D E 𝒱 J μ Fd ν → ∀ x : Pt K, IsConjugateDualPoint D E 𝒱 x →
    Present (l2 μ Fd) (L2S (ud D).Γ μ Fd ∩ RightInvariantFunctions₂ J) (actV D 𝒱) (evV D E 𝒱) (ArchimedeanSubgroup₂ D) ν (IsArchTestFunctionUnitary D) x → IsIsobaric x

def L6U : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (n : ℕ) (D : Datum Kp (Fin n)) (K : Type) [Field K] [NumberField K]
    [Algebra Kp K] (E : Ext D K), (∀ m < n, 0 < m → OnlyIsobaricPresentGL K m) →
    (∀ m < n, Odd m → ∀ (D' : Datum Kp (Fin m)) (E' : Ext D' K), D'.d = D.d → OnlyIsobaricPresentUnitary D' E') →
    ∀ (𝒱 : Set (RamanujanSelberg.Pl Kp)) (J : Subgroup (ud D).H) (μ : Measure (ud D).H) (Fd : Set (ud D).H) (ν : Measure (ArchimedeanSubgroup₂ D)),
      IsStandardDataUnitary D E 𝒱 J μ Fd ν → ParabolicPartsEisensteinUnitary D E 𝒱 J ν

end u

end ArtinGalois.NoncuspidalSpectrum

end
