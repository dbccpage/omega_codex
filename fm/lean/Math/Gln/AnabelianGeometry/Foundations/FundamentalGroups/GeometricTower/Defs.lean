import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs

noncomputable section

namespace PadicSections
namespace G

variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

noncomputable abbrev proLGeometricFixedField (H : Subgroup (proLGeometricGroup ka K l)) : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l) :=
  IntermediateField.fixedField H

noncomputable abbrev geometricLevelField (H : Subgroup (proLGeometricGroup ka K l)) : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l) :=
  proLGeometricFixedField H

def IsKrullOpenSubgroup (H : Subgroup (proLGeometricGroup ka K l)) : Prop := IsOpen (H : Set (proLGeometricGroup ka K l))

section Partner
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂]

def imageSubgroupUnderIso (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (H : Subgroup (proLGeometricGroup ka₂ K₂ l)) :
    Subgroup (proLGeometricGroup ka₁ K₁ l) :=
  H.map al.toMulEquiv.toMonoidHom

end Partner

def geometricConjSubgroup (g : proLGeometricGroup ka K l) (H : Subgroup (proLGeometricGroup ka K l)) : Subgroup (proLGeometricGroup ka K l) :=
  H.map (MulAut.conj g).toMonoidHom

def stabilizerInSubgroup (H : Subgroup (proLGeometricGroup ka K l)) (r : proL ka K l) : Subgroup (proLGeometricGroup ka K l) :=
  H ⊓ MulAction.stabilizer (proLGeometricGroup ka K l) r

def IsCompatiblePrimitiveRootSystem {ka K : Type} [Finite ka] [Field K] (l : ℕ) (z : ℕ → proL ka K l) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

section Kum
variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂]

def GeometricKummerRelation (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) (z : ℕ → proL ka₂ K₂ l) (z' : ℕ → proL ka₁ K₁ l)
    (S : Subgroup (proLGeometricGroup ka₂ K₂ l)) (a : ℕ) (f : proL ka₂ K₂ l) (f' : proL ka₁ K₁ l) : Prop :=
  f ≠ 0 ∧ f' ≠ 0 ∧ ∀ g ∈ S, ∀ (y : proL ka₂ K₂ l) (y' : proL ka₁ K₁ l), y ^ (l ^ a) = f →
    y' ^ (l ^ a) = f' → ∀ i : ℕ, g y = z a ^ i * y → al g y' = z' a ^ i * y'

end Kum

def IsOpenLevelSubgroup {ka K : Type} [Finite ka] [Field K] {l : ℕ} (S : Subgroup (proLGeometricGroup ka K l)) : Prop :=
  ∃ H, IsKrullOpenSubgroup H ∧ S = H

section Places
variable {F : Type} [Field F]

abbrev HasOrderAtValuation (V : ValuationSubring F) (f : F) (m : ℤ) : Prop := HasOrderAtValuationSubring V f m

variable (F) in
abbrev ValuationDivisor : Type := ValuationDivisor₂ F

abbrev valuationDivisorDegree (D : ValuationDivisor F) : ℤ := valuationSubringDivisorDegree D

abbrev IsPrincipalValuationDivisor (D : ValuationDivisor F) : Prop := IsPrincipalValuationDivisor₂ D

variable (F) in
abbrev picZeroTorsionCard (p : ℕ) : ℕ := valuationPicZeroTorsionCard F p

end Places

def valuationSubringRestrict {ka K : Type} [Finite ka] [Field K] {l : ℕ}
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (proL ka K l)) (V : ValuationSubring (proL ka K l)) :
    ValuationSubring E :=
  V.comap E.val.toRingHom

def valuationSubringGaloisImage {ka K : Type} [Finite ka] [Field K] {l : ℕ} (g : proLGeometricGroup ka K l)
    (V : ValuationSubring (proL ka K l)) : ValuationSubring (proL ka K l) :=
  V.comap g.symm.toAlgHom.toRingHom

def IsProLTowerConstant {ka K : Type} [Finite ka] [Field K] {l : ℕ} (c : proL ka K l) : Prop :=
  (c : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)

end G
end PadicSections

end
