import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace LimitIsomorphismProperties

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def UnramifiedTowerFamilyProposition : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (s t : ℕ → MarkedFamilyMember F) (Θ : LimIso F U s t) (j : ℕ),
      Same (dat (UP U (kS F)) Θ.D.Sf Θ.D.As F.l F.m F.b j (fun c => Θ.D.pl (GeneralLabelSequence F _ c)) Θ.D.nuL
          (mk U fun i => F.ze (s i).i) (fun a => Θ.D.pl (PS F s Θ.hs a)))
        (dat (UP U (kS F)) Θ.D'.Sf Θ.D'.As F.l F.m F.b j (fun c => Θ.D'.pl (GeneralLabelSequence F _ c)) Θ.D'.nuL
          (mk U fun i => F.ze (t i).i) (fun a => Θ.D'.pl (PS F t Θ.ht a)))

def LimitDataExist : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ ix : ℕ → F.I, Nonempty (GeneralUltralimitData F U ix)

def ExtensionExists : Prop := ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ o : MarkedFamilyMember F, ∃ x, Ext F o x

def LimitIsoSymmetric : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ s t : ℕ → MarkedFamilyMember F, GeneralUltralimitsIsomorphic F U s t → GeneralUltralimitsIsomorphic F U t s

def LimitIsomorphismExtension : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ s t : ℕ → MarkedFamilyMember F, GeneralUltralimitsIsomorphic F U s t → ∀ x : ℕ → MarkedFamilyMember F, (∀ i, Ext F (s i) (x i)) →
      ∃ x' : ℕ → MarkedFamilyMember F, (∀ i, Ext F (t i) (x' i)) ∧ GeneralUltralimitsIsomorphic F U x x'

def LimitIsoSymmetricWithConstantMap : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (s t : ℕ → MarkedFamilyMember F) (Θ : LimIso F U s t), ∃ Θ' : LimIso F U t s, Θ'.thK = Θ.thK.symm

def LimitIsoExtensionWithConstantMap : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (s t : ℕ → MarkedFamilyMember F) (Θ : LimIso F U s t) (x : ℕ → MarkedFamilyMember F), (∀ i, Ext F (s i) (x i)) →
      ∃ (x' : ℕ → MarkedFamilyMember F) (Θ' : LimIso F U x x'), (∀ i, Ext F (t i) (x' i)) ∧ Θ'.thK = Θ.thK

end LimitIsomorphismProperties
end G
end PadicSections
