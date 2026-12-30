import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.DataEquivalence

noncomputable section

namespace PadicSections
namespace G
namespace GeneralFamilyTypeFiniteness

open FrattiniFrame LabelledGroupData GradedDefinability FrameLevelRelation FamilyLimitIsomorphism

def PrimeCharFamilyHypotheses (F : Fam) : Prop := FamHyp F ∧ F.p.Prime

abbrev fr (F : Fam) (U : Ultrafilter ℕ) : Frame := frame F (GeneralUltralimitsIsomorphic F U) U

def FiniteClassesAtLevelZero : Prop :=
  ∀ F : Fam, PrimeCharFamilyHypotheses F → ∀ j s : ℕ,
    FinClOn (fun o : MarkedFamilyMember F => o.s = s) fun o o' => Same (objectDatum F j o) (objectDatum F j o')

def PrimeCharFamilyLimitStatement : Prop :=
  ∀ F : Fam, PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ r j n (s t : ℕ → MarkedFamilyMember F), (∀ i, (s i).s = n) → (∀ i, (t i).s = n) → GeneralUltralimitsIsomorphic F U s t →
      ∀ᶠ i in (U : Filter ℕ), rel (fr F U) r j (s i) (t i)

def LargeSetsProperty : Prop :=
  ∀ F : Fam, PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ n, LargeExtensionBound.BigOn (GeneralUltralimitsIsomorphic F U) MarkedFamilyMember.s (Ext F) n

def AuxiliaryStatementSeventeen : Prop :=
  ∀ F : Fam, PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ n (s t : ℕ → MarkedFamilyMember F), (∀ i, (s i).s = n) → (∀ i, (t i).s = n) →
      (∀ i, rel (fr F U) i (F.m + i) (s i) (t i)) → GeneralUltralimitsIsomorphic F U s t

theorem block6 (h0 : FiniteClassesAtLevelZero) (hl : PrimeCharFamilyLimitStatement) (hb : LargeSetsProperty) (hf : AuxiliaryStatementSeventeen) (F : Fam) (hF : PrimeCharFamilyHypotheses F)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    (∀ r j, Equivalence (rel (fr F U) r j)) ∧
    (∀ r j s, FinClOn (fun o : MarkedFamilyMember F => o.s = s) (rel (fr F U) r j)) ∧
    (∀ r j n (c : MarkedFamilyMember F), DefinableOnSize U (GeneralUltralimitsIsomorphic F U) MarkedFamilyMember.s n {o | rel (fr F U) r j c o}) ∧
    (∀ r j n (c : MarkedFamilyMember F), ∃ B : ℕ, ∀ o : MarkedFamilyMember F, o.s = n →
      {x | Ext F o x ∧ rel (fr F U) r j c x}.encard ≤ B ∨
        {x | Ext F o x ∧ ¬ rel (fr F U) r j c x}.encard ≤ B) ∧
    (∀ n (A : Set (MarkedFamilyMember F)), DefinableOnSize U (GeneralUltralimitsIsomorphic F U) MarkedFamilyMember.s n A →
      ∃ r, ∀ o o' : MarkedFamilyMember F, o.s = n → o'.s = n → rel (fr F U) r (F.m + r) o o' →
        (o ∈ A ↔ o' ∈ A)) :=
  block (fr F U)
    { cof := hU
      extSz := frame_extSz F (GeneralUltralimitsIsomorphic F U) U
      same := fun j => SameDataEquivalence.same_equiv (objectDatum F j)
      fin0 := h0 F hF
      lim := hl F hF U hU
      big := hb F hF U hU
      bf := hf F hF U hU }

end GeneralFamilyTypeFiniteness
end G
end PadicSections
