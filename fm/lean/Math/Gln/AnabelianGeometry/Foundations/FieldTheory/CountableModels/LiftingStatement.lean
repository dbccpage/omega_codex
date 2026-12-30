import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.Statements

noncomputable section

namespace PadicSections
namespace G
namespace TypePersistsUnramified

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness CountableModels InverseLimitStatements UltralimitFunctionField

def CountableModelAscent : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (n : ℕ) (s t : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n) (ht : ∀ i, (t i).s = n)
    (D : GeneralUltralimitData F U fun i => (s i).i) (D' : GeneralUltralimitData F U fun i => (t i).i)
    (Md : Mod (UP U (kS F)) D.Sf D.As) (Md' : Mod (UP U (kS F)) D'.Sf D'.As)
    (S1 : Fin F.n → HPlace Md.k1 Md.L1) (P1 : Fin n → HPlace Md.k1 Md.L1) (ze1 : Md.k1)
    (S1' : Fin F.n → HPlace Md'.k1 Md'.L1) (P1' : Fin n → HPlace Md'.k1 Md'.L1) (ze1' : Md'.k1)
    (rh : towerGaloisGroup₂ (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F _) D.Sf D.pl) ≃*
      towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 F.l (Set.range S1))
    (rh' : towerGaloisGroup₂ (UP U (kS F)) D'.Sf D'.As F.l (Sst (GeneralLabelSequence F _) D'.Sf D'.pl) ≃*
      towerGaloisGroup₂ Md'.k1 Md'.L1 Md'.A1 F.l (Set.range S1'))
    (thK1 : Md.k1 ≃+* Md'.k1) (thL1 : Md.L1 ≃+* Md'.L1) (th1 : Md.A1 ≃+* Md'.A1),
    (∀ c, Md.e (S1 c) = D.pl (GeneralLabelSequence F _ c)) → (∀ a, Md.e (P1 a) = D.pl (PS F s hs a)) →
    (∀ c, Md'.e (S1' c) = D'.pl (GeneralLabelSequence F _ c)) → (∀ a, Md'.e (P1' a) = D'.pl (PS F t ht a)) →
    algebraMap Md.k1 _ ze1 = mk U (fun i => F.ze (s i).i) →
    algebraMap Md'.k1 _ ze1' = mk U (fun i => F.ze (t i).i) →
    IsModelRestriction F.l Md rh.toMonoidHom → IsModelRestriction F.l Md' rh'.toMonoidHom →
    TrH F.l S1 (D.nuL.comp rh.symm.toMonoidHom) ze1 P1 S1' (D'.nuL.comp rh'.symm.toMonoidHom) ze1'
      P1' thK1 thL1 th1 →
    GeneralUltralimitsIsomorphic F U s t

end TypePersistsUnramified
end G
end PadicSections
