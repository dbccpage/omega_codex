import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs

noncomputable section

namespace PadicSections
namespace G
namespace FamilyLimitIsomorphism

open B FrattiniFrame UltralimitFunctionField

variable (F : Fam) (U : Ultrafilter ℕ) (ix : ℕ → F.I) {n0 : ℕ} (s : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n0)

abbrev kS : ℕ → Type := fun _ => F.k
abbrev GeneralFunctionFieldSequence : ℕ → Type := fun i => F.L (ix i)
abbrev GeneralClosureSequence : ℕ → Type := fun i => F.A (ix i)
abbrev GeneralLabelSequence : Fin F.n → ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i) := fun c i => F.S (ix i) c
abbrev PS : Fin n0 → ∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F (fun i => (s i).i) i) :=
  fun a i => (s i).P (Fin.cast (hs i).symm a)

structure GeneralUltralimitData where
  Sf : Type
  [fSf : Field Sf]
  [aSf : Algebra (UP U (kS F)) Sf]
  iota : Sf →ₐ[UP U (kS F)] UP U (GeneralFunctionFieldSequence F ix)
  pl : (∀ i, HPlace (kS F i) (GeneralFunctionFieldSequence F ix i)) → HPlace (UP U (kS F)) Sf
  As : Type
  [fAs : Field As]
  [aAs : Algebra Sf As]
  J : As →+* UP U (GeneralClosureSequence F ix)
  nuL : towerGaloisGroup₂ (UP U (kS F)) Sf As F.l (Sst (GeneralLabelSequence F ix) Sf pl) →* F.Q
  lay : FramedCurveLimitHypothesesGeneral (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b) (GeneralLabelSequence F ix)
    (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) Sf iota pl As
  lim : IsLimNu (m := F.m) (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) Sf iota pl As J nuL

attribute [instance] GeneralUltralimitData.fSf GeneralUltralimitData.aSf GeneralUltralimitData.fAs GeneralUltralimitData.aAs


variable {F U}

def CarriesPlace₄ {Sf Sf' As As' : Type} [Field Sf] [Field Sf'] [Field As] [Field As'] [Algebra Sf As]
    [Algebra Sf' As'] {K : Type} [Field K] [Algebra K Sf] [Algebra K Sf']
    (th : As ≃+* As') (V : HPlace K Sf) (V' : HPlace K Sf') : Prop :=
  ∀ (x : Sf) (x' : Sf'), th (algebraMap Sf As x) = algebraMap Sf' As' x' → (x ∈ V.1 ↔ x' ∈ V'.1)

variable (F U)

structure LimIso (t : ℕ → MarkedFamilyMember F) where
  n0 : ℕ
  hs : ∀ i, (s i).s = n0
  ht : ∀ i, (t i).s = n0
  D : GeneralUltralimitData F U fun i => (s i).i
  D' : GeneralUltralimitData F U fun i => (t i).i
  thK : UP U (kS F) ≃+* UP U (kS F)
  th : D.As ≃+* D'.As
  ovK : ∀ c : UP U (kS F), th (algebraMap D.Sf D.As (algebraMap _ D.Sf c)) =
    algebraMap D'.Sf D'.As (algebraMap _ D'.Sf (thK c))
  preservesFunctionField : ∀ x : D.As, x ∈ Set.range (algebraMap D.Sf D.As) ↔
    th x ∈ Set.range (algebraMap D'.Sf D'.As)
  carriesPlaceGeneralLabelSequence : ∀ c, CarriesPlace₄ th (D.pl (GeneralLabelSequence F (fun i => (s i).i) c)) (D'.pl (GeneralLabelSequence F (fun i => (t i).i) c))
  carriesMarkedPoints : ∀ a, CarriesPlace₄ th (D.pl (PS F s hs a)) (D'.pl (PS F t ht a))
  ze : thK (mk U fun i => F.ze (s i).i) = mk U fun i => F.ze (t i).i
  nu : ∃ q : F.Q, ∀ (g : towerGaloisGroup₂ (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F fun i => (s i).i) D.Sf D.pl))
    (g' : towerGaloisGroup₂ (UP U (kS F)) D'.Sf D'.As F.l (Sst (GeneralLabelSequence F fun i => (t i).i) D'.Sf D'.pl)),
    (∀ (y : twT (UP U (kS F)) D.Sf D.As F.l (Sst (GeneralLabelSequence F fun i => (s i).i) D.Sf D.pl))
      (y' : twT (UP U (kS F)) D'.Sf D'.As F.l (Sst (GeneralLabelSequence F fun i => (t i).i) D'.Sf D'.pl)),
      (y' : D'.As) = th (y : D.As) → ((g' y' : twT _ _ _ _ _) : D'.As) = th ((g y : twT _ _ _ _ _) : D.As)) →
    D'.nuL g' = q * D.nuL g * q⁻¹

def GeneralUltralimitsIsomorphic (t : ℕ → MarkedFamilyMember F) : Prop := Nonempty (LimIso F U s t)

end FamilyLimitIsomorphism
end G
end PadicSections
