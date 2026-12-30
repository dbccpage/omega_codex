import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions

noncomputable section

namespace PadicSections
namespace G

variable (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']

def ConstantFieldCompositum₂ : IntermediateField K' (HE.Cl K') :=
  IntermediateField.adjoin K' (HE.kSet (K := K') p)

def InertialPairPointsOver (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (w : ValuationSubring (HE.kz (F := ZMod p) p)) :
    Set (ValuationSubring (ConstantFieldCompositum₂ p (K' := K'))) :=
  {V | ∃ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    r.Prime ∧ r ≠ p ∧ IsInertialPair p th r s W ∧ s.comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom = V ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w}

def IsGeometricImageFixedExtension (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) : Prop :=
  HE.kz p ≤ L₁ ∧ 0 < (HE.kz p).relfinrank L₁ ∧ (∀ x ∈ L₁, IsSeparable (RatFunc (ZMod p)) x) ∧
    ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → ∀ x ∈ L₁, th g x = x

def UnpairedPointSubsingleton : Prop :=
  WeakChebotarevFunctionField →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ L₁, IsGeometricImageFixedExtension p th L₁ →
    {V : ValuationSubring L₁ | V ≠ ⊤ ∧ ¬ ∃ (s : ValuationSubring (HE.Cl K'))
      (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), IsInertialPair p th l s W ∧ W.comap L₁.val.toRingHom = V}.Subsingleton

def InertialPairFiberFinite : Prop :=
  LocalFieldExtensionStatement → UnramifiedRankTwoRepExists →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ w, (InertialPairPointsOver p th w).Finite

def UnramifiedDegreeLeFiberCardAddOne : Prop :=
  UnpairedPointSubsingleton → InertialPairFiberFinite → InertialPairUniqueUpToInertia → InertialPairEquivariant → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ L₁, IsGeometricImageFixedExtension p th L₁ → ∀ w : ValuationSubring (HE.kz (F := ZMod p) p),
    w ≠ ⊤ → (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))), W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
      ∀ g, HE.InertAt g W → ∀ x ∈ L₁, g x = x) →
    (HE.kz p).relfinrank L₁ ≤ (InertialPairPointsOver p th w).ncard + 1

def RatFuncUnpairedPointSubsingleton : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
    {V : ValuationSubring (HE.kz (F := ZMod p) p) | V ≠ ⊤ ∧ ¬ ∃ (s : ValuationSubring (HE.Cl K'))
      (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), IsInertialPair p th l s W ∧
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom = V}.Subsingleton

def UnitValuesAtInertialPairs : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ h : HE.Cl (RatFunc (ZMod p)), h ≠ 0 →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → th g h = h) →
    (∀ s W, IsInertialPair p th l s W → W.valuation h = 1) →
    (∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := K') p, g c = c) → ∀ (c : ℕ) (w : HE.Cl (RatFunc (ZMod p))),
      w ^ (l ^ c) = h → th g w = w) ∧
    ∀ s W s' W' (c c' : HE.Cl (RatFunc (ZMod p))), IsInertialPair p th l s W → IsInertialPair p th l s' W' →
      c ∈ HE.kSet (K := RatFunc (ZMod p)) p → c' ∈ HE.kSet (K := RatFunc (ZMod p)) p →
      W.valuation (h - c) < 1 → W'.valuation (h - c') < 1 → HE.COneLPart l c c'

end G
end PadicSections
