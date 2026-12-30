import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.Splitting

noncomputable section

namespace PadicSections
namespace G

def IsKummerMatchAt (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl K') (c : HE.Cl (RatFunc (ZMod p))) : Prop :=
  Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p) ∧
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x') ∧
    b ∉ HE.kSet (K := K') p ∧
      ∀ g ∈ HE.barPart (K := K') p ⊤, g b = b ∧
        ∀ n : ℕ, 0 < n → ¬ p ∣ n →
          ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K'),
            w ^ n = HE.ratFuncVariableInClosure - c → w' ^ n = b → j (th g w / w) = g w' / w'

def KummerMatchAtEachConstant : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ j b, IsKummerMatchAt p th j b c

def ConstantMapsAgree : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∃ j b, IsKummerMatchAt p th j b c) →
    HasUniformKummerMatch p th

def HasLinearKummerMatch (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) : Prop :=
  ∃ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) ∧
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      b c + j c = b c' + j c'

def KummerMatchScaling : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) → HasUniformKummerMatch p th →
    HasLinearKummerMatch p th

end G
end PadicSections
