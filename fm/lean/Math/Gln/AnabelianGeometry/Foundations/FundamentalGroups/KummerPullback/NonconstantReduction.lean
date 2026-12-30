import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.LinearFactorReduction

noncomputable section

namespace PadicSections
namespace G

def HasNonconstantKummerPowerMatchAt (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (c : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ (j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (N : ℕ) (f : HE.Cl K'), HE.ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∉ HE.kSet (K := K') p ∧ f ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧
    ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : HE.Cl (RatFunc (ZMod p)), w ^ n = HE.ratFuncVariableInClosure - c →
      ∀ w' : HE.Cl K', w' ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' (th g w / w) ^ N = g w' / w'

def NonconstantKummerPowerMatch : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, HasNonconstantKummerPowerMatchAt p th c

def NonconstantKummerRootExtraction : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, HasNonconstantKummerPowerMatchAt p th c →
      ∃ j b, IsKummerMatchAt p th j b c

theorem kummerMatchAtEachConstant_of_nonconstant (h1 : NonconstantKummerPowerMatch) (h2 : NonconstantKummerRootExtraction) : KummerMatchAtEachConstant := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha c hc
  exact h2 hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc
    (h1 hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc)

end G
end PadicSections
