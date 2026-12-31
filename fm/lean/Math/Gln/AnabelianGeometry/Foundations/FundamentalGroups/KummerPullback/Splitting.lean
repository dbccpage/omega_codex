import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence

noncomputable section

namespace PadicSections
namespace G

def HasUniformKummerMatch (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) : Prop :=
  ∃ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p) ∧
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x') ∧
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, b c ∉ HE.kSet (K := K') p ∧
      ∀ g ∈ HE.barPart (K := K') p ⊤, g (b c) = b c ∧
        ∀ n : ℕ, 0 < n → ¬ p ∣ n →
          ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K'),
            w ^ n = HE.ratFuncVariableInClosure - c → w' ^ n = b c → j (th g w / w) = g w' / w'

def UniformKummerMatch : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) → HasUniformKummerMatch p th

def KummerMatchLinearForm : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) → HasUniformKummerMatch p th →
    KummerClassesPullBack p (⊤ : Subgroup (HE.GK K')) (th.comp (⊤ : Subgroup (HE.GK K')).subtype)

theorem linear_kummer_match_of_uniform (h7 : UniformKummerMatch) (h8 : KummerMatchLinearForm) : KummerPullBackOfExponentOne := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha
  exact h8 hC hN hH h0 p l hl hpl F K' hK th a hin ha (h7 hC hN hH h0 p l hl hpl F K' hK th a hin ha)

end G
end PadicSections
