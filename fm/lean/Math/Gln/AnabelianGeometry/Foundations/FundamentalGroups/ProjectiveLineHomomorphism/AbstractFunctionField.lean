import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

def ActsOnConstantsWithDegree (p : ℕ) {E : Type} [Field E] (g : HE.GK E) (a : ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, ∀ c ∈ HE.kSet (K := E) p, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ (a.1 n).val)

structure IsGaloisHomToRatFuncDatum (p l : ℕ) [Fact p.Prime] (K' : Type) [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger) : Prop where
  cont : Continuous th
  ker : ∀ g, (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c) ↔
    (∀ c ∈ HE.kSet (K := K') p, g c = c)
  deg : ∀ g e, ActsOnConstantsWithDegree p (th g) e → ActsOnConstantsWithDegree p g (ProfiniteInteger.mul a e)
  degree_modEq : ∀ g e e', ActsOnConstantsWithDegree p (th g) e → ActsOnConstantsWithDegree p g e' → ∀ b : ℕ, 1 ≤ b → ∀ n : ℕ+,
    (n : ℕ) = orderOf (p : ZMod (l ^ b)) → e.1 n = e'.1 n
  hits : {v : ValuationSubring (RatFunc (ZMod p)) | ∃ (s : ValuationSubring (HE.Cl K'))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), s ≠ ⊤ ∧ HE.below W = v ∧
    ∃ ta, HE.InertAt ta s ∧ HE.IsProLElement l ta ∧ th ta ≠ 1 ∧ HE.InertAt (th ta) W}.Infinite

def KummerClassesPullBack (p : ℕ) [Fact p.Prime] {K' : Type} [Field K'] (H : Subgroup (HE.GK K'))
    (th : H →* HE.GK (RatFunc (ZMod p))) : Prop :=
  ∃ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (y : HE.Cl K'),
    Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p) ∧
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x') ∧
    y ∉ HE.kSet (K := K') p ∧
    ∀ g : H, (g : HE.GK K') ∈ HE.barPart (K := K') p ⊤ →
      (g : HE.GK K') y = y ∧
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ n : ℕ, 0 < n → ¬ p ∣ n →
        ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K'),
          w ^ n = HE.ratFuncVariableInClosure - c → w' ^ n = y - j c →
          j (th g w / w) = (g : HE.GK K') w' / w'

def GaloisHomToRatFuncRigidity : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
    (∀ n : ℕ+, a.1 n = 1) ∧ KummerClassesPullBack p (⊤ : Subgroup (HE.GK K')) (th.comp (⊤ : Subgroup (HE.GK K')).subtype)

def GraphMemOfExponentOne : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (MD : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum MD → ∀ (th : G' →* G) (a : ProfiniteInteger), IsDegreeScaledSection MD th a →
    (∀ n : ℕ+, a.1 n = 1) → ∀ g, (g, th g) ∈ MD.CC

end G
end PadicSections
