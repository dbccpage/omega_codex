import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.AbstractFunctionField

noncomputable section

namespace PadicSections
namespace G

variable (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']

def IsInertialPair (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (r : ℕ) (s : ValuationSubring (HE.Cl K'))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) : Prop :=
  ∃ (ta ph : HE.GK K') (n : ℕ), HE.IsProLElement r ta ∧ HE.InertAt ta s ∧
    (∀ x, HE.InertAt x s → HE.IsProLElement r x → ∃ g, HE.InertAt g s ∧
      g * x * g⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K'))) ∧
    th ta ≠ 1 ∧ HE.InertAt (th ta) W ∧ HE.Fr p ph s n ∧ (∀ x, th ph x ∈ W ↔ x ∈ W)

def InertialPairOfNontrivialImage : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (ta : HE.GK K'),
    r.Prime → r ≠ p → s ≠ ⊤ → HE.IsProLElement r ta → HE.InertAt ta s →
    th ta ≠ 1 → ∃ W, IsInertialPair p th r s W ∧ HE.InertAt (th ta) W

def InertialPairUniqueUpToInertia : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (r r' : ℕ) s W W', r.Prime → r'.Prime → r ≠ p → r' ≠ p →
    IsInertialPair p th r s W → IsInertialPair p th r' s W' → ∃ g, HE.InertAt g s ∧ W' = HE.act (th g) W

def InertialPairEquivariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (r : ℕ) s W, IsInertialPair p th r s W → ∀ g, IsInertialPair p th r (HE.act g s) (HE.act (th g) W)

def InertiaImageInertialAtConjugate : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ (r r' : ℕ) s W, r.Prime → r'.Prime → r ≠ p → r' ≠ p →
    IsInertialPair p th r s W →
    ∀ si, HE.InertAt si s → HE.IsProLElement r' si → ∃ g, HE.InertAt g s ∧
      HE.InertAt (th si) (HE.act (th g) W)

def GaloisHomExponentEqOne : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → ∀ n : ℕ+, a.1 n = 1

def KummerPullBackOfExponentOne : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    KummerClassesPullBack p (⊤ : Subgroup (HE.GK K')) (th.comp (⊤ : Subgroup (HE.GK K')).subtype)

theorem galoisHomToRatFuncRigidity_of_exponent_of_pullBack (h6 : GaloisHomExponentEqOne) (h78 : KummerPullBackOfExponentOne) : GaloisHomToRatFuncRigidity := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin
  have ha := h6 hC hN hH h0 p l hl hpl F K' hK th a hin
  exact ⟨ha, h78 hC hN hH h0 p l hl hpl F K' hK th a hin ha⟩

end G
end PadicSections
