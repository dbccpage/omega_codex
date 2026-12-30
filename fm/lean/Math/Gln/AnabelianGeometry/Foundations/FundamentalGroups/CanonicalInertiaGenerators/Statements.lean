import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.HypothesisReduction

noncomputable section

open Pointwise

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def Fr0InL : Prop :=
  ∀ (K : Type) [Field K] (u : ValuationSubring (HE.Cl K)) (g g' : HE.GK K),
    HE.FrobAt g u → HE.FrobAt g' u → HE.InertAt (g'⁻¹ * g) u

def Fr0GalL : Prop :=
  ∀ (k : Type) [Field k] (l n Q : ℕ) (a : Fin n → Option k) (ph1 ph2 : MarkedLineTower l a ≃+* MarkedLineTower l a),
    FixesLineCoordinate l a ph1 → FixesLineCoordinate l a ph2 → ActsAsPowOnConstants l a Q ph1 → ActsAsPowOnConstants l a Q ph2 → ∃ d : MarkedLineGaloisGroup l a, ∀ x, ph1 x = ph2 (d x)

def FrobeniusConjPreservesDeckGroup : Prop :=
  ∀ (k : Type) [Field k] (l n Q : ℕ) (a : Fin n → Option k), IsAlgClosed k → 1 ≤ Q →
    ∀ ph : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a ph → ActsAsPowOnConstants l a Q ph → ∀ s : MarkedLineGaloisGroup l a, ∃ s2 : MarkedLineGaloisGroup l a, twIsConj ph s s2

def TowerTransportAlongConstants : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a a' : Fin n → Option k) (σ : k ≃+* k), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → PtNorm a → (∀ i, a' i = Option.map σ (a i)) →
    ∃ (Th : MarkedLineTower l a ≃+* MarkedLineTower l a') (θ : MarkedLineGaloisGroup l a ≃ₜ* MarkedLineGaloisGroup l a'), Th (tM l a) = tM l a' ∧
      (∀ c, Th (cM l a c) = cM l a' (σ c)) ∧ (∀ (s : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a'), θ s x = Th (s (Th.symm x))) ∧
      ∀ (i : Fin n) (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)), GenusZeroSpecialisation.Over l a (a i) W →
        ∃ W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a'), GenusZeroSpecialisation.Over l a' (a' i) W' ∧
          (twStab W).map θ.toMulEquiv.toMonoidHom = twStab W' ∧
          ∀ (b : ℕ) (z : k) (si : MarkedLineGaloisGroup l a), FrattiniFrame.IsCanonicalGeneratorAtLevel l b z W si → FrattiniFrame.IsCanonicalGeneratorAtLevel l b (σ z) W' (θ si)

def PlacesOverPointConjugate : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k) (x : Option k), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → PtNorm a → ∀ W W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a), GenusZeroSpecialisation.Over l a x W → GenusZeroSpecialisation.Over l a x W' →
    ∃ d : MarkedLineGaloisGroup l a, twStab W' = MulAut.conj d • twStab W ∧
      ∀ (b : ℕ) (z : k) (si : MarkedLineGaloisGroup l a), FrattiniFrame.IsCanonicalGeneratorAtLevel l b z W si → FrattiniFrame.IsCanonicalGeneratorAtLevel l b z W' (d * si * d⁻¹)

def CanonicalGeneratorUnique : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    PtNorm a → ∀ (z : ℕ → k) (i : Fin n) (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)), GenusZeroSpecialisation.Over l a (a i) W →
    ∀ si si' : MarkedLineGaloisGroup l a, (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W si) → (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W si') → si = si'

def CanonicalGeneratorPowConj : Prop :=
  ∀ (k : Type) [Field k] (l n Q : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
    PtNorm a → 1 ≤ Q → ∀ ph : MarkedLineTower l a ≃+* MarkedLineTower l a, FixesLineCoordinate l a ph → ActsAsPowOnConstants l a Q ph →
    ∀ (z : ℕ → k) (x : Option k) (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)), GenusZeroSpecialisation.Over l a x W →
    ∀ si si2 : MarkedLineGaloisGroup l a, (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m) W si) → twIsConj ph si si2 →
      (∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m ^ Q) W (si ^ Q)) ∧
      ∃ W2 : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a), GenusZeroSpecialisation.Over l a (Option.map (fun c => c ^ Q) x) W2 ∧
        ∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (z m ^ Q) W2 si2

end G
end PadicSections
