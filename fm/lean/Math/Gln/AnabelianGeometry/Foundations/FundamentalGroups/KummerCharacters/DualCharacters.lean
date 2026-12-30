import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Statement02
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def PadicDualCharacters : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) [Fact l.Prime] (a : Fin n → Option (HE.Cl K)),
    (l : HE.Cl K) ≠ 0 → 3 ≤ n → HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a,
    (∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (x i)).topologicalClosure = twStab W) →
    ∃ ch : {m : Fin n // m.1 ≠ 2} → (HR.MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l]),
      NrLE.IsDualCharacterFamily₂ l (fun m : {m : Fin n // m.1 ≠ 2} => x m.1) ch ∧
      ∀ (i : {m : Fin n // m.1 ≠ 2}) (σ τ : HR.MarkedLineGaloisGroup l a),
        (∀ (cc : ℕ) (y : HR.MarkedLineTower l a), y ^ (l ^ cc) = HR.tM l a - HR.cM l a ((a i.1).getD 0) →
          σ y = τ y) → ch i σ = ch i τ

end GenusZeroPrimeToP
end G
end PadicSections
