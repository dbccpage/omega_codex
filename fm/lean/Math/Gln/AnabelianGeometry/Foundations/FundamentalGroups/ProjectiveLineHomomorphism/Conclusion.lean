import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

def GraphDegreeKummerCompatible (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (D : HE.Datum K) (m : ℕ)
    (MD : ProfiniteCorrespondenceDatum (D.Km m).fixingSubgroup (HE.GK (RatFunc (ZMod p))))
    (th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p))) : Prop :=
  (∀ g, (g, th g) ∈ MD.CC) ∧ (∀ g, MD.deg (th g) = MD.deg' g) ∧
  ∃ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K) (y : HE.Cl K),
    Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K) p) ∧
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (x + x') = j x + j x' ∧ j (x * x') = j x * j x') ∧
    y ∉ HE.kSet (K := K) p ∧
    ∀ g : (D.Km m).fixingSubgroup, (g : HE.GK K) ∈ HE.barPart (K := K) p ⊤ →
      (g : HE.GK K) y = y ∧
      ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ n : ℕ, 0 < n → ¬ p ∣ n →
        ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K),
          w ^ n = HE.ratFuncVariableInClosure - c → w' ^ n = y - j c →
          j (th g w / w) = (g : HE.GK K) w' / w'

end G
end PadicSections
