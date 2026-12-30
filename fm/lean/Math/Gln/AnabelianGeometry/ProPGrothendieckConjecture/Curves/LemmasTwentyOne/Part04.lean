import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.N
open ProPGrothendieck.CurveTowers.U.V
def O2 : Prop := N.AV fun p _ _ _ _ v => ∀ (L : LimitField₂ p v) H J l x l' x' (C : ℕ), LimitFieldCondition H → Antitone J → (∀ s n, s ≤ n → (J s).toSubgroup.relIndex (H n).toSubgroup ≤ C * p ^ s) → SequenceCondition H l → SequenceCondition (H ⊓ J) x → L.Lc l l' → L.Lc x x' → l' ≠ 0 → ‖l'‖ < 1 → IsThinOver (AuxiliarySubfieldHull p {l'}) x'
def OfO : Prop := ConstantsAndShiftsAreRoots → RootsModuloP → O2
end ProPGrothendieck.CurveTowers.U.N
