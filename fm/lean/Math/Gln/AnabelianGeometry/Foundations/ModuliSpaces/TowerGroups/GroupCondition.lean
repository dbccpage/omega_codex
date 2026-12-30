import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.LevelQuotient

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
def GroupConditionFirstClause : Prop := ∀ p l g n : ℕ, p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (k L A : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) →
      Nat.card {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} =
        l ^ (((if n = 0 then 2 else 1 : ℤ) + (H.index : ℤ) * (2 * (g : ℤ) - 2 + n)).toNat)

end
end LabelledCurveModuli
end G
end PadicSections
