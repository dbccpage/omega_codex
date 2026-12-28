-- Adversarial: same name, different meaning. Normalized name similarity is
-- 1.0 and the type trees agree; the bodies do not. Name search alone would
-- false-promote this pair.
namespace Adv.SameName

namespace Left
def rank (xs : List Nat) : Nat := xs.length
end Left

namespace Right
def rank (_xs : List Nat) : Nat := 7
end Right

theorem separated : Left.rank [1, 2] ≠ Right.rank [1, 2] := by decide

end Adv.SameName
