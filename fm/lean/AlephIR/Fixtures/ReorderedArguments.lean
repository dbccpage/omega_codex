-- Adversarial: reordered arguments. Same type skeleton, same head symbols,
-- different meaning. Type-bucket join proposes the pair; body comparison
-- and the separating instance must refuse promotion.
namespace Adv.ReorderedArguments

def subAB (a b : Nat) : Nat := a - b

def subBA (a b : Nat) : Nat := b - a

theorem separated : subAB 5 3 ≠ subBA 5 3 := by decide

theorem defs_not_equal : subAB ≠ subBA := by
  intro h
  exact separated (by rw [h])

end Adv.ReorderedArguments
