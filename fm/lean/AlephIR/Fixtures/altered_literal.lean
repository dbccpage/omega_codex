-- Adversarial: altered literal. Bodies differ in one nat literal (7 vs 8);
-- tree comparison must see it and no equality check may pass.
namespace Adv.AlteredLiteral

def seven : Nat := 7

def eight : Nat := 8

def cap7 (n : Nat) : Nat := min n 7

def cap8 (n : Nat) : Nat := min n 8

theorem seven_ne_eight : seven ≠ eight := by decide

theorem cap_separated : cap7 100 ≠ cap8 100 := by decide

end Adv.AlteredLiteral
