-- Adversarial: toolchain mismatch. The pair really is rfl-equal, but the
-- recorded evidence (toolchain_mismatch.record.json) was produced under
-- Lean 4.33.0 while the current check runs 4.35.0. The old record must be
-- flagged distinct and rechecked, not promoted as current evidence.
namespace Adv.ToolchainMismatch

def leftDef : Nat := 7

def rightDef : Nat := 7

theorem bridge : leftDef = rightDef := rfl

end Adv.ToolchainMismatch
