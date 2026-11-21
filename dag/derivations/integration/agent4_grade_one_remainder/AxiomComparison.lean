import Init
namespace AgentFourComparison
theorem generic (n : Nat) : (n == n) = true := beq_self_eq_true n
theorem direct (n : Nat) : (n == n) = true := decide_eq_true (rfl : n = n)
#print axioms generic
#print axioms direct
end AgentFourComparison
