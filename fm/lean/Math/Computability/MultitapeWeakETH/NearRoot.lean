import computability.multitape_weak_eth.Exponent
import computability.multitape_weak_eth.Main
import computability.near_square_root.Main

/-! # Optimal logarithmic exponent for exact integer multiplication -/

namespace OAI.Computability.MultitapeWeakETH

/-- Under Weak ETH, the infimum of the achievable logarithmic exponents for
exact multiplication on a deterministic multitape machine is one half. -/
theorem optimal_exponent_of_weakETH (weak : WeakETH) :
    IsGLB {r | Achievable r} (1 / 2 : ℝ) :=
  optimal_exponent (main_of_weakETH weak) NearSquareRoot.uniformMultiplication

end OAI.Computability.MultitapeWeakETH
