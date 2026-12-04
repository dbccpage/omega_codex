import MUBFullBridge.CompactCover
/-! Conversion of the four upward integer roundings used in matrix transport.
Every denominator is the producer's fixed scale. -/
namespace MUBFullBridge.CompactCover
noncomputable section

/-- Convert a fixed-point numerator into the real quantity it represents. -/
def scalar (n : Nat) : ℝ := n / (scale : ℝ)

private theorem ceil_upper {a b c : Nat} (h : ceilIs a b c = true) : (a:ℝ) ≤ (b:ℝ)*c := by
  simp only [ceilIs, decide_eq_true_eq] at h
  exact_mod_cast h.2.1

/-- The four estimates at the output of the two kernel corrections, including
all rounding constants. For the coordinate norm estimate the comparison class
is the unit physical representatives in the corrected kernels. The cost is
the Euclidean norm of the twelve coordinates. -/
theorem Row.transport_bounds (r : Row) (hr : r.valid = true) :
    6 * scalar r.eW * (2*(1+scalar r.gW)+scalar r.eW) +
      (39*(1+scalar r.gW)^2+17)/100000000000000 ≤ scalar r.dH ∧
    1/(scalar r.sW^2*scalar r.sV) ≤ scalar r.z ∧
    3*(scalar r.eW*(2*(1+scalar r.gW)+scalar r.eW)*(1+scalar r.gV+scalar r.eV)
      + (1+scalar r.gW)^2*scalar r.eV) + 5/(2*100000000000000) ≤ scalar r.dT ∧
    (7/2:ℝ)*scalar r.eV*(2*(1+scalar r.gV)+scalar r.eV)+53/100000000000000 ≤ scalar r.dQ := by
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨_, _, _, _, _, _, _, _, hW, _, _, _, _, hV, _, _, hH, hZ, hT, hQ, _⟩ := hr
  have a := ceil_upper hH
  have b := ceil_upper hZ
  have c := ceil_upper hT
  have d := ceil_upper hQ
  have hsW : 0 < (r.sW:ℝ) := by exact_mod_cast hW
  have hsV : 0 < (r.sV:ℝ) := by exact_mod_cast hV
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, scale] at a b c d
  simp only [scalar, scale, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [a]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [b]
  · linarith only [c]
  · linarith only [d]
#print axioms Row.transport_bounds
end
end MUBFullBridge.CompactCover
