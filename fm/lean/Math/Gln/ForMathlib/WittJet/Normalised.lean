import Gln.ForMathlib.WittJet.Hasse
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) (K : Type*) [CommRing K] (dep : ι → ℕ)

def baseWeight (ω : ι → ℝ) : ι → ℝ := fun l => ω l / p ^ (dep l - 1)

variable {dep} in
abbrev normalizedWeight : WittIndex dep → ℝ := coordWeight p dep (baseWeight p dep 1)

abbrev normalizedWeightLE (ω : ι → ℝ) (c : ℝ) : Submodule K (JetRing K dep) :=
  weightLE K (coordWeight p dep (baseWeight p dep ω)) c

theorem weight_normalizedWeight {n : ℕ} (a : WittIndex (fun _ : ι => n) →₀ ℕ) :
    a.weight (normalizedWeight p) = monomialWeight p a / p ^ (n - 1) :=
  (coordWeight_const (1 / p ^ (n - 1) : ℝ) a).trans (by ring)

theorem natCast_coordWeight_one (a : WittIndex dep →₀ ℕ) :
    (Finsupp.weight (coordWeight p dep (1 : ι → ℕ)) a : ℕ) =
      Finsupp.weight (coordWeight p dep (1 : ι → ℝ)) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, coordWeight]

theorem normalizedWeightLE_one_eq_totalWeightLE [NeZero p] (n k : ℕ) :
    normalizedWeightLE p K (fun _ : ι => n) 1 k = totalWeightLE p K _ (k * p ^ (n - 1)) := by
  ext F
  have pos : (0 : ℝ) < p ^ (n - 1) := mod_cast Nat.pos_of_neZero _
  simp_rw [mem_weightLE, weight_normalizedWeight, div_le_iff₀ pos]
  norm_cast

variable {p K dep} {ω ω' : ι → ℝ} {c c' : ℝ}

theorem baseWeight_nonneg (h : 0 ≤ ω) : 0 ≤ baseWeight p dep ω :=
  fun l => div_nonneg (h l) (by positivity)

theorem normalizedWeightLE_le_normalizedWeightLE_mul {d : ℝ} (hd : 0 ≤ d)
    (le : ∀ l, ω l ≤ d * ω' l) :
    normalizedWeightLE p K dep ω' c ≤ normalizedWeightLE p K dep ω (d * c) :=
  weightLE_le_weightLE_map (.mulLeft d) (monotone_mul_left_of_nonneg hd) fun v ↦ by
    grw [coordWeight, baseWeight, le]
    simp [coordWeight, baseWeight, mul_div_assoc, mul_left_comm]

theorem normalizedWeightLE_mono (hω : ω ≤ ω') (hc : c ≤ c') :
    normalizedWeightLE p K dep ω' c ≤ normalizedWeightLE p K dep ω c' :=
  (normalizedWeightLE_le_normalizedWeightLE_mul zero_le_one
    (by simpa using! hω)).trans (weightLE_mono (by simpa))

theorem pow_prime_pow_mem_of_mem_coordWeight [NeZero p] {S : Type*} [CommRing S] [Algebra K S]
    {𝒜 : ℝ → Submodule K S} [SetLike.GradedMonoid 𝒜] {y : S} {n j : ℕ} (hj : j < n)
    (hy : y ∈ 𝒜 (p ^ j • (c / p ^ (n - 1)))) :
    y ^ p ^ (n - 1 - j) ∈ 𝒜 c := by
  have power := SetLike.pow_mem_graded (p ^ (n - 1 - j)) hy
  rw [smul_smul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)] at power
  simpa [mul_div_cancel₀, NeZero.ne p] using power

end WittJet
