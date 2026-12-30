import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.CharacterLemmas
import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Fld} [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb}
  {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)} {F : V n → ℂ}

theorem ex_two_mul_rat_eq_one_iff (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def ratSymplecticForm (n : Type) [Fintype n] : RationalVectorPair n →ₗ[ℚ] RationalVectorPair n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ sy (fun _ _ _ => by simp [sy]; ring) (fun _ _ _ => by simp [sy]; ring)
    (fun _ _ _ => by simp [sy]; ring) (fun _ _ _ => by simp [sy]; ring)

omit [DecidableEq n] in
theorem sy_eq_ratSymplecticForm (a b : RationalVectorPair n) : sy a b = ratSymplecticForm n a b := rfl

theorem mem_lattice_of_sy_integral {a : RationalVectorPair n} (h : ∀ b ∈ IntegralVectors₂ n, ∃ z : ℤ, sy a b = z) : a ∈ IntegralVectors₂ n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine CharacterLemmas.mem.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [sy] using h (0, Pi.single i 1) (CharacterLemmas.mem.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (CharacterLemmas.mem.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [sy, neg_eq_iff_eq_neg] using hz⟩

end ConjugateThetaModels
