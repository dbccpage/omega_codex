import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.ThetaFrobeniusIterates

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem primitiveRoot_sub_one_pow_sub_ne_zero (hB : cyclotomicWittMapValues p k) (η₀ η : ℂ_[p]) (hη₀ : IsPrimitiveRoot η₀ (p ^ (k + 1)))
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) (j : ℕ) (hj : 1 ≤ j) :
    (η₀ - 1) ^ p ^ j - (η - 1) ≠ 0 := by
  obtain ⟨hne0, hlt1, heq⟩ := hB.pi_norm η₀ η hη₀ hη
  intro h
  have h2 : ‖η₀ - 1‖ ^ p ^ j < ‖η₀ - 1‖ ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hne0) hlt1
      (Nat.one_lt_pow (by omega) hp.out.one_lt)
  rw [pow_one, ← norm_pow, sub_eq_zero.mp h, heq] at h2
  exact lt_irrefl _ h2

theorem theta_solution_eq (hB : cyclotomicWittMapValues p k) (η₀ η : ℂ_[p]) (hη₀ : IsPrimitiveRoot η₀ (p ^ (k + 1)))
    (hη : IsPrimitiveRoot η (p ^ (k + 1))) (α : TiltIntegers p) (σ : padicInertiaSubgroup p) (v b : cyclotomicWittRing p k)
    (hα : untiltHom p α ^ (p - 1) = η₀ - 1) (hσ : σ • η₀ = η₀)
    (hv : cyclotomicWittAction p k σ (cyclotomicWittXi k α) = cyclotomicWittXi k α * v)
    (hw : 1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b =
      v * cyclotomicWittFrobenius p k (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b)) :
    cyclotomicWittTheta k η hη (1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b) = cyclotomicWittTheta k η hη v ∧
      (η ≠ η₀ → cyclotomicWittTheta k η hη v = 1) := by
  obtain ⟨hne0, hlt1, heq⟩ := hB.pi_norm η₀ η hη₀ hη
  have hF1 : ∀ j : ℕ, (η₀ - 1) ^ p ^ j - (η - 1) ≠ 0 →
      cyclotomicWittTheta k η hη (frobeniusIterate p k j v) = 1 := by
    intro j hc
    have h := congrArg (fun a => cyclotomicWittTheta k η hη (frobeniusIterate p k j a)) hv
    simp only [map_mul] at h
    rw [th_Fact hB η₀ η hη α hα σ hσ, th_Fxi hB η₀ η hη α hα] at h
    exact mul_left_cancel₀ hc (by rw [mul_one]; exact h.symm)
  refine ⟨?_, fun hne => hF1 0 (by
    rw [pow_zero, pow_one, sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr (Ne.symm hne))⟩
  set w := 1 + cyclotomicWittTeichmuller p k (α ^ (p - 1)) * b with hwdef
  have hrec : ∀ j : ℕ, frobeniusIterate p k j w = frobeniusIterate p k j v * frobeniusIterate p k (j + 1) w := by
    intro j
    have h := congrArg (frobeniusIterate p k j) hw
    rwa [map_mul, ← frobeniusIterate_succ] at h
  have hθ : ∀ j : ℕ, 1 ≤ j → cyclotomicWittTheta k η hη (frobeniusIterate p k j w) = cyclotomicWittTheta k η hη (frobeniusIterate p k 1 w) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih, hrec n, map_mul, hF1 n (primitiveRoot_sub_one_pow_sub_ne_zero hB η₀ η hη₀ hη n hn), one_mul]
  have hsmall : ∀ j : ℕ, ‖cyclotomicWittTheta k η hη (frobeniusIterate p k j w) - 1‖ ≤ ‖η₀ - 1‖ ^ p ^ j := by
    intro j
    rw [hwdef, map_add, map_one, map_mul, frobeniusIterate_teichmullerLift hB, map_add, map_one, map_mul, hB.theta_teichmuller₂,
      map_pow, map_pow, hα, add_sub_cancel_left, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hB.th_le η hη _)
  have hF1w : cyclotomicWittTheta k η hη (frobeniusIterate p k 1 w) = 1 := by
    by_contra hne
    have hpos : 0 < ‖cyclotomicWittTheta k η hη (frobeniusIterate p k 1 w) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hlt1
    have h1 := hsmall (n + 1)
    rw [hθ (n + 1) (by omega)] at h1
    have h3 : n + 1 < p ^ (n + 1) := Nat.lt_pow_self hp.out.one_lt
    have h2 : ‖η₀ - 1‖ ^ p ^ (n + 1) ≤ ‖η₀ - 1‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hlt1.le (by omega)
    linarith
  rw [hw, map_mul]
  show cyclotomicWittTheta k η hη v * cyclotomicWittTheta k η hη (frobeniusIterate p k 1 w) = _
  rw [hF1w, mul_one]

theorem thetaValuesOfSolutions_of_frobeniusEquationSolutions (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (hS : frobeniusEquationSolutions p k) : thetaValuesOfSolutions p k :=
  ⟨fun η₀ η hη₀ hη α y hα hy hr => theta_ne_zero_of_frobenius_eq_xi_mul hB hD hS η₀ η hη₀ hη α y hα hy hr,
    fun η₀ η hη₀ hη α σ v b hα hσ hv hw => theta_solution_eq hB η₀ η hη₀ hη α σ v b hα hσ hv hw⟩

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
