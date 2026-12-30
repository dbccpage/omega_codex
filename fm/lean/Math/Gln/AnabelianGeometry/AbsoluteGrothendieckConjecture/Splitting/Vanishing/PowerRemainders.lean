import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def subOnePowRemainder (p : ℕ) [Fact p.Prime] (k j : ℕ) : Polynomial ℤ_[p] :=
  (Polynomial.X - 1) ^ j %ₘ (Polynomial.X ^ p ^ k - 1)

theorem monic_X_pow_prime_pow_sub_one (k : ℕ) : (Polynomial.X ^ p ^ k - 1 : Polynomial ℤ_[p]).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ_[p]) (pow_ne_zero k hp.out.ne_zero)

theorem natDegree_subOnePowRemainder_lt (k j : ℕ) : (subOnePowRemainder p k j).natDegree < p ^ k := by
  have h1 : (Polynomial.X ^ p ^ k - 1 : Polynomial ℤ_[p]).natDegree = p ^ k := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := p ^ k) (r := (1 : ℤ_[p]))
  have hne : (Polynomial.X ^ p ^ k - 1 : Polynomial ℤ_[p]) ≠ 1 := by
    intro h; rw [h] at h1; simp at h1; exact (pow_ne_zero k hp.out.ne_zero) h1.symm
  have := Polynomial.natDegree_modByMonic_lt ((Polynomial.X - 1 : Polynomial ℤ_[p]) ^ j) (monic_X_pow_prime_pow_sub_one k) hne
  rw [h1] at this; exact this

theorem eval_subOnePowRemainder (k j : ℕ) {ζ : ℂ_[p]} (hζ : ζ ^ p ^ k = 1) :
    ((subOnePowRemainder p k j).map (GaussFieldAbelConverse.zc p)).eval ζ = (ζ - 1) ^ j := by
  have h := Polynomial.modByMonic_add_div ((Polynomial.X - 1 : Polynomial ℤ_[p]) ^ j) (Polynomial.X ^ p ^ k - 1)
  have h2 := congrArg (fun q : Polynomial ℤ_[p] => (q.map (GaussFieldAbelConverse.zc p)).eval ζ) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, hζ, sub_self, zero_mul, add_zero] at h2
  exact h2

theorem sum_zmod_val_eq_sum_range₄ {n : ℕ} [NeZero n] (F : ℕ → ℂ_[p]) :
    ∑ y : ZMod n, F y.val = ∑ i ∈ Finset.range n, F i := by
  refine Finset.sum_bij (fun y _ => y.val) (fun y _ => Finset.mem_range.2 (ZMod.val_lt y))
    (fun a _ b _ h => ZMod.val_injective n h)
    (fun i hi => ⟨(i : ZMod n), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)⟩) (fun _ _ => rfl)

theorem sum_powerRemainder_of_pow_eq_one (k j : ℕ) {ζ : ℂ_[p]} (hζ : ζ ^ p ^ k = 1) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    ∑ y : ZMod (p ^ k), GaussFieldAbelConverse.zc p ((subOnePowRemainder p k j).coeff y.val) * ζ ^ y.val = (ζ - 1) ^ j := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  rw [sum_zmod_val_eq_sum_range₄ (fun i => GaussFieldAbelConverse.zc p ((subOnePowRemainder p k j).coeff i) * ζ ^ i), ← eval_subOnePowRemainder k j hζ,
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_map_le) (natDegree_subOnePowRemainder_lt k j))]
  simp [Polynomial.coeff_map]

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
