import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelZeroBound

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def levelOrbitSum (γ : padicInertiaSubgroup p) (m : ℕ) (x : ℂ_[p]) : ℂ_[p] :=
  ∑ k ∈ Finset.range p, ((γ ^ p ^ m) ^ k) • x

def iteratedLevelTrace (γ : padicInertiaSubgroup p) : ℕ → ℂ_[p] → ℂ_[p]
  | 0, x => x
  | m + 1, x => iteratedLevelTrace γ m (levelOrbitSum γ m x)

theorem levelOrbitSum_sub (γ : padicInertiaSubgroup p) (m : ℕ) (x y : ℂ_[p]) :
    levelOrbitSum γ m (x - y) = levelOrbitSum γ m x - levelOrbitSum γ m y := by
  simp only [levelOrbitSum, inertia_smul_sub_padicComplex, Finset.sum_sub_distrib]

theorem iteratedLevelTrace_sub (γ : padicInertiaSubgroup p) (m : ℕ) (x y : ℂ_[p]) :
    iteratedLevelTrace γ m (x - y) = iteratedLevelTrace γ m x - iteratedLevelTrace γ m y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp only [iteratedLevelTrace, levelOrbitSum_sub, ih]

theorem levelOrbitSum_smul (γ : padicInertiaSubgroup p) (m : ℕ) (z : ℂ_[p]) :
    levelOrbitSum γ m (γ • z) = γ • levelOrbitSum γ m z := by
  simp only [levelOrbitSum, inertia_smul_sum_padicComplex]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inertia_mul_smul_padicComplex, ← inertia_mul_smul_padicComplex, (((Commute.refl γ).pow_left _).pow_left _).eq]

theorem smul_levelOrbitSum_sub (γ : padicInertiaSubgroup p) (m : ℕ) (z : ℂ_[p]) :
    (γ ^ p ^ m) • levelOrbitSum γ m z - levelOrbitSum γ m z = (γ ^ p ^ (m + 1)) • z - z := by
  simp only [levelOrbitSum, inertia_smul_sum_padicComplex]
  have h : ∀ k, (γ ^ p ^ m) • ((γ ^ p ^ m) ^ k) • z = ((γ ^ p ^ m) ^ (k + 1)) • z := fun k => by
    rw [← inertia_mul_smul_padicComplex, ← pow_succ']
  simp only [h]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ((γ ^ p ^ m) ^ k) • z), pow_zero,
    inertia_one_smul_padicComplex, ← pow_mul, ← pow_succ]

theorem iteratedLevelTrace_smul_sub (γ : padicInertiaSubgroup p) (m : ℕ) (z : ℂ_[p]) :
    iteratedLevelTrace γ m (γ • z) - iteratedLevelTrace γ m z = (γ ^ p ^ m) • z - z := by
  induction m generalizing z with
  | zero => simp only [iteratedLevelTrace, pow_zero, pow_one]
  | succ m ih => rw [iteratedLevelTrace, iteratedLevelTrace, levelOrbitSum_smul, ih, smul_levelOrbitSum_sub]

theorem iteratedLevelTrace_nat (γ : padicInertiaSubgroup p) (m n : ℕ) :
    iteratedLevelTrace γ m (n : ℂ_[p]) = (n : ℂ_[p]) * (p : ℂ_[p]) ^ m := by
  induction m generalizing n with
  | zero => simp [iteratedLevelTrace]
  | succ m ih =>
    have hN : levelOrbitSum γ m (n : ℂ_[p]) = ((p * n : ℕ) : ℂ_[p]) := by
      simp only [levelOrbitSum, inertia_smul_natCast_padicComplex, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast; ring
    rw [iteratedLevelTrace, hN, ih]
    push_cast; ring

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
