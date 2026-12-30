import Gln.GaussianModel.Cohomology.Motive.PrimitiveProjectors
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive

variable {k R : Type} [Field k] [Infinite k] [OpField R] [Algebra k R] [IsHard (lin R)] {X : Variety k} [X.Projective] [X.IsSmooth]
  {d n : ℕ} {g : X.G} {x : ClassSpace X R}

theorem Motive.primitive_odd (hd : X.PureDim d) (hg : X.Ample g) (z : logLine g * x = 0) (o : Odd d) : x ⬝ x = 0 := by
  have := primitive_nonneg (x := x ⊠ x) (two_mul d ▸ hd.prod hd) (hg.prod hg) (by simp [logLine_prod, add_mul, z])
  simpa [o.neg_one_pow, ← sq] using this

theorem hodge_riemann (hd : X.PureDim d) (hg : X.Ample g) (z : logLine g ^ (n + 1) * x = 0) :
    (Odd (d - n : ℤ) → x ⬝ (logLine g ^ n * x) = 0) ∧ ∀ m : ℤ, d - n = 2 * m → 0 ≤ (-1) ^ m * x ⬝ (logLine g ^ n * x) := by
  obtain ⟨y, a, b⟩ := singlet (a := pull (X.fst (space k (Fin (n + 1)))) (logLine g)) (b := pull (X.snd _) (logLine (1 : ℤ))) (x := pull (X.fst _) x)
    (n := n) (by rw [← pull_pow, ← pull_mul, z, map_zero]) (by rw [← pull_pow, space_pow, map_zero])
  replace a : logLine (X := X.prod (space k _)) (g, (1 : ℤ)) * y = 0 := by rw [logLine_prod (Y := space k _) g (1 : ℤ)]; simpa [cross_eq_mul] using a
  replace b : y ⬝ y = (n + 1) * ((-1) ^ n * x ⬝ (logLine g ^ n * x)) := by
    simp only [← pull_pow, ← pull_mul, ← cross_eq_mul] at b
    rw [dot_def, b, map_zsmul, chi_box, space_chi, dot_def]; simp; ring
  have dim := hd.prod (pureDim_space_fin k n)
  have ample := hg.prod (ordinary_space k (Fin (n + 1))).polarises.ample
  refine ⟨fun o => ?_, fun m e => ?_⟩
  · simpa [b, Nat.cast_add_one_ne_zero] using primitive_odd dim ample a (by grind)
  · obtain ⟨l, h⟩ : ∃ l : ℕ, m = l - n := ⟨(m + n).toNat, by omega⟩
    have := primitive_nonneg (m := l) (by convert dim; omega) ample a
    rw [b, mul_left_comm, mul_nonneg_iff_of_pos_left (by positivity)] at this
    simpa [h, zpow_sub₀, div_eq_mul_inv, ← inv_pow, mul_assoc] using this

end GaussianCohomology
