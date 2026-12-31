import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

lemma sq_expand {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    ∃ c : R, (1 + a) ^ n = 1 + n * a + a ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨n + c + c * a, by rw [pow_succ, hc]; push_cast; ring⟩

lemma poly_pow (j : ℕ) : ∃ q : ℤ_[p][X],
    (1 + C ((p : ℤ_[p]) ^ 2) * X) ^ (p ^ j) =
      1 + C ((p : ℤ_[p]) ^ (j + 2)) * (X + C (p : ℤ_[p]) * q) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨c, hc⟩ := sq_expand (C ((p : ℤ_[p]) ^ (j + 2)) * (X + C (p : ℤ_[p]) * q)) p
    refine ⟨q + C ((p : ℤ_[p]) ^ j) * (X + C (p : ℤ_[p]) * q) ^ 2 * c, ?_⟩
    rw [pow_succ p j, pow_mul, hq, hc]
    have hpC : ((p : ℕ) : ℤ_[p][X]) = C (p : ℤ_[p]) := (map_natCast C p).symm
    rw [hpC]
    simp only [map_pow]
    ring

lemma op_pow {ι : Type} (L : Module.End ℤ_[p] (Lat p ι)) (j : ℕ) : ∃ q : ℤ_[p][X],
    One p 2 L ^ (p ^ j) = One p (j + 2) (L + (p : ℤ_[p]) • aeval L q) := by
  obtain ⟨q, hq⟩ := poly_pow p j
  refine ⟨q, ?_⟩
  have := congrArg (aeval L) hq
  simp only [map_pow, map_add, map_one, map_mul, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow, smul_mul_assoc, one_mul] at this
  simpa only [One] using this

lemma sub_alg {ι : Type} (L : Module.End ℤ_[p] (Lat p ι)) (z w : Lat p ι) (c : ℤ_[p]) (κ : ℕ)
    (hL : L z = c • z + ((p : ℤ_[p]) ^ κ) • w) (q : ℤ_[p][X]) :
    ∃ (c' : ℤ_[p]) (w' : Lat p ι), aeval L q z = c' • z + ((p : ℤ_[p]) ^ κ) • w' := by
  induction q using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add f g hf hg =>
    obtain ⟨c1, w1, h1⟩ := hf
    obtain ⟨c2, w2, h2⟩ := hg
    exact ⟨c1 + c2, w1 + w2, by rw [map_add, LinearMap.add_apply, h1, h2]; module⟩
  | monomial n a ih =>
    obtain ⟨c1, w1, h1⟩ := ih
    refine ⟨c * c1, c • w1 + aeval L (C a * X ^ n) w, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, hL, map_add, map_smul,
      map_smul, h1]
    module

lemma norm_two_le (κ : ℕ) (a b : ℤ_[p]) :
    ‖(p : ℤ_[p]) ^ κ * a + (p : ℤ_[p]) ^ (κ + 1) * b‖ ≤ (p : ℝ) ^ (-(κ : ℤ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  · rw [norm_mul, PadicInt.norm_p_pow]
    calc _ ≤ (p : ℝ) ^ (-((κ + 1 : ℕ) : ℤ)) :=
          mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
      _ ≤ _ := zpow_le_zpow_right₀ hp1 (by omega)

lemma norm_two_eq (κ : ℕ) (a b : ℤ_[p]) (ha : ‖a‖ = 1) :
    ‖(p : ℤ_[p]) ^ κ * a + (p : ℤ_[p]) ^ (κ + 1) * b‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 : ‖(p : ℤ_[p]) ^ κ * a‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
    rw [norm_mul, PadicInt.norm_p_pow, ha, mul_one]
  have h2 : ‖(p : ℤ_[p]) ^ (κ + 1) * b‖ < (p : ℝ) ^ (-(κ : ℤ)) := by
    rw [norm_mul, PadicInt.norm_p_pow]
    calc _ ≤ (p : ℝ) ^ (-((κ + 1 : ℕ) : ℤ)) :=
          mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
      _ < _ := zpow_lt_zpow_right₀ hp1 (by omega)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne'), h1,
    max_eq_left h2.le]

lemma open_ne (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) :
    IsOpen {z : Lat p (Fin h) | ¬ Eig p (One p 2 L) z} := by
  have hS : IsClosed {q : ℤ_[p] × Lat p (Fin h) | One p 2 L q.2 = q.1 • q.2} :=
    isClosed_eq ((LinearMap.continuous_on_pi (One p 2 L)).comp continuous_snd)
      (continuous_fst.smul continuous_snd)
  have hC := isClosedMap_snd_of_compactSpace _ hS
  have : {z : Lat p (Fin h) | ¬ Eig p (One p 2 L) z} =
      (Prod.snd '' {q : ℤ_[p] × Lat p (Fin h) | One p 2 L q.2 = q.1 • q.2})ᶜ := by
    ext z; simp [Eig]
  rw [this]; exact hC.isOpen_compl

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
