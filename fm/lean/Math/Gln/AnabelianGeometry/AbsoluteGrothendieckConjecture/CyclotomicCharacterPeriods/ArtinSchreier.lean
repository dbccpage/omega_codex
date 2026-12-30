import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.AdditiveEquations

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_artinSchreier_approx_solution (A B : TiltIntegers p) :
    ∃ x : TiltIntegers p, ‖untiltHom p (x ^ p - A * x - B)‖ ≤ ‖(p : ℂ_[p])‖ := by
  let P : ℂ_[p][X] := X ^ p - (C (untiltHom p A) * X + C (untiltHom p B))
  have hdeg : P.degree ≠ 0 := by
    have h1 : (C (untiltHom p A) * X + C (untiltHom p B)).degree < (X ^ p : ℂ_[p][X]).degree := by
      rw [degree_X_pow]
      exact degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt)
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_root P hdeg
  have hZ' : Z ^ p = untiltHom p A * Z + untiltHom p B := by
    have h0 := hZ.eq_zero
    simp only [P, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h0
    exact sub_eq_zero.mp h0
  have hZ1 : ‖Z‖ ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have h1 : ‖Z‖ ^ p ≤ ‖Z‖ := by
      rw [← norm_pow, hZ']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (untiltHom_le A)
      · exact (untiltHom_le B).trans hc.le
    have h2 : ‖Z‖ ^ 1 < ‖Z‖ ^ p := pow_lt_pow_right₀ hc hp.out.one_lt
    rw [pow_one] at h2
    linarith
  obtain ⟨x, hx⟩ := exists_untiltHom_eq_of_norm_le_one Z hZ1
  refine ⟨x, ?_⟩
  set d := x ^ p - A * x - B with hd
  have hmid : untiltHom p (d + (A * x + B)) = untiltHom p (A * x) + untiltHom p B := by
    have : d + (A * x + B) = x ^ p := by rw [hd]; ring
    rw [this, map_pow, hx, hZ', map_mul, hx]
  have E1 := untiltHom_add_sub d (A * x + B)
  have E2 := untiltHom_add_sub (A * x) B
  have key : untiltHom p d = -((untiltHom p (d + (A * x + B)) - untiltHom p d - untiltHom p (A * x + B))
      + (untiltHom p (A * x + B) - untiltHom p (A * x) - untiltHom p B)) := by
    linear_combination hmid
  rw [key, norm_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le E1 E2)

theorem exists_artinSchreier_solution (α b : TiltIntegers p) (hα : α ≠ 0) :
    ∃ x : TiltIntegers p, x ^ p - α ^ (p - 1) * x = b := by
  have hp2 := hp.out.two_le
  have hpp : α ^ (p - 1) * α = α ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have hn : 0 < ‖untiltHom p α‖ ^ p := pow_pos (norm_pos_iff.mpr (untiltHom_ne_zero hα)) _
  obtain ⟨N, hN⟩ := exists_norm_prime_pow_prime_pow_lt p _ hn
  obtain ⟨A, hA⟩ := (iterateFrobeniusEquiv (TiltIntegers p) p N).surjective (α ^ (p - 1))
  obtain ⟨B, hB⟩ := (iterateFrobeniusEquiv (TiltIntegers p) p N).surjective b
  rw [iterateFrobeniusEquiv_def] at hA hB
  obtain ⟨y, hy⟩ := exists_artinSchreier_approx_solution A B
  set x := y ^ p ^ N with hx
  have hyx : (y ^ p) ^ p ^ N = x ^ p := by rw [hx, ← pow_mul, ← pow_mul, mul_comm]
  have he : (y ^ p - A * y - B) ^ p ^ N = x ^ p - α ^ (p - 1) * x - b := by
    rw [sub_pow_char_pow, sub_pow_char_pow, mul_pow, hA, hB, hyx]
  set e := x ^ p - α ^ (p - 1) * x - b with he'
  have hen : ‖untiltHom p e‖ < ‖untiltHom p (α ^ p)‖ := by
    rw [← he, map_pow, norm_pow, map_pow, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hy _) hN
  obtain ⟨c, hc⟩ := preTilt_dvd_of_norm_untilt_le₂ (K := ℂ_[p]) (pow_ne_zero p hα) hen.le
  have hc1 : ‖untiltHom p c‖ < 1 := by
    have h3 : untiltHom p e = untiltHom p (α ^ p) * untiltHom p c := by rw [← map_mul, ← hc]
    rw [h3, norm_mul] at hen
    have hpos : 0 < ‖untiltHom p (α ^ p)‖ := by rw [map_pow, norm_pow]; exact hn
    by_contra hh
    rw [not_lt] at hh
    have := mul_le_mul_of_nonneg_left hh hpos.le
    linarith
  have hu : ‖untiltHom p (c ^ (p - 1))‖ < 1 := by
    rw [map_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hc1 (by omega)
  obtain ⟨s, hs⟩ := exists_sub_mul_pow_eq_of_norm_untilt_lt_one (c ^ (p - 1)) 1 hu
  have hcp : c ^ (p - 1) * c = c ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  refine ⟨x + α * (c * s), ?_⟩
  rw [add_pow_char, mul_pow, mul_pow]
  linear_combination hc - c * s * hpp - α ^ p * s ^ p * hcp - α ^ p * c * hs

variable (p)

theorem artinSchreierTiltEquations_holds : artinSchreierTiltEquations p :=
  ⟨exists_sub_mul_pow_eq_of_norm_untilt_lt_one, exists_artinSchreier_solution, exists_eq_natCast_mul_of_pow_eq_pow_mul, exists_untilt_pow_pred_eq⟩

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
