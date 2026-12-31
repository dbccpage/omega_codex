import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RootsOfUnityNorms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem rho_norm_root {n : ℕ} {η : ℂ_[p]} (h : η ^ n = 1) (hn : n ≠ 0) : ‖η‖ = 1 := by
  have h1 : ‖η‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h1

theorem rho_pow_sub_le {η : ℂ_[p]} (hη : ‖η‖ = 1) (c : ℕ) : ‖η ^ c - 1‖ ≤ ‖η - 1‖ := by
  have hs : η ^ c - 1 = (∑ j ∈ Finset.range c, η ^ j) * (η - 1) := (geom_sum_mul η c).symm
  rw [hs, norm_mul]
  have hle : ‖∑ j ∈ Finset.range c, η ^ j‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_pow, hη, one_pow]
  calc ‖∑ j ∈ Finset.range c, η ^ j‖ * ‖η - 1‖ ≤ 1 * ‖η - 1‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖η - 1‖ := one_mul _

theorem rho_prim_eq {n : ℕ} (hn : 0 < n) {η μ : ℂ_[p]} (hη : IsPrimitiveRoot η n)
    (hμ : IsPrimitiveRoot μ n) : ‖μ - 1‖ = ‖η - 1‖ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hη.pow_eq_one
  have h1 := rho_norm_root hη.pow_eq_one hn.ne'
  have h2 := rho_norm_root hμ.pow_eq_one hn.ne'
  apply le_antisymm
  · rw [← hi]; exact rho_pow_sub_le h1 i
  · rw [← hj]; exact rho_pow_sub_le h2 j

theorem rho_prim_pow (k : ℕ) {η : ℂ_[p]} (hη : IsPrimitiveRoot η (p ^ (k + 1))) :
    ‖η - 1‖ ^ ((p ^ (k + 1)).totient) = (p : ℝ)⁻¹ := by
  have hpos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos _
  have hc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hη
  have hev : Polynomial.eval 1 (Polynomial.cyclotomic (p ^ (k + 1)) ℂ_[p]) = (p : ℂ_[p]) :=
    Polynomial.eval_one_cyclotomic_prime_pow k
  rw [hc, Polynomial.eval_prod] at hev
  have hn := congrArg norm hev
  rw [norm_prod, AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_p_C] at hn
  rw [← hn, ← hη.card_primitiveRoots, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro μ hμ
  rw [mem_primitiveRoots hpos] at hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [norm_sub_rev (1 : ℂ_[p]) μ]
  exact (rho_prim_eq hpos hη hμ).symm

theorem rho_prim_norm (n : ℕ) (hn : 1 ≤ n) {η : ℂ_[p]} (hη : IsPrimitiveRoot η (p ^ n)) :
    ‖η - 1‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p ^ n).totient : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := rho_prim_pow k hη
  have ht : (p ^ (k + 1)).totient ≠ 0 := by
    exact (Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)).ne'
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg (η - 1)) ht, h, Real.inv_rpow hp.le,
    neg_div, Real.rpow_neg hp.le, one_div]

theorem rho_main : RhoProperty p := by
  intro e ζ hζ u hu hue
  have hp := (Fact.out : p.Prime)
  set v := padicValNat p u with hv
  have hdvd : p ^ v ∣ u := pow_padicValNat_dvd
  obtain ⟨w, hw⟩ := hdvd
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; omega
  have hcop : ¬ p ∣ w := by
    intro hpw
    have : p ^ (v + 1) ∣ u := by rw [hw, pow_succ]; exact Nat.mul_dvd_mul_left _ hpw
    have := (padicValNat_dvd_iff_le (p := p) (hu.ne')).1 this
    omega
  have hve : v < e := by
    by_contra hc
    have : p ^ e ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
    have : p ^ v ≤ u := Nat.le_of_dvd hu ⟨w, hw⟩
    omega
  have he : p ^ e = p ^ v * p ^ (e - v) := by rw [← pow_add]; congr 1; omega
  have h1 : IsPrimitiveRoot (ζ ^ p ^ v) (p ^ (e - v)) := hζ.pow (pow_pos hp.pos _) he
  have h2 : IsPrimitiveRoot ((ζ ^ p ^ v) ^ w) (p ^ (e - v)) :=
    h1.pow_of_coprime w (Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hcop)))
  rw [← pow_mul, ← hw] at h2
  exact rho_prim_norm (e - v) (by omega) h2

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RootsOfUnityNorms
