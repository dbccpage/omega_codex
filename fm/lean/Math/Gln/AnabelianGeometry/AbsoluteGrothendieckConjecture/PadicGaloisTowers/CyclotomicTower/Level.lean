import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.ShiftedPolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_norm_eq_zpow_of_mem_maxUnramified {x : ℂ_[p]} (hx : x ∈ completedMaxUnramified p) (hx0 : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.1 hx ‖x‖ hxpos
  obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hyS
  have hyx : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖x‖ := by
    have hd : ‖(algebraMap (PadicAlgCl p) ℂ_[p]) a - x‖ < ‖x‖ := by
      rw [← dist_eq_norm, dist_comm]; exact hxy
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne'
    rw [add_sub_cancel, max_eq_left hd.le] at this
    exact this
  have hnorm : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖a‖ := by
    rw [← PadicComplex.coe_eq]; exact PadicComplex.norm_extends p a
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hyx; exact hxpos.ne hyx
  obtain ⟨n, hn⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) a ha ha0
  exact ⟨n, by rw [← hyx, hnorm, hn]⟩

theorem isIntegral_completedMaxUnramified_of_pow_eq_one {n : ℕ} (hn : 0 < n) {ζ : ℂ_[p]} (h : ζ ^ n = 1) :
    IsIntegral (completedMaxUnramified p) ζ :=
  IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

theorem aeval_cyclotomic_primitiveRoot_eq_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ n) :
    aeval ζ (cyclotomic n (completedMaxUnramified p)) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hζ.isRoot_cyclotomic hn

theorem exists_eval_natDegree_lt_totient {n : ℕ} (hn : 0 < n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ n) {y : ℂ_[p]}
    (hy : y ∈ cyclotomicLayer p ζ) :
    ∃ f : ℂ_[p][X], (∀ i, f.coeff i ∈ completedMaxUnramified p) ∧ f.natDegree < n.totient ∧ y = f.eval ζ := by
  have hint := isIntegral_completedMaxUnramified_of_pow_eq_one hn hζ.pow_eq_one
  have hy' : y ∈ Algebra.adjoin (completedMaxUnramified p) {ζ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hy'
  have hΦm : (cyclotomic n (completedMaxUnramified p)).Monic := cyclotomic.monic n _
  have hΦd : (cyclotomic n (completedMaxUnramified p)).natDegree = n.totient := natDegree_cyclotomic n _
  have hΦ1 : cyclotomic n (completedMaxUnramified p) ≠ 1 := by
    intro h; rw [h, natDegree_one] at hΦd; exact (Nat.totient_pos.2 hn).ne hΦd
  refine ⟨(q %ₘ cyclotomic n (completedMaxUnramified p)).map (completedMaxUnramified p).subtype, fun i => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact ((q %ₘ cyclotomic n (completedMaxUnramified p)).coeff i).2
  · exact natDegree_map_le.trans_lt (hΦd ▸ natDegree_modByMonic_lt q hΦm hΦ1)
  · rw [eval_map]
    conv_lhs => rw [← modByMonic_add_div q (cyclotomic n (completedMaxUnramified p))]
    rw [map_add, map_mul, aeval_cyclotomic_primitiveRoot_eq_zero hn hζ, zero_mul, add_zero, aeval_def]
    rfl

theorem norm_eq_norm_sub_one_zpow_totient_mul {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 ∧ ∀ x ∈ completedMaxUnramified p, x ≠ 0 →
      ∃ k : ℤ, ‖x‖ = ‖ζ - 1‖ ^ (((p ^ m).totient : ℕ) * k : ℤ) := by
  have hs := normRootOfUnitySubOne_holds p m hm ζ hζ
  have hφ : (p ^ m).totient ≠ 0 :=
    (Nat.totient_pos.2 (pow_pos hp.out.pos m)).ne'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hs0 : 0 < ‖ζ - 1‖ := by
    rcases (norm_nonneg (ζ - 1)).eq_or_lt with h | h
    · rw [← h, zero_pow hφ] at hs; linarith
    · exact h
  have hs1 : ‖ζ - 1‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := (p ^ m).totient) (not_lt.1 h)
    linarith
  refine ⟨hs0, hs1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_mem_maxUnramified hx hx0
  refine ⟨-n, ?_⟩
  rw [zpow_mul, zpow_natCast, hs, inv_zpow', neg_neg, hn]

theorem exists_norm_eq_zpow_of_mem_cyclotomicLayer {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) {y : ℂ_[p]}
    (hy : y ∈ cyclotomicLayer p ζ) (hy0 : y ≠ 0) : ∃ k : ℤ, ‖y‖ = ‖ζ - 1‖ ^ k := by
  obtain ⟨hs0, hs1, hK⟩ := norm_eq_norm_sub_one_zpow_totient_mul hm hζ
  obtain ⟨f, hf, hfd, rfl⟩ := exists_eval_natDegree_lt_totient (pow_pos hp.out.pos m) hζ hy
  have hg := taylor_coeff_mem_subfield (completedMaxUnramified p) f (one_mem _) hf
  have hgd : (taylor 1 f).natDegree < (p ^ m).totient := by rw [natDegree_taylor]; exact hfd
  have hev : (taylor 1 f).eval (ζ - 1) = f.eval ζ := by rw [taylor_eval, sub_add_cancel]
  obtain ⟨-, h2⟩ := exists_norm_eval_eq_norm_coeff_mul_pow (completedMaxUnramified p : Set ℂ_[p]) hs0 hs1 _ hK (ζ - 1) rfl (taylor 1 f) hg hgd
  rw [hev] at h2
  obtain ⟨k, -, hk0, hk⟩ := h2 hy0
  obtain ⟨a, ha⟩ := hK _ (hg k) hk0
  refine ⟨((p ^ m).totient : ℤ) * a + k, ?_⟩
  rw [hk, ha, zpow_add₀ hs0.ne', zpow_natCast]

theorem deg_lvl {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    FiniteDimensional (completedMaxUnramified p) (cyclotomicLayer p ζ) ∧
      Module.finrank (completedMaxUnramified p) (cyclotomicLayer p ζ) = (p ^ m).totient := by
  have hn : 0 < p ^ m := pow_pos hp.out.pos m
  have hint := isIntegral_completedMaxUnramified_of_pow_eq_one hn hζ.pow_eq_one
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  unfold cyclotomicLayer
  rw [IntermediateField.adjoin.finrank hint]
  apply le_antisymm
  · rw [← natDegree_cyclotomic (p ^ m) (completedMaxUnramified p)]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ (aeval_cyclotomic_primitiveRoot_eq_zero hn hζ)) (cyclotomic_ne_zero _ _)
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨hs0, hs1, hK⟩ := norm_eq_norm_sub_one_zpow_totient_mul hm hζ
    set f := (minpoly (completedMaxUnramified p) ζ).map (completedMaxUnramified p).subtype with hfdef
    have hfm : f.Monic := (minpoly.monic hint).map _
    have hfd : f.natDegree = (minpoly (completedMaxUnramified p) ζ).natDegree :=
      natDegree_map_eq_of_injective (completedMaxUnramified p).subtype_injective _
    have hf : ∀ i, f.coeff i ∈ completedMaxUnramified p := fun i => by
      rw [hfdef, coeff_map]; exact ((minpoly (completedMaxUnramified p) ζ).coeff i).2
    have hg := taylor_coeff_mem_subfield (completedMaxUnramified p) f (one_mem _) hf
    have hgd : (taylor 1 f).natDegree < (p ^ m).totient := by rw [natDegree_taylor, hfd]; exact hlt
    have hev : (taylor 1 f).eval (ζ - 1) = 0 := by
      rw [taylor_eval, sub_add_cancel, hfdef, eval_map]
      have := minpoly.aeval (completedMaxUnramified p) ζ
      rw [aeval_def] at this
      exact this
    obtain ⟨h1, -⟩ := exists_norm_eval_eq_norm_coeff_mul_pow (completedMaxUnramified p : Set ℂ_[p]) hs0 hs1 _ hK (ζ - 1) rfl (taylor 1 f) hg hgd
    have hlc : (taylor 1 f).coeff (taylor 1 f).natDegree = 1 := by
      rw [coeff_natDegree, leadingCoeff_taylor]; exact hfm
    have := h1 (taylor 1 f).natDegree
    rw [hlc, hev, norm_one, one_mul, norm_zero] at this
    exact absurd this (not_le.2 (pow_pos hs0 _))

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
