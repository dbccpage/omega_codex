import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

def translatedMonomial (z : Fin g → ℂ_[p]) (J : Fin g →₀ ℕ) : MvPowerSeries (Fin g) ℂ_[p] :=
  ∏ i, (X i + C (z i)) ^ (J i)

theorem translatedMonomial_add (z : Fin g → ℂ_[p]) (J L : Fin g →₀ ℕ) :
    translatedMonomial z (J + L) = translatedMonomial z J * translatedMonomial z L := by
  unfold translatedMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, pow_add]

theorem translatedMonomial_coeff (z : Fin g → ℂ_[p]) (J I : Fin g →₀ ℕ) :
    coeff I (translatedMonomial z J) = ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i) := by
  classical
  have hexp : translatedMonomial z J = ∑ x ∈ Fintype.piFinset fun i => Finset.range (J i + 1),
      C (∏ i, (((J i).choose (x i) : ℕ) : ℂ_[p]) * z i ^ (J i - x i)) *
        ∏ i, (X i : MvPowerSeries (Fin g) ℂ_[p]) ^ (x i) := by
    unfold translatedMonomial
    simp_rw [add_pow]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  have hmono : ∀ x : Fin g → ℕ, ∏ i, (X i : MvPowerSeries (Fin g) ℂ_[p]) ^ (x i) =
      monomial (Finsupp.equivFunOnFinite.symm x) 1 := by
    intro x
    have h := prod_X_pow_eq_monomial_sum_single (p := p) (Finsupp.equivFunOnFinite.symm x) Finset.univ
    simp only [Finsupp.coe_equivFunOnFinite_symm] at h
    rw [h, Finsupp.equivFunOnFinite_symm_eq_sum]
  rw [hexp, map_sum]
  rw [Finset.sum_eq_single (⇑I : Fin g → ℕ)]
  · rw [hmono, coeff_C_mul, coeff_monomial, if_pos (by ext i; simp), mul_one]
  · intro x _ hx
    rw [hmono, coeff_C_mul, coeff_monomial, if_neg, mul_zero]
    intro h
    apply hx
    rw [h]
    ext i
    simp
  · intro hI
    rw [Fintype.mem_piFinset] at hI
    push Not at hI
    obtain ⟨i, hi⟩ := hI
    rw [Finset.mem_range, not_lt] at hi
    rw [hmono, coeff_C_mul, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp), zero_mul]

theorem taylorCoeffAt_monomial₂ (z : Fin g → ℂ_[p]) (J : Fin g →₀ ℕ) (a : ℂ_[p]) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (monomial J a) I = a * coeff I (translatedMonomial z J) := by
  rw [taylorCoeffAt_monomial, translatedMonomial_coeff]

def cauchyProductCoeff (u v : (Fin g →₀ ℕ) → ℂ_[p]) (K : Fin g →₀ ℕ) : ℂ_[p] :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, u x.1 * v x.2

theorem tay_mono_mul (z : Fin g → ℂ_[p]) (J L : Fin g →₀ ℕ) (a b : ℂ_[p])
    (K : Fin g →₀ ℕ) :
    taylorCoeffAt z (monomial J a * monomial L b) K =
      cauchyProductCoeff (taylorCoeffAt z (monomial J a)) (taylorCoeffAt z (monomial L b)) K := by
  rw [monomial_mul_monomial, taylorCoeffAt_monomial₂, translatedMonomial_add, coeff_mul]
  unfold cauchyProductCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [taylorCoeffAt_monomial₂, taylorCoeffAt_monomial₂]
  ring

variable {r : ℝ}

theorem tay_dense (hr : 0 < r) {L : MvPowerSeries (Fin g) ℂ_[p] → ℂ_[p]}
    (hsub : ∀ a ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ b ∈ tateAlgebraEqualRadius ℂ_[p] g r, L (a - b) = L a - L b)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ a ∈ tateAlgebraEqualRadius ℂ_[p] g r, ‖L a‖ ≤ M * polyradiusGaussNorm (fun _ => r) a)
    (hmono : ∀ J c, L (monomial J c) = 0) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) : L f = 0 := by
  classical
  have h0 : L 0 = 0 := by
    have := hsub 0 (zero_mem _) 0 (zero_mem _)
    rw [sub_zero] at this
    linear_combination this
  have hneg : ∀ b ∈ tateAlgebraEqualRadius ℂ_[p] g r, L (-b) = -L b := fun b hb => by
    have := hsub 0 (zero_mem _) b hb
    rw [zero_sub, h0, zero_sub] at this
    exact this
  have hadd : ∀ a ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ b ∈ tateAlgebraEqualRadius ℂ_[p] g r, L (a + b) = L a + L b :=
    fun a ha b hb => by
      have := hsub a ha (-b) (neg_mem hb)
      rw [sub_neg_eq_add, hneg b hb, sub_neg_eq_add] at this
      exact this
  have hpoly : ∀ F : Finset (Fin g →₀ ℕ), L (∑ I ∈ F, monomial I (coeff I f)) = 0 ∧
      (∑ I ∈ F, monomial I (coeff I f)) ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [h0]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb]
      refine ⟨?_, add_mem (monomial_mem_tateAlgebraEqualRadius₂ r b _) ih.2⟩
      rw [hadd _ (monomial_mem_tateAlgebraEqualRadius₂ r b _) _ ih.2, hmono, ih.1, add_zero]
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨F, hF⟩ := exists_gaussNorm_sub_sum_monomial_le hf (show 0 < δ / (M + 1) by positivity)
  obtain ⟨hL0, hmem⟩ := hpoly F
  have e : L f = L (f - ∑ I ∈ F, monomial I (coeff I f)) := by
    rw [hsub f hf _ hmem, hL0, sub_zero]
  rw [e, zero_add]
  calc ‖L (f - ∑ I ∈ F, monomial I (coeff I f))‖
      ≤ M * polyradiusGaussNorm (fun _ => r) (f - ∑ I ∈ F, monomial I (coeff I f)) := hM _ (sub_mem hf hmem)
    _ ≤ M * (δ / (M + 1)) := mul_le_mul_of_nonneg_left hF hM0
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

def cauchyBilinearBoundConst (r : ℝ) (K : Fin g →₀ ℕ) : ℝ :=
  1 / r ^ multiIndexTotalDegree K + ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, 1 / r ^ multiIndexTotalDegree x.1 * (1 / r ^ multiIndexTotalDegree x.2)

theorem cauchyBilinearBoundConst_nonneg (hr : 0 < r) (K : Fin g →₀ ℕ) : 0 ≤ cauchyBilinearBoundConst r K := by
  unfold cauchyBilinearBoundConst
  exact add_nonneg (div_nonneg zero_le_one (pow_pos hr _).le) (Finset.sum_nonneg fun x _ =>
    mul_nonneg (div_nonneg zero_le_one (pow_pos hr _).le) (div_nonneg zero_le_one (pow_pos hr _).le))

theorem tay_bil_le (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    {a c : MvPowerSeries (Fin g) ℂ_[p]} (ha : a ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hc : c ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) :
    ‖taylorCoeffAt z (a * c) K - cauchyProductCoeff (taylorCoeffAt z a) (taylorCoeffAt z c) K‖ ≤
      polyradiusGaussNorm (fun _ => r) a * polyradiusGaussNorm (fun _ => r) c * cauchyBilinearBoundConst r K := by
  have ga := polyradiusGaussNorm_const_radius_nonneg r a
  have gc := polyradiusGaussNorm_const_radius_nonneg r c
  refine (norm_sub_le _ _).trans ?_
  unfold cauchyBilinearBoundConst
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (norm_taylorCoeffAt_le hr hz (mul_mem ha hc) K).trans (le_of_eq ?_)
    rw [gaussNorm_equalRadius_mul hr ha hc]
    ring
  · unfold cauchyProductCoeff
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul]
    have h1 := norm_taylorCoeffAt_le hr hz ha x.1
    have h2 := norm_taylorCoeffAt_le hr hz hc x.2
    calc ‖taylorCoeffAt z a x.1‖ * ‖taylorCoeffAt z c x.2‖
        ≤ (polyradiusGaussNorm (fun _ => r) a / r ^ multiIndexTotalDegree x.1) *
          (polyradiusGaussNorm (fun _ => r) c / r ^ multiIndexTotalDegree x.2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg ga (pow_pos hr _).le)
      _ = _ := by ring

theorem cauchyProductCoeff_sub_left {z : Fin g → ℂ_[p]} (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r)
    {a b : MvPowerSeries (Fin g) ℂ_[p]} (ha : a ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hb : b ∈ tateAlgebraEqualRadius ℂ_[p] g r) (v : (Fin g →₀ ℕ) → ℂ_[p]) (K : Fin g →₀ ℕ) :
    cauchyProductCoeff (taylorCoeffAt z (a - b)) v K =
      cauchyProductCoeff (taylorCoeffAt z a) v K - cauchyProductCoeff (taylorCoeffAt z b) v K := by
  unfold cauchyProductCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [taylorCoeffAt_sub hr hz ha hb, sub_mul]

theorem cauchyProductCoeff_sub_right {z : Fin g → ℂ_[p]} (hr : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r)
    {a b : MvPowerSeries (Fin g) ℂ_[p]} (ha : a ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hb : b ∈ tateAlgebraEqualRadius ℂ_[p] g r) (u : (Fin g →₀ ℕ) → ℂ_[p]) (K : Fin g →₀ ℕ) :
    cauchyProductCoeff u (taylorCoeffAt z (a - b)) K =
      cauchyProductCoeff u (taylorCoeffAt z a) K - cauchyProductCoeff u (taylorCoeffAt z b) K := by
  unfold cauchyProductCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [taylorCoeffAt_sub hr hz ha hb, mul_sub]

theorem taylorCoeffAt_mul_eq_cauchyProductCoeff (hr : 0 < r) {z : Fin g → ℂ_[p]} (hz : ∀ i, ‖z i‖ ≤ r)
    {f h : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) :
    taylorCoeffAt z (f * h) K = cauchyProductCoeff (taylorCoeffAt z f) (taylorCoeffAt z h) K := by
  have hMk := cauchyBilinearBoundConst_nonneg hr K
  have hA : ∀ (L : Fin g →₀ ℕ) (b : ℂ_[p]) (a : MvPowerSeries (Fin g) ℂ_[p]),
      a ∈ tateAlgebraEqualRadius ℂ_[p] g r → taylorCoeffAt z (a * monomial L b) K =
        cauchyProductCoeff (taylorCoeffAt z a) (taylorCoeffAt z (monomial L b)) K := by
    intro L b a ha
    have hm := monomial_mem_tateAlgebraEqualRadius₂ r L b
    have := tay_dense (L := fun a => taylorCoeffAt z (a * monomial L b) K -
        cauchyProductCoeff (taylorCoeffAt z a) (taylorCoeffAt z (monomial L b)) K) hr
      (fun a ha a' ha' => by
        rw [sub_mul, taylorCoeffAt_sub hr hz (mul_mem ha hm) (mul_mem ha' hm),
          cauchyProductCoeff_sub_left hr hz ha ha']
        ring)
      (mul_nonneg (polyradiusGaussNorm_const_radius_nonneg r _) hMk)
      (fun a ha => (tay_bil_le hr hz ha hm K).trans (le_of_eq (by ring)))
      (fun J c => by rw [tay_mono_mul, sub_self]) ha
    exact sub_eq_zero.1 this
  have := tay_dense (L := fun c => taylorCoeffAt z (f * c) K -
      cauchyProductCoeff (taylorCoeffAt z f) (taylorCoeffAt z c) K) hr
    (fun a ha a' ha' => by
      rw [mul_sub, taylorCoeffAt_sub hr hz (mul_mem hf ha) (mul_mem hf ha'),
        cauchyProductCoeff_sub_right hr hz ha ha']
      ring)
    (mul_nonneg (polyradiusGaussNorm_const_radius_nonneg r _) hMk)
    (fun a ha => (tay_bil_le hr hz hf ha K).trans (le_of_eq (by ring)))
    (fun J c => by rw [hA J c f hf, sub_self]) hh
  exact sub_eq_zero.1 this

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
