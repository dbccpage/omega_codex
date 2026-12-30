import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.Main

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

section Phi

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def coeffDerivationPart (D' : Derivation ℤ L L) (x : L) : K[X] →+ L where
  toFun p := D' (aeval x p) - aeval x (derivative p) * D' x
  map_zero' := by simp
  map_add' p q := by simp only [map_add, add_mul]; ring

theorem coeffDerivationPart_apply (D' : Derivation ℤ L L) (x : L) (p : K[X]) :
    coeffDerivationPart D' x p = D' (aeval x p) - aeval x (derivative p) * D' x := rfl

theorem coeffDerivationPart_monomial (D : Derivation ℤ K K) (D' : Derivation ℤ L L)
    (hD' : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) (x : L) (n : ℕ) (a : K) :
    coeffDerivationPart D' x (monomial n a) = algebraMap K L (D a) * x ^ n := by
  rw [coeffDerivationPart_apply, aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
    Derivation.leibniz_pow, hD']
  simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

theorem coeffDerivationPart_mem (O : Subring K) (D : Derivation ℤ K K) (hD : ∀ a ∈ O, D a ∈ O)
    (D' : Derivation ℤ L L) (hD' : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a))
    (x : L) (p : K[X]) (hp : ∀ i, p.coeff i ∈ O) : coeffDerivationPart D' x p ∈ polynomialAdjoinSubring O x := by
  rw [as_sum_range' p (p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
  refine Subring.sum_mem _ (fun i _ => ?_)
  rw [coeffDerivationPart_monomial D D' hD']
  exact mul_mem (polynomialAdjoinSubring_alg O x (hD _ (hp i))) (pow_mem (polynomialAdjoinSubring_x O x) _)

theorem coeff_derivative_mem_subring (O : Subring K) (p : K[X]) (hp : ∀ i, p.coeff i ∈ O) (i : ℕ) :
    (derivative p).coeff i ∈ O := by
  rw [coeff_derivative]
  exact mul_mem (hp _) (by exact_mod_cast natCast_mem O (i + 1))

end Phi

theorem derivationExtensionBound_thm : derivationExtensionBound := by
  intro K L _ _ _ _ _ _ x F hF hFc hFx hx D hD D' hD' z hz
  obtain ⟨hx1, hmem⟩ := euler_mem x F hF hFc hFx hx
  obtain ⟨p, hp, hpe⟩ := (mem_polynomialAdjoinSubring_iff _ x _).1 (hmem z hz)
  set O := baseValuationSubring K
  set de := aeval x (derivative F)
  set u := D' x
  set φ := coeffDerivationPart (K := K) D' x
  have hDO : ∀ a ∈ O, D a ∈ O := fun a ha => hD a ha
  have hFO : ∀ i, F.coeff i ∈ O := hFc
  have e1 : D' (aeval x p) = φ p + aeval x (derivative p) * u := by
    simp only [φ, coeffDerivationPart_apply, u]; ring
  have e2 : D' de = φ (derivative F) + aeval x (derivative (derivative F)) * u := by
    simp only [φ, coeffDerivationPart_apply, u, de]; ring
  have e3 : φ F + de * u = 0 := by
    simp only [φ, coeffDerivationPart_apply, u, de, hFx, map_zero]; ring
  have e4 : D' (aeval x p) = D' de * z + de * D' z := by
    rw [hpe, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have hpz : de * z = aeval x p := hpe.symm
  have key : de ^ 3 * D' z = de ^ 2 * φ p - de * aeval x (derivative p) * φ F -
      aeval x p * (de * φ (derivative F) - aeval x (derivative (derivative F)) * φ F) := by
    linear_combination (-de ^ 2) * e4 + de ^ 2 * e1 - de ^ 2 * z * e2 +
      (de * aeval x (derivative p) - aeval x (derivative (derivative F)) * aeval x p) * e3 -
      (de * φ (derivative F) + aeval x (derivative (derivative F)) * de * u) * hpz
  have hdF : ∀ i, (derivative F).coeff i ∈ O := coeff_derivative_mem_subring O F hFO
  have hmemT : de ^ 3 * D' z ∈ polynomialAdjoinSubring O x := by
    rw [key]
    have hde : de ∈ polynomialAdjoinSubring O x := polynomialAdjoinSubring_aeval O x hdF
    have hφp := coeffDerivationPart_mem O D hDO D' hD' x p hp
    have hφF := coeffDerivationPart_mem O D hDO D' hD' x F hFO
    have hφF' := coeffDerivationPart_mem O D hDO D' hD' x _ hdF
    have hp' := polynomialAdjoinSubring_aeval O x (coeff_derivative_mem_subring O p hp)
    have hF'' := polynomialAdjoinSubring_aeval O x (coeff_derivative_mem_subring O _ hdF)
    have hpx := polynomialAdjoinSubring_aeval O x hp
    exact sub_mem (sub_mem (mul_mem (pow_mem hde 2) hφp) (mul_mem (mul_mem hde hp') hφF))
      (mul_mem hpx (sub_mem (mul_mem hde hφF') (mul_mem hF'' hφF)))
  exact mem_spectralValuationSubring_of_mem_adjoin x hx1 hmemT

theorem finiteExtensionValueGroup_thm : finiteExtensionValueGroup := by
  intro K L _ _ _ _ _ _ C hC hval z hz
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have h0 := minpoly.coeff_zero_ne_zero hint hz
  obtain ⟨c, hcC, hc⟩ := hval _ h0
  have hn : 0 < (minpoly K z).natDegree := minpoly.natDegree_pos hint
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hcC⟩ : C) hn
  refine ⟨(c' : K), c'.2, ?_⟩
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := L) z, hc]
  have hcc : c = (c' : K) ^ (minpoly K z).natDegree := by
    have := congrArg Subtype.val hc'
    simpa using this.symm
  rw [hcc, norm_pow, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']

theorem dlogExtensionBound_thm : dlogExtensionBound := by
  intro K L _ _ _ _ _ _ x F hF hFc hFx hx C hC hval D hD hDC D' hD' f hf
  obtain ⟨c, hcC, hc⟩ := finiteExtensionValueGroup_thm K L C hC hval f hf
  have hfpos := spectralNorm_zero_lt hf (Algebra.IsAlgebraic.isAlgebraic (R := K) f)
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [norm_zero] at hc; linarith
  set u := f * algebraMap K L c⁻¹ with hu_def
  have hcL : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hfu : f = algebraMap K L c * u := by
    rw [hu_def, map_inv₀]; field_simp
  have hu1 : spectralNorm K L u = 1 := by
    rw [hu_def, snorm_mul, spectralNorm_extends, norm_inv, hc]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 hc0)
  have hu0 : u ≠ 0 := by
    intro h; rw [h, spectralNorm_zero] at hu1; exact zero_ne_one hu1
  have hui : spectralNorm K L u⁻¹ ≤ 1 := by
    have h := snorm_mul (K := K) u u⁻¹
    rw [mul_inv_cancel₀ hu0, spectralNorm_one, hu1, one_mul] at h
    exact h.symm.le
  have hDf : D' f = algebraMap K L c * D' u := by
    rw [hfu, Derivation.leibniz, hD', hDC c hcC, map_zero, smul_zero, add_zero, smul_eq_mul]
  have heq : aeval x (derivative F) ^ 3 * D' f / f =
      (aeval x (derivative F) ^ 3 * D' u) * u⁻¹ := by
    rw [hDf, hfu]; field_simp
  rw [heq]
  have h1 : aeval x (derivative F) ^ 3 * D' u ∈ spectralValuationSubring K L :=
    derivationExtensionBound_thm K L x F hF hFc hFx hx D hD D' hD' u hu1.le
  exact mul_mem h1 hui

end

end AbsoluteGrothendieck.GaussFields.H0
