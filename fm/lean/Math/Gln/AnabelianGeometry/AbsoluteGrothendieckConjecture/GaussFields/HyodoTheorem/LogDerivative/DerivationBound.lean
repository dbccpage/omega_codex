import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ValueGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.DiscriminantBounds.Derivations

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages AbsoluteGrothendieck.GaussFields.H0
open scoped IntermediateField

universe u

section Normed

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [FiniteDimensional K L]

theorem mem_spectralUnitBallSubring_of_mem_adjoin (x : L) (hx : spectralNorm K L x ≤ 1) {y : L}
    (hy : y ∈ polynomialAdjoinSubring (normUnitBallSubring K) x) : y ∈ spectralUnitBallSubring K L := by
  obtain ⟨p, hp, rfl⟩ := (mem_polynomialAdjoinSubring_iff _ x y).1 hy
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  refine mul_mem ?_ (pow_mem hx _)
  change spectralNorm K L _ ≤ 1
  rw [spectralNorm_extends]; exact hp i

theorem spectralNorm_derivative_cube_mul_derivation_le_one (x : L) (F : K[X]) (hF : F.Monic) (hFc : ∀ i, ‖F.coeff i‖ ≤ 1)
    (hFx : aeval x F = 0) (hx : Algebra.adjoin K {x} = ⊤) (D : Derivation ℤ K K)
    (hD : ∀ a : K, ‖a‖ ≤ 1 → ‖D a‖ ≤ 1) (D' : Derivation ℤ L L)
    (hD' : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)) (z : L)
    (hz : spectralNorm K L z ≤ 1) :
    spectralNorm K L (aeval x (derivative F) ^ 3 * D' z) ≤ 1 := by
  obtain ⟨hmc, hmem⟩ := euler_derivative_mul_mem_adjoin_unitBall x F hF hFc hFx hx
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hx1 : spectralNorm K L x ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hint)).2 hmc
  obtain ⟨p, hp, hpe⟩ := (mem_polynomialAdjoinSubring_iff _ x _).1 (hmem z hz)
  set O := normUnitBallSubring K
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
  exact mem_spectralUnitBallSubring_of_mem_adjoin x hx1 hmemT

end Normed

variable {CC : Type*} [NontriviallyNormedField CC]

def subfieldDerivation (K : Subfield CC) (D : CC → CC) (hmem : ∀ a ∈ K, D a ∈ K)
    (hadd : ∀ a ∈ K, ∀ b ∈ K, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, D (a * b) = a * D b + b * D a) : Derivation ℤ K K :=
  Derivation.mk' (AddMonoidHom.mk' (fun a : K => (⟨D a, hmem a a.2⟩ : K))
    (fun a b => Subtype.ext (hadd a a.2 b b.2))).toIntLinearMap
    (fun a b => Subtype.ext (by simp [hmul a a.2 b b.2]))

def intermediateFieldDerivation {K : Subfield CC} (L : IntermediateField K CC) (D : CC → CC)
    (hmem : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) : Derivation ℤ L L :=
  Derivation.mk' (AddMonoidHom.mk' (fun a : L => (⟨D a, hmem a a.2⟩ : L))
    (fun a b => Subtype.ext (hadd a a.2 b b.2))).toIntLinearMap
    (fun a b => Subtype.ext (by simp [hmul a a.2 b b.2]))

variable {p : ℕ} [Fact p.Prime] [IsUltrametricDist CC]

theorem ultrametric_norm_sub_le_max₃ (x y : CC) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

omit [IsUltrametricDist CC] in
theorem constant_mem_gaussRationalFunctionField (S : gaussFieldSetting p CC) {c : CC} (hc : c ∈ S.C') : c ∈ gaussRationalFunctionField S :=
  Subfield.subset_closure (s := (S.C' : Set CC) ∪ Set.range S.y) (Or.inl hc)

omit [IsUltrametricDist CC] in
theorem gaussVariable_mem_gaussRationalFunctionField (S : gaussFieldSetting p CC) (j : Fin S.g) : S.y j ∈ gaussRationalFunctionField S :=
  Subfield.subset_closure (s := (S.C' : Set CC) ∪ Set.range S.y) (Or.inr ⟨j, rfl⟩)

omit [IsUltrametricDist CC] in
theorem eval_mem_gaussRationalFunctionField (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    MvPolynomial.eval₂ S.C'.subtype S.y P ∈ gaussRationalFunctionField S := by
  rw [MvPolynomial.eval₂_eq']
  exact sum_mem fun e _ => mul_mem (constant_mem_gaussRationalFunctionField S (P.coeff e).2)
    (prod_mem fun j _ => pow_mem (gaussVariable_mem_gaussRationalFunctionField S j) _)

section DLemmas

variable (S : gaussFieldSetting p CC) {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) (i : Fin S.g)
include hD

theorem logDerivation_zero : D i 0 = 0 := by
  have h := (hD i).2.1 0 (zero_mem _) 0 (zero_mem _)
  simp only [add_zero] at h
  linear_combination -h

theorem logDerivation_constant_mul {c : CC} (hc : c ∈ S.C') {a : CC} (ha : a ∈ S.FF) :
    D i (c * a) = c * D i a := by
  rw [(hD i).2.2.1 c (constants_mem_FF S c hc) a ha, (hD i).2.2.2.1 c hc, mul_zero, add_zero]

theorem logDerivation_sum {ι : Type*} (s : Finset ι) (f : ι → CC) (hf : ∀ j ∈ s, f j ∈ S.FF) :
    D i (∑ j ∈ s, f j) = ∑ j ∈ s, D i (f j) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp [logDerivation_zero S hD i]
  | @insert a s ha ih =>
    intro hf
    have hs : ∀ j ∈ s, f j ∈ S.FF := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hD i).2.1 _ (hf a (Finset.mem_insert_self _ _)) _ (sum_mem hs), ih hs]

theorem logDerivation_gaussVariable_pow (j : Fin S.g) (n : ℕ) :
    D i (S.y j ^ n) = ((n : CC) * (if i = j then 1 else 0)) * S.y j ^ n := by
  induction n with
  | zero => simp [(hD i).2.2.2.1 1 (one_mem _)]
  | succ n ih =>
    rw [pow_succ, (hD i).2.2.1 _ (pow_mem (gaussVariable_mem_FF S j) n) _ (gaussVariable_mem_FF S j), ih,
      (hD i).2.2.2.2.1 j]
    split_ifs <;> push_cast <;> ring

theorem logDerivation_prod_gaussVariable_pow (e : Fin S.g →₀ ℕ) (s : Finset (Fin S.g)) :
    D i (∏ j ∈ s, S.y j ^ e j) = (if i ∈ s then (e i : CC) else 0) * ∏ j ∈ s, S.y j ^ e j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(hD i).2.2.2.1 1 (one_mem _)]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, (hD i).2.2.1 _ (pow_mem (gaussVariable_mem_FF S a) _) _
      (prod_mem fun j _ => pow_mem (gaussVariable_mem_FF S j) _), ih, logDerivation_gaussVariable_pow S hD i a]
    by_cases hia : i = a
    · subst hia; simp [ha]; ring
    · by_cases his : i ∈ s <;> simp [hia, his, Finset.mem_insert] <;> ring

theorem logDerivation_eval (P : MvPolynomial (Fin S.g) S.C') :
    D i (MvPolynomial.eval₂ S.C'.subtype S.y P) =
      ∑ e ∈ P.support, ((P.coeff e : S.C') : CC) * (((e i : ℕ) : CC) * ∏ j, S.y j ^ e j) := by
  rw [MvPolynomial.eval₂_eq', logDerivation_sum S hD i P.support
    (fun d => S.C'.subtype (P.coeff d) * ∏ j, S.y j ^ d j) (fun e _ => mul_mem
    (constants_mem_FF S _ (P.coeff e).2) (prod_mem fun j _ => pow_mem (gaussVariable_mem_FF S j) _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Subfield.coe_subtype, logDerivation_constant_mul S hD i (P.coeff e).2
    (prod_mem fun j _ => pow_mem (gaussVariable_mem_FF S j) _), logDerivation_prod_gaussVariable_pow S hD i e,
    if_pos (Finset.mem_univ _)]

theorem norm_logDerivation_eval_le (P : MvPolynomial (Fin S.g) S.C') :
    ‖D i (MvPolynomial.eval₂ S.C'.subtype S.y P)‖ ≤ ‖MvPolynomial.eval₂ S.C'.subtype S.y P‖ := by
  rw [logDerivation_eval S hD i]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun e he => ?_
  rw [S.gauss P, norm_mul, norm_mul, norm_prod]
  have h1 : ‖((P.coeff e : S.C') : CC)‖ ≤ mvPolynomialGaussNorm P := by
    unfold mvPolynomialGaussNorm
    exact_mod_cast Finset.le_sup (f := fun m => ‖((P.coeff m : S.C') : CC)‖₊) he
  have h2 : ‖((e i : ℕ) : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one CC _
  have h3 : ∏ j, ‖S.y j ^ e j‖ = 1 := by simp [norm_pow, gaussField_norm_variable_eq_one S]
  rw [h3]
  nlinarith [norm_nonneg ((P.coeff e : S.C') : CC), norm_nonneg ((e i : ℕ) : CC)]

theorem logDerivation_eval_mem_gaussRationalFunctionField (P : MvPolynomial (Fin S.g) S.C') :
    D i (MvPolynomial.eval₂ S.C'.subtype S.y P) ∈ gaussRationalFunctionField S := by
  rw [logDerivation_eval S hD i]
  exact sum_mem fun e _ => mul_mem (constant_mem_gaussRationalFunctionField S (P.coeff e).2)
    (mul_mem (natCast_mem _ _) (prod_mem fun j _ => pow_mem (gaussVariable_mem_gaussRationalFunctionField S j) _))

theorem mem_FF_of_mem_gaussRationalFunctionField : ∀ a ∈ gaussRationalFunctionField S, a ∈ S.FF := fun a ha =>
  mem_FF_of_mem_FF0 S a (mem_FF0_of_mem_gaussRationalFunctionField S a ha)

theorem norm_logDerivation_le_and_mem_rationalFunctionField {a : CC} (ha : a ∈ gaussRationalFunctionField S) : ‖D i a‖ ≤ ‖a‖ ∧ D i a ∈ gaussRationalFunctionField S := by
  obtain ⟨P, Q, hQ, rfl⟩ := gaussRationalFunctionField_exists_eq_eval_div S ha
  have huC := eval_mem_gaussRationalFunctionField S P
  have hvC := eval_mem_gaussRationalFunctionField S Q
  have hDu := norm_logDerivation_eval_le S hD i P
  have hDv := norm_logDerivation_eval_le S hD i Q
  have hDuC := logDerivation_eval_mem_gaussRationalFunctionField S hD i P
  have hDvC := logDerivation_eval_mem_gaussRationalFunctionField S hD i Q
  set u := MvPolynomial.eval₂ S.C'.subtype S.y P
  set v := MvPolynomial.eval₂ S.C'.subtype S.y Q
  have huF := mem_FF_of_mem_gaussRationalFunctionField S hD u huC
  have hvF := mem_FF_of_mem_gaussRationalFunctionField S hD v hvC
  have hmul := (hD i).2.2.1 (u / v) (div_mem huF hvF) v hvF
  rw [div_mul_cancel₀ u hQ] at hmul
  have key : D i (u / v) = (D i u - u / v * D i v) / v := by
    rw [eq_div_iff hQ]; linear_combination -hmul
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hQ
  refine ⟨?_, ?_⟩
  · rw [key, norm_div, norm_div]
    apply div_le_div_of_nonneg_right _ hvpos.le
    refine (ultrametric_norm_sub_le_max₃ _ _).trans (max_le hDu ?_)
    rw [norm_mul, norm_div]
    calc ‖u‖ / ‖v‖ * ‖D i v‖ ≤ ‖u‖ / ‖v‖ * ‖v‖ := by gcongr
      _ = ‖u‖ := by field_simp
  · rw [key]
    exact div_mem (sub_mem hDuC (mul_mem (div_mem huC hvC) hDvC)) hvC

theorem constants_mem_FF0 : ∀ c ∈ S.C', c ∈ S.FF0 := fun c hc =>
  mem_FF0_of_mem_gaussRationalFunctionField S c (Subfield.subset_closure (Or.inl hc))

theorem lipschitz_exists_norm_logDerivation_le_mul_on_FF0 : ∃ M, 0 ≤ M ∧ ∀ a ∈ S.FF0, ‖D i a‖ ≤ M * ‖a‖ := by
  obtain ⟨M, hM⟩ := (hD i).2.2.2.2.2
  refine ⟨2 * max M 0, by positivity, fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · simp [ha0, logDerivation_zero S hD i]
  have hapos := norm_pos_iff.2 ha0
  obtain ⟨c, hcC, hc1, hc2⟩ := exists_constant_norm_mem_Ico S hapos (by linarith : ‖a‖ < 2 * ‖a‖)
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; linarith
  have hac : a / c ∈ S.FF0 := div_mem ha (constants_mem_FF0 S hD c hcC)
  have h1 : ‖a / c‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 hc0)]; exact hc1
  have hca : c * (a / c) = a := by field_simp
  have h2 : D i a = c * D i (a / c) := by
    rw [← logDerivation_constant_mul S hD i hcC (mem_FF_of_mem_FF0 S _ hac), hca]
  rw [h2, norm_mul]
  have h3 : ‖D i (a / c)‖ ≤ max M 0 := (hM _ hac h1).trans (le_max_left _ _)
  have h4 : 0 ≤ max M 0 := le_max_right _ _
  calc ‖c‖ * ‖D i (a / c)‖ ≤ ‖c‖ * max M 0 := by gcongr
    _ ≤ (2 * ‖a‖) * max M 0 := by gcongr
    _ = 2 * max M 0 * ‖a‖ := by ring

theorem norm_logDerivation_le_and_mem_FF0 {a : CC} (ha : a ∈ S.FF0) : ‖D i a‖ ≤ ‖a‖ ∧ D i a ∈ S.FF0 := by
  obtain ⟨M, hM0, hM⟩ := lipschitz_exists_norm_logDerivation_le_mul_on_FF0 S hD i
  have ha' : a ∈ closure (gaussRationalFunctionField S : Set CC) := by
    have : a ∈ (S.FF0 : Set CC) := ha
    rw [S.FF0_eq] at this; exact this
  have approx : ∀ ε > 0, ∃ b ∈ gaussRationalFunctionField S, ‖a - b‖ < ε := fun ε hε => by
    obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.1 ha' ε hε
    exact ⟨b, hb, by rwa [dist_eq_norm] at h⟩
  have haF := mem_FF_of_mem_FF0 S a ha
  have hsplit : ∀ b ∈ gaussRationalFunctionField S, D i a = D i b + D i (a - b) := fun b hb => by
    have hbF := mem_FF_of_mem_gaussRationalFunctionField S hD b hb
    have := (hD i).2.1 b hbF (a - b) (sub_mem haF hbF)
    rw [show b + (a - b) = a by ring] at this
    exact this
  have h1M : 0 < 1 + M := by linarith
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, hab⟩ := approx (ε / (1 + M)) (by positivity)
    have hbF0 := mem_FF0_of_mem_gaussRationalFunctionField S b hb
    rw [hsplit b hb]
    have h1 := (norm_logDerivation_le_and_mem_rationalFunctionField S hD i hb).1
    have h2 := hM (a - b) (sub_mem ha hbF0)
    have h3 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
      have := norm_sub_norm_le b a
      rw [norm_sub_rev] at this; linarith
    have h5 : (1 + M) * ‖a - b‖ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hab.le h1M.le
      rwa [mul_div_cancel₀ _ h1M.ne'] at this
    calc ‖D i b + D i (a - b)‖ ≤ ‖D i b‖ + ‖D i (a - b)‖ := norm_add_le _ _
      _ ≤ ‖a‖ + (1 + M) * ‖a - b‖ := by nlinarith
      _ ≤ ‖a‖ + ε := by linarith
  · have : D i a ∈ closure (gaussRationalFunctionField S : Set CC) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨b, hb, hab⟩ := approx (ε / (1 + M)) (by positivity)
      refine ⟨D i b, (norm_logDerivation_le_and_mem_rationalFunctionField S hD i hb).2, ?_⟩
      rw [dist_eq_norm, hsplit b hb, add_sub_cancel_left]
      have h2 := hM (a - b) (sub_mem ha (mem_FF0_of_mem_gaussRationalFunctionField S b hb))
      have h5 : (1 + M) * ‖a - b‖ < ε := by
        have := mul_lt_mul_of_pos_left hab h1M
        rwa [mul_div_cancel₀ _ h1M.ne'] at this
      nlinarith [norm_nonneg (a - b)]
    change D i a ∈ (S.FF0 : Set CC)
    rw [S.FF0_eq]; exact this

end DLemmas

theorem logDerivationNormBoundAt_holds [CompleteSpace CC] [CharZero CC] (S : gaussFieldSetting p CC) :
    logDerivationNormBoundAt S := by
  intro D hD w hw i
  obtain ⟨FK, hmapF, hFKdeg, hFKm⟩ := exists_monic_map_eq_F S
  have hxK : IsIntegral S.FF0 S.x := ⟨FK, hFKm, by rw [← eval_map, hmapF]; exact S.F_root⟩
  have hFKx : aeval S.x FK = 0 := by rw [aeval_def, ← eval_map, hmapF]; exact S.F_root
  obtain ⟨k0, hk0, hk1⟩ := exists_mem_FF0_one_lt_norm S
  let _ : NontriviallyNormedField S.FF0 :=
    { (inferInstance : NormedField S.FF0) with non_trivial := ⟨⟨k0, hk0⟩, hk1⟩ }
  have : CompleteSpace S.FF0 := (isClosed_FF0 S).completeSpace_coe
  have : FiniteDimensional S.FF0 S.FF0⟮S.x⟯ := IntermediateField.adjoin.finiteDimensional hxK
  have : CharZero S.FF0 := (algebraMap S.FF0 CC).charZero
  let pb := IntermediateField.adjoin.powerBasis hxK
  have hFKc : ∀ j, ‖FK.coeff j‖ ≤ 1 := fun j => by
    have := (S.F_coeff j).2
    rw [← hmapF, coeff_map] at this
    exact this
  have hcoe : ∀ q : S.FF0[X], ((aeval pb.gen q : S.FF0⟮S.x⟯) : CC) = aeval S.x q := fun q =>
    (aeval_algebraMap_apply CC pb.gen q).symm
  have hFKgen : aeval pb.gen FK = 0 := by
    apply Subtype.ext
    rw [hcoe, hFKx]; rfl
  have hde : S.de = aeval S.x (derivative FK) := by
    rw [gaussFieldSetting.de, aeval_def, ← eval_map, ← derivative_map, hmapF]
  have hmin : FK = minpoly S.FF0 S.x := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxK) hFKm
      (minpoly.dvd _ _ hFKx) ?_
    rw [hFKdeg]
    have h := S.F_min ((minpoly S.FF0 S.x).map (algebraMap S.FF0 CC))
      ((Polynomial.map_ne_zero_iff (algebraMap S.FF0 CC).injective).2 (minpoly.ne_zero hxK))
      (fun n => by rw [coeff_map]; exact ((minpoly S.FF0 S.x).coeff n).2)
      (by rw [eval_map, ← aeval_def, minpoly.aeval])
    rwa [natDegree_map] at h
  have hde0 : S.de ≠ 0 := by
    rw [hde, hmin]
    exact (minpoly.irreducible hxK).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨hmemD, haddD, hmulD, -, -, -⟩ := hD i
  have hK0 : ∀ a ∈ S.FF0, ‖D i a‖ ≤ ‖a‖ ∧ D i a ∈ S.FF0 := fun a ha => norm_logDerivation_le_and_mem_FF0 S hD i ha
  let D0 := subfieldDerivation S.FF0 (D i) (fun a ha => (hK0 a ha).2)
    (fun a ha b hb => haddD a (mem_FF_of_mem_FF0 S a ha) b (mem_FF_of_mem_FF0 S b hb))
    (fun a ha b hb => hmulD a (mem_FF_of_mem_FF0 S a ha) b (mem_FF_of_mem_FF0 S b hb))
  let D' := intermediateFieldDerivation S.FF0⟮S.x⟯ (D i)
    (fun a ha => mem_adjoin_x_of_mem_FF S _ (hmemD a (mem_FF_of_mem_adjoin_x S a ha)))
    (fun a ha b hb => haddD a (mem_FF_of_mem_adjoin_x S a ha) b (mem_FF_of_mem_adjoin_x S b hb))
    (fun a ha b hb => hmulD a (mem_FF_of_mem_adjoin_x S a ha) b (mem_FF_of_mem_adjoin_x S b hb))
  have hD0 : ∀ a : S.FF0, ‖a‖ ≤ 1 → ‖D0 a‖ ≤ 1 := fun a ha => (hK0 a a.2).1.trans ha
  have hD' : ∀ a : S.FF0,
      D' (algebraMap S.FF0 S.FF0⟮S.x⟯ a) = algebraMap S.FF0 S.FF0⟮S.x⟯ (D0 a) := fun a => rfl
  let f : AbsoluteValue S.FF0⟮S.x⟯ ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  have hsn : ∀ v : S.FF0⟮S.x⟯, spectralNorm S.FF0 S.FF0⟮S.x⟯ v = ‖(v : CC)‖ := fun v =>
    (spectralNorm_unique_field_norm_ext (K := S.FF0) (L := S.FF0⟮S.x⟯) (f := f)
      (fun k => rfl) v).symm
  have hbound : ∀ z ∈ S.FF, ‖z‖ ≤ 1 → ‖S.de ^ 3 * D i z‖ ≤ 1 := by
    intro z hz hz1
    have hzL := mem_adjoin_x_of_mem_FF S z hz
    have h := spectralNorm_derivative_cube_mul_derivation_le_one pb.gen FK hFKm hFKc hFKgen pb.adjoin_gen_eq_top D0 hD0 D' hD'
      ⟨z, hzL⟩ (by rw [hsn]; exact hz1)
    rw [hsn] at h
    have e : ((aeval pb.gen (derivative FK) ^ 3 * D' ⟨z, hzL⟩ : S.FF0⟮S.x⟯) : CC) =
        S.de ^ 3 * D i z := by
      rw [IntermediateField.coe_mul, IntermediateField.coe_pow, hcoe, ← hde]; rfl
    rwa [e] at h
  by_cases hw0 : w = 0
  · rw [hw0, logDerivation_zero S hD i, norm_zero, mul_zero]
  obtain ⟨l, hl, hwl⟩ := valueGroupEqConstantsAt_holds S w hw hw0
  have hl0 : l ≠ 0 := by
    intro h; rw [h, norm_zero] at hwl; exact hw0 (norm_eq_zero.1 hwl)
  have hlF := constants_mem_FF S l hl
  have hz : w / l ∈ S.FF := div_mem hw hlF
  have hz1 : ‖w / l‖ ≤ 1 := by rw [norm_div, hwl, div_self (norm_ne_zero_iff.2 hl0)]
  have hlw : l * (w / l) = w := by field_simp
  have hDw : D i w = l * D i (w / l) := by
    rw [← logDerivation_constant_mul S hD i hl hz, hlw]
  have hb := hbound _ hz hz1
  have hdepos : 0 < ‖S.de‖ := norm_pos_iff.2 hde0
  rw [norm_mul, norm_pow] at hb
  have h3 : ‖D i (w / l)‖ ≤ (‖S.de‖ ^ 3)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]; exact hb
  rw [hDw, norm_mul, hwl, inv_pow, mul_comm ((‖S.de‖ ^ 3)⁻¹)]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem valueGroupEqConstants_holds : ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC), valueGroupEqConstantsAt S := by
  intro p _ CC _ _ _ _ _ S
  exact valueGroupEqConstantsAt_holds S

theorem logDerivationNormBound_holds : ∀ (p : ℕ) [Fact p.Prime] (CC : Type u) [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC), logDerivationNormBoundAt S := by
  intro p _ CC _ _ _ _ _ S
  exact logDerivationNormBoundAt_holds S

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
