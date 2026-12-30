import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.GaussLemma

open MvPolynomial

noncomputable section

section Deriv

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem mvGaussNorm_sub_le_max (P Q : MvPolynomial (Fin n) K) :
    mvGaussNorm (P - Q) ≤ max (mvGaussNorm P) (mvGaussNorm Q) :=
  mvGaussNorm_le (le_max_of_le_left (mvGaussNorm_nonneg P)) fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact
      (max_le_max (norm_coeff_le_mvGaussNorm P m) (norm_coeff_le_mvGaussNorm Q m))

theorem mvGaussNorm_pderiv_le (j : Fin n) (P : MvPolynomial (Fin n) K) :
    mvGaussNorm (pderiv j P) ≤ mvGaussNorm P :=
  mvGaussNorm_le (mvGaussNorm_nonneg P) fun m => by
    rw [coeff_pderiv, norm_mul]
    have h1 : ‖((m j : K) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one K (m j + 1)
      push_cast at this
      exact this
    calc ‖coeff (m + Finsupp.single j 1) P‖ * ‖(m j : K) + 1‖
        ≤ ‖coeff (m + Finsupp.single j 1) P‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ mvGaussNorm P := by rw [mul_one]; exact norm_coeff_le_mvGaussNorm P _

def pderivQuotientRule (j : Fin n) (a b : MvPolynomial (Fin n) K) : FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap _ _ (pderiv j a * b - a * pderiv j b) / algebraMap _ _ (b ^ 2)

theorem pderivQuotientRule_eq (j : Fin n) {a b a' b' : MvPolynomial (Fin n) K} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : a * b' = a' * b) : pderivQuotientRule j a b = pderivQuotientRule j a' b' := by
  have hD := congrArg (pderiv j) h
  simp only [Derivation.leibniz, smul_eq_mul] at hD
  have key : (pderiv j a * b - a * pderiv j b) * b' ^ 2 =
      (pderiv j a' * b' - a' * pderiv j b') * b ^ 2 := by
    linear_combination (b * b') * hD - (pderiv j b * b' + pderiv j b' * b) * h
  unfold pderivQuotientRule
  rw [div_eq_div_iff (algebraMap_fractionRing_mvPolynomial_ne_zero (pow_ne_zero 2 hb)) (algebraMap_fractionRing_mvPolynomial_ne_zero (pow_ne_zero 2 hb')),
    ← map_mul, ← map_mul, key]

def fractionPderivFun (j : Fin n) (z : FractionRing (MvPolynomial (Fin n) K)) :
    FractionRing (MvPolynomial (Fin n) K) :=
  pderivQuotientRule j (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose.1
    ((IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose.2 :
      MvPolynomial (Fin n) K)

theorem fractionPderivFun_eq (j : Fin n) (z : FractionRing (MvPolynomial (Fin n) K))
    (a b : MvPolynomial (Fin n) K) (hb : b ≠ 0)
    (h : z * algebraMap _ _ b = algebraMap _ _ a) : fractionPderivFun j z = pderivQuotientRule j a b := by
  unfold fractionPderivFun
  have hx := (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose_spec
  generalize (IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) z).choose = x at hx ⊢
  have hx2 : (x.2 : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.coe_ne_zero x.2
  apply pderivQuotientRule_eq j hx2 hb
  apply IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  rw [map_mul, map_mul, ← h, ← hx]
  ring

theorem fractionPderivFun_div (j : Fin n) (p q : MvPolynomial (Fin n) K) (hq : q ≠ 0) :
    fractionPderivFun j (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p / algebraMap _ _ q) =
      algebraMap _ _ (pderiv j p * q - p * pderiv j q) / algebraMap _ _ (q ^ 2) :=
  fractionPderivFun_eq j _ p q hq (div_mul_cancel₀ _ (algebraMap_fractionRing_mvPolynomial_ne_zero hq))

theorem fractionPderivFun_add (j : Fin n) (x y : FractionRing (MvPolynomial (Fin n) K)) :
    fractionPderivFun j (x + y) = fractionPderivFun j x + fractionPderivFun j y := by
  obtain ⟨a, b, hb, hx⟩ := exists_mul_algebraMap_eq_of_fractionRing x
  obtain ⟨c, e, he, hy⟩ := exists_mul_algebraMap_eq_of_fractionRing y
  have hxy : (x + y) * algebraMap _ _ (b * e) = algebraMap _ _ (a * e + c * b) := by
    simp only [map_mul, map_add, ← hx, ← hy]; ring
  rw [fractionPderivFun_eq j _ _ _ (mul_ne_zero hb he) hxy, fractionPderivFun_eq j _ _ _ hb hx,
    fractionPderivFun_eq j _ _ _ he hy]
  have hB := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) hb
  have hE := algebraMap_fractionRing_mvPolynomial_ne_zero (K := K) he
  unfold pderivQuotientRule
  simp only [map_add, map_mul, map_sub, map_pow, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

def fractionPderivAddHom (j : Fin n) :
    FractionRing (MvPolynomial (Fin n) K) →+ FractionRing (MvPolynomial (Fin n) K) :=
  AddMonoidHom.mk' (fractionPderivFun j) (fractionPderivFun_add j)

theorem fractionPderivAddHom_le (j : Fin n) (v : AbsoluteValue (FractionRing (MvPolynomial (Fin n) K)) ℝ)
    (hg : ∀ p q : MvPolynomial (Fin n) K, q ≠ 0 →
      v (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p / algebraMap _ _ q) =
        mvGaussNorm p / mvGaussNorm q)
    (z : FractionRing (MvPolynomial (Fin n) K)) : v (fractionPderivAddHom j z) ≤ v z := by
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_fractionRing z
  have hz : z = algebraMap _ _ a / algebraMap _ _ b := eq_div_of_mul_eq (algebraMap_fractionRing_mvPolynomial_ne_zero hb) h
  have e1 : fractionPderivAddHom j z = pderivQuotientRule j a b := fractionPderivFun_eq j z a b hb h
  rw [e1, pderivQuotientRule, hg _ _ (pow_ne_zero 2 hb), hz, hg _ _ hb, pow_two, mvGaussNorm_mul]
  have hgb : 0 < mvGaussNorm b := (mvGaussNorm_nonneg b).lt_of_ne' (mvGaussNorm_ne_zero hb)
  have hN : mvGaussNorm (pderiv j a * b - a * pderiv j b) ≤ mvGaussNorm a * mvGaussNorm b := by
    refine (mvGaussNorm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [mvGaussNorm_mul]
      exact mul_le_mul_of_nonneg_right (mvGaussNorm_pderiv_le j a) (mvGaussNorm_nonneg b)
    · rw [mvGaussNorm_mul]
      exact mul_le_mul_of_nonneg_left (mvGaussNorm_pderiv_le j b) (mvGaussNorm_nonneg a)
  calc mvGaussNorm (pderiv j a * b - a * pderiv j b) / (mvGaussNorm b * mvGaussNorm b)
      ≤ mvGaussNorm a * mvGaussNorm b / (mvGaussNorm b * mvGaussNorm b) :=
        div_le_div_of_nonneg_right hN (mul_pos hgb hgb).le
    _ = mvGaussNorm a / mvGaussNorm b := mul_div_mul_right _ _ hgb.ne'

end Deriv

theorem exists_pderiv_extension_to_gauss_completion (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (j : Fin (d + 1)) (v : AbsoluteValue (FractionRing (MvPolynomial (Fin (d + 1)) K)) ℝ)
    (hg : ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
      v (algebraMap _ (FractionRing (MvPolynomial (Fin (d + 1)) K)) p / algebraMap _ _ q) =
        mvGaussNorm p / mvGaussNorm q) :
    ∃ D : UniformSpace.Completion (WithAbs v) → UniformSpace.Completion (WithAbs v),
      Continuous D ∧ ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
        D (((UniformSpace.Completion.coeRingHom).comp (WithAbs.equiv v).symm.toRingHom)
            (algebraMap _ _ p / algebraMap _ _ q)) =
          ((UniformSpace.Completion.coeRingHom).comp (WithAbs.equiv v).symm.toRingHom)
            (algebraMap _ _ (pderiv j p * q - p * pderiv j q) / algebraMap _ _ (q ^ 2)) := by
  let f : WithAbs v →+ WithAbs v :=
    AddMonoidHom.mk' (fun x => WithAbs.toAbs v (fractionPderivAddHom j x.ofAbs)) (fun x y => by
      simp only [WithAbs.ofAbs_add, map_add, WithAbs.toAbs_add])
  have hf : UniformContinuous f := by
    refine AddMonoidHomClass.uniformContinuous_of_bound f 1 fun x => ?_
    rw [one_mul]
    exact fractionPderivAddHom_le j v hg x.ofAbs
  refine ⟨UniformSpace.Completion.map f, UniformSpace.Completion.continuous_map, fun p q hq => ?_⟩
  change UniformSpace.Completion.map f
      ((WithAbs.toAbs v (algebraMap _ _ p / algebraMap _ _ q) : WithAbs v) :
        UniformSpace.Completion (WithAbs v)) =
    ((WithAbs.toAbs v (algebraMap _ _ (pderiv j p * q - p * pderiv j q) /
        algebraMap _ _ (q ^ 2)) : WithAbs v) : UniformSpace.Completion (WithAbs v))
  rw [UniformSpace.Completion.map_coe hf]
  congr 1
  exact congrArg (WithAbs.toAbs v) (fractionPderivFun_div j p q hq)

end
