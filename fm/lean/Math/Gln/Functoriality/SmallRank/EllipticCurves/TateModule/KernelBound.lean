import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaceClassification
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.FundamentalEquality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.PrincipalDivisorsSeparableExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.FiniteResidueExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.IsCurve
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RationalFunctionField.PlaceAtInfinityOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Places.RationalIffDegreeOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.Constants
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.DegreeSum
section
open AlgebraicCurve AlgebraicCurve.RationalFunctionField Polynomial WeierstrassCurve
open scoped Classical
namespace EllipticTateModule
namespace FunctionFieldPoleCount
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem rd (w : Place K L) (h : w.deg = 1) : IsResidueEmbedding w.adicValuation w.evalAt := by
  have hr := w.isRational_iff_deg_eq_one.2 h
  have inj := w.algebraMap_residueField_injective
  have m := fun x => (w.mem_iff_adicValuation_le_one (f := x)).2
  refine ⟨w.evalAt_one, fun x y hx hy => inj ?_, fun x y hx hy => inj ?_, fun x hx => ?_⟩
  · rw [map_add, w.algebraMap_evalAt hr (m x hx), w.algebraMap_evalAt hr (m y hy),
      w.algebraMap_evalAt hr (add_mem (m x hx) (m y hy)), ← map_add]; rfl
  · rw [map_mul, w.algebraMap_evalAt hr (m x hx), w.algebraMap_evalAt hr (m y hy),
      w.algebraMap_evalAt hr (mul_mem (m x hx) (m y hy)), ← map_mul]; rfl
  · rw [← map_eq_zero_iff _ inj, w.algebraMap_evalAt hr (m x hx), IsLocalRing.residue_eq_zero_iff,
      w.mem_maximalIdeal_iff_adicValuation_lt_one]

theorem fp [HasPrincipalDivisors K L] (h : ∀ w : Place K L, w.deg = 1) (f : L) (hf : f ≠ 0) :
    {w : Place K L | w.adicValuation f ≠ 1}.Finite ∧
      ∑ᶠ w : Place K L, WithZero.log (w.adicValuation f) = 0 := by
  obtain ⟨D, hD, h0⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  refine ⟨D.support.finite_toSet.subset fun w hw => ?_, ?_⟩
  · simpa [hD, w.ord_eq_zero_iff_adicValuation_eq_one hf] using hw
  · have e : ∀ w : Place K L, WithZero.log (w.adicValuation f) = - D w := fun w => by
      simp [hD, Place.ord]
    simp only [Divisor.degree_eq_sum, h, Nat.cast_one, mul_one] at h0
    rw [finsum_congr e, finsum_eq_sum_of_support_subset (s := D.support) _ fun w hw => by simpa using hw,
      Finset.sum_neg_distrib, h0, neg_zero]

variable [IsAlgClosed K] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  [FiniteDimensional (RatFunc K) L]

theorem deg1 (w : Place K L) : w.deg = 1 := by
  have := isCurveOver_ratFunc K
  have := w.finite_residueField_of_finiteDimensional (F := RatFunc K)
  have := IsCurveOver.finiteResidue (w.restrict (RatFunc K))
  have := Module.Finite.trans (R := K) (w.restrict (RatFunc K)).ResidueField w.ResidueField
  exact w.deg_eq_one_of_isAlgClosed_of_finite

theorem pole [Algebra.IsSeparable (RatFunc K) L] :
    ∑ᶠ w : Place K L, WithZero.log (max 1 (w.adicValuation (algebraMap (RatFunc K) L RatFunc.X))) =
      (Module.finrank (RatFunc K) L : ℤ) := by
  have := hasPrincipalDivisors_of_finiteDimensional_of_isSeparable (K := K) L
  rw [← (placeInfty K).sum_ramificationIndex_mul_inertiaDeg (F' := L),
    finsum_eq_sum_of_support_subset (s := (placeInfty K).fiber L) _ fun w hw => ?_]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have h1 : w.inertiaDeg (RatFunc K) = 1 :=
      Nat.eq_one_of_mul_eq_one_left ((w.deg_restrict_mul_inertiaDeg (F := RatFunc K)).trans (deg1 w))
    have h2 := w.ord_restrict (F := RatFunc K) RatFunc.X
    rw [Place.mem_fiber.1 hw, ord_placeInfty RatFunc.X_ne_zero, RatFunc.intDegree_X, Place.ord] at h2
    have h3 := WithZero.exp_log (w.adicValuation_ne_zero
      ((map_ne_zero (algebraMap (RatFunc K) L)).2 RatFunc.X_ne_zero))
    rw [max_eq_right (by rw [← h3, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega), h1]; omega
  · rcases eq_ofHeightOneSpectrum_or_eq_placeInfty (w.restrict (RatFunc K)) with ⟨u, hu⟩ | hu
    · have h := algebraMap_mem_ofHeightOneSpectrum K u X
      rw [← hu, Place.mem_restrict_iff, Place.mem_iff_adicValuation_le_one, RatFunc.algebraMap_X] at h
      simp [max_eq_left h] at hw
    · exact Place.mem_fiber.2 hu

theorem der (W : WeierstrassCurve K) (h : W.Δ ≠ 0) : derivative W.toAffine.polynomial ≠ 0 := by
  intro e
  have e1 := congrArg (fun p => (p.coeff 1).coeff 0) e
  have e2 := congrArg (fun p => (p.coeff 0).coeff 0) e
  have e3 := congrArg (fun p => (p.coeff 0).coeff 1) e
  simp [Affine.polynomial, coeff_X, coeff_C, coeff_derivative, one_add_one_eq_two, ← map_pow] at e1 e2 e3
  apply h
  simp only [Δ, b₂, b₄, b₆, b₈, e2, e3]
  linear_combination (exp := 1) (8*W.a₂^2*(W.a₄^2-4*W.a₂*W.a₆)-32*W.a₄^3-216*W.a₆^2+144*W.a₂*W.a₄*W.a₆) * e1
end FunctionFieldPoleCount
open FunctionFieldPoleCount

theorem kernelBound_places_statement_holds : T.FunctionFieldPlacesExist := by
  intro K _ _ W hW
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  let p := W.toAffine.polynomial.map (algebraMap K[X] (RatFunc K))
  have hi : Irreducible p := (Affine.monic_polynomial.irreducible_iff_irreducible_map_fraction_map).1
    Affine.irreducible_polynomial
  have : Fact (Irreducible p) := ⟨hi⟩
  have hm : p.Monic := Affine.monic_polynomial.map _
  let B := AdjoinRoot.powerBasis' hm
  have := B.finite
  have hs : p.Separable := (separable_iff_derivative_ne_zero hi).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff inj).2 (der W hW)
  have : Algebra.IsSeparable (RatFunc K) (AdjoinRoot p) := by
    refine ⟨fun x => ?_⟩
    have hy : AdjoinRoot.root p ∈ separableClosure (RatFunc K) (AdjoinRoot p) :=
      hs.of_dvd (minpoly.dvd _ _ (by simp))
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    exact (Algebra.adjoin_le (S := (separableClosure _ _).toSubalgebra) (Set.singleton_subset_iff.2 hy))
      (aeval_mem_adjoin_singleton _ _)
  have := hasPrincipalDivisors_of_finiteDimensional_of_isSeparable (K := K) (AdjoinRoot p)
  have hn : (W.map (algebraMap K (AdjoinRoot p))).toAffine.Nonsingular
      (algebraMap (RatFunc K) _ RatFunc.X) (AdjoinRoot.root p) := by
    refine (Affine.equation_iff_nonsingular_of_Δ_ne_zero (by simpa using hW)).1 ?_
    have e : aeval (AdjoinRoot.root p) (W.toAffine.polynomial.map (algebraMap K[X] (RatFunc K))) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [Affine.equation_iff', Affine.polynomial, add_mul, add_assoc,
      IsScalarTower.algebraMap_apply K (RatFunc K) (AdjoinRoot p)] using e
  refine ⟨⟨AdjoinRoot p, algebraMap K _, .some _ _ hn, Affine.Point.some_ne_zero _, Place K (AdjoinRoot p),
    Place.adicValuation, Place.evalAt, fun w => rd w (deg1 w), fun w c =>
    ⟨w.mem_iff_adicValuation_le_one.1 (w.algebraMap_mem' c), w.evalAt_algebraMap c⟩,
    fun f hf => (fp deg1 f hf).1, fun f hf => (fp deg1 f hf).2, pole.trans ?_⟩⟩
  rw [B.finrank, AdjoinRoot.powerBasis'_dim, Affine.monic_polynomial.natDegree_map, Affine.natDegree_polynomial]
  rfl
end EllipticTateModule
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace RationalEndomorphismKernelCount

theorem pt_inf (h1 : T.N1) {K : Type} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K)
    (hΔ : W.Δ ≠ 0) : Infinite (Pt W) := by
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  have key : ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 → n ≤ Nat.card (Pt W) := by
    intro n hn hk
    have h := (h1 K W n hΔ hn).2.2 hk
    have h2 : Nat.card {P : Pt W // n • P = 0} ≤ Nat.card (Pt W) := Finite.card_subtype_le _
    rw [h] at h2
    nlinarith [Nat.pos_of_ne_zero hn]
  by_cases hN : ((Nat.card (Pt W) + 1 : ℕ) : K) = 0
  · have h2 : ((Nat.card (Pt W) + 1 + 1 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_add _ 1, hN]; simp
    have := key _ (by omega) h2
    omega
  · have := key _ (by omega) hN
    omega

section rd
variable {K L : Type} [Field K] [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem reduction_map_zero {v : Valuation L Γ} {π : L → K} (h : IsResidueEmbedding v π) : π 0 = 0 :=
  (h.ker 0 (by simp)).2 (by simp)

theorem reduction_eval2 {v : Valuation L Γ} {π : L → K} (j : K →+* L) (hr : IsResidueEmbedding v π)
    (hc : ∀ c, v (j c) ≤ 1 ∧ π (j c) = c) (s : Fin 2 → L) (t : Fin 2 → K)
    (hs : ∀ k, v (s k) ≤ 1) (ht : ∀ k, π (s k) = t k) (p : MvPolynomial (Fin 2) K) :
    v (MvPolynomial.eval₂ j s p) ≤ 1 ∧ π (MvPolynomial.eval₂ j s p) = MvPolynomial.eval t p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, RingHom.map_add, ← hp.2, ← hq.2]
    exact ⟨(v.map_add _ _).trans (max_le hp.1 hq.1), hr.add _ _ hp.1 hq.1⟩
  | mul_X p k hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, RingHom.map_mul, MvPolynomial.eval_X, ← hp.2, ← ht k]
    exact ⟨by rw [map_mul]; exact mul_le_one' hp.1 (hs k), hr.mul _ _ hp.1 (hs k)⟩

theorem reduction_div {v : Valuation L Γ} {π : L → K} (h : IsResidueEmbedding v π) {a b : L} (ha : v a ≤ 1)
    (hb : v b = 1) : v (a / b) ≤ 1 ∧ π (a / b) = π a / π b := by
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have h1 : v (a / b) ≤ 1 := by rw [map_div₀, hb]; simpa
  have hpb : π b ≠ 0 := fun h0 => ((h.ker b hb.le).1 h0).ne hb
  refine ⟨h1, ?_⟩
  rw [eq_div_iff hpb, ← h.mul _ _ h1 hb.le, div_mul_cancel₀ _ b0]

end rd

theorem sq_eq_cube {L : Type} [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (W : WeierstrassCurve L) (hI : IsIntegralUnitDiscriminant v W) (x y : L)
    (he : W.toAffine.Equation x y) (hx : 1 < v x) : v y ^ 2 = v x ^ 3 := by
  rw [equation_iff] at he
  have he' : y ^ 2 + (W.a₁ * x * y + W.a₃ * y) = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    linear_combination he
  have x0 : (1 : Γ) ≤ v x := hx.le
  have lt1 : ∀ a b : Γ, 0 < a → 1 < b → a < a * b := fun a b ha hb => by
    simpa using mul_lt_mul_of_pos_left hb ha
  have c : ∀ (a u : L), v a ≤ 1 → v (a * u) ≤ v u := fun a u h => by
    rw [map_mul]; exact mul_le_of_le_one_left' h
  have x12 : v x ≤ v x ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left' x0
  have x23 : v x ^ 2 < v x ^ 3 := by
    rw [pow_succ (v x) 2]
    exact lt1 _ _ (pow_pos (zero_lt_one.trans hx) 2) hx
  have hR : v (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ v x ^ 2 := by
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [← map_pow]; exact c _ (x ^ 2) hI.a₂
    · exact (c _ x hI.a₄).trans x12
    · exact hI.a₆.trans (x0.trans x12)
  have hr : v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = v x ^ 3 := by
    rw [he', v.map_add_eq_of_lt_left (hR.trans_lt (by simpa using x23))]
    simp
  have c2 : v (W.a₁ * x * y) ≤ v x * v y := by
    rw [mul_assoc]; exact (c _ _ hI.a₁).trans (by simp)
  have c3 : v (W.a₃ * y) ≤ v y := c _ _ hI.a₃
  rcases le_or_gt (v y) (v x) with hY | hY
  · exfalso
    have : v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ v x ^ 2 := by
      refine (v.map_add _ _).trans (max_le ?_ ((v.map_add _ _).trans (max_le ?_ ?_)))
      · simpa using pow_le_pow_left₀ zero_le hY 2
      · refine c2.trans ?_
        rw [pow_two]; exact mul_le_mul_right hY _
      · exact c3.trans (hY.trans x12)
    rw [hr] at this
    exact absurd this (not_le.2 x23)
  · have y1 : 1 < v y := hx.trans hY
    have yp : 0 < v y := zero_lt_one.trans y1
    have hS : v (W.a₁ * x * y + W.a₃ * y) < v (y ^ 2) := by
      have h2 : v x * v y < v y ^ 2 := by
        rw [pow_two]; exact mul_lt_mul_of_pos_right hY yp
      have h3 : v y < v y ^ 2 := by
        rw [pow_two]; exact lt1 _ _ yp y1
      refine (v.map_add _ _).trans_lt (max_lt (c2.trans_lt ?_) (c3.trans_lt ?_)) <;> simpa
    rw [← hr, v.map_add_eq_of_lt_left hS]
    simp

theorem log_even {L : Type} [Field L] (v : Valuation L (WithZero (Multiplicative ℤ)))
    (W : WeierstrassCurve L) (hI : IsIntegralUnitDiscriminant v W) (P : Pt W) : Even (WithZero.log (LocalNaiveHeight v P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [LocalNaiveHeight, xc]
  · by_cases hx : 1 < v x
    · have h2 := sq_eq_cube v W hI x y h.1 hx
      have hv : LocalNaiveHeight v (.some x y h : Pt W) = v x := max_eq_right hx.le
      have x0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
      have h3 := congrArg WithZero.log h2
      rw [WithZero.log_pow, WithZero.log_pow] at h3
      rw [hv, Int.even_iff]
      simp only [nsmul_eq_mul] at h3
      push_cast at h3
      omega
    · have hv : LocalNaiveHeight v (.some x y h : Pt W) = 1 := max_eq_left (not_lt.1 hx)
      simp [hv]

theorem quad {A : Type} [AddCommGroup A] (Q : A → ℤ)
    (hp : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b) (g φ : A) (hg : Q g = 2) (m : ℤ) :
    Q (m • g - φ) = 2 * m ^ 2 + (Q (g - φ) - Q (-φ) - 2) * m + Q (-φ) := by
  have rc : ∀ n : ℤ, Q ((n + 1) • g - φ) + Q ((n - 1) • g - φ) = 2 * Q (n • g - φ) + 4 := by
    intro n
    have := hp (n • g - φ) g
    rw [hg] at this
    have e1 : n • g - φ + g = (n + 1) • g - φ := by rw [add_zsmul, one_zsmul]; abel
    have e2 : n • g - φ - g = (n - 1) • g - φ := by rw [sub_zsmul, one_zsmul]; abel
    rw [e1, e2] at this
    omega
  have both : ∀ n : ℤ, (Q (n • g - φ) = 2 * n ^ 2 + (Q (g - φ) - Q (-φ) - 2) * n + Q (-φ)) ∧
      (Q ((n + 1) • g - φ) = 2 * (n + 1) ^ 2 + (Q (g - φ) - Q (-φ) - 2) * (n + 1) + Q (-φ)) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, one_zsmul]
      ring
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := rc (i + 1)
      rw [add_sub_cancel_right, ih.1, ih.2] at this
      linear_combination this
    | pred i ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have := rc (-i)
      rw [ih.1] at this
      rw [ih.2] at this
      linear_combination this
  exact (both m).1

end RationalEndomorphismKernelCount
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace RationalEndomorphismKernelCount
variable {K : Type} [Field K] {W : WeierstrassCurve K}

def Bad (f : Pt W → Pt W) (p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) K) : Set (Pt W) :=
  {P : Pt W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧
    ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}

def WeierstrassDefectPoly (W : WeierstrassCurve K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.C W.a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C W.a₃ * MvPolynomial.X 1 - (MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C W.a₂ * MvPolynomial.X 0 ^ 2 + MvPolynomial.C W.a₄ * MvPolynomial.X 0 +
    MvPolynomial.C W.a₆)

theorem exists_phi (hR : T.ReductionIsHom) (D : CurveFunctionField W) (hΔ : W.Δ ≠ 0)
    (hG : ∀ i, Gd (D.v i) (D.π i) (W.map D.j) W)
    (hinf : ∀ B : Set (Pt W), B.Finite → {i | D.ev i D.g ∉ B}.Infinite)
    (f : Pt W → Pt W) (hf : RatEnd W f) :
    ∃ (φ : Pt (W.map D.j)) (B : Set (Pt W)), B.Finite ∧
      ∀ i, D.ev i D.g ∉ B → D.ev i φ = f (D.ev i D.g) := by
  obtain ⟨p₁, q₁, p₂, q₂, hB⟩ := hf
  replace hB : (Bad f p₁ q₁ p₂ q₂).Finite := hB
  obtain ⟨x, y, h, hg⟩ : ∃ x y h, D.g = .some x y h := by
    rcases hgg : D.g with _ | ⟨x, y, h⟩
    · exact absurd hgg D.g_ne
    · exact ⟨x, y, h, rfl⟩
  have hRi := fun i => hR D.L K _ (D.v i) (D.π i) _ W (hG i)
  have loc : ∀ i, D.ev i D.g ∉ Bad f p₁ q₁ p₂ q₂ → D.v i x ≤ 1 ∧ D.v i y ≤ 1 ∧
      q₁.eval ![D.π i x, D.π i y] ≠ 0 ∧ q₂.eval ![D.π i x, D.π i y] ≠ 0 ∧
      ∃ h', f (D.ev i D.g) = .some (p₁.eval ![D.π i x, D.π i y] / q₁.eval ![D.π i x, D.π i y])
        (p₂.eval ![D.π i x, D.π i y] / q₂.eval ![D.π i x, D.π i y]) h' := by
    intro i hi
    obtain ⟨a, b, hab, he, h3, h4, h', h5⟩ := not_not.1 hi
    have hvx : D.v i x ≤ 1 := by
      by_contra hc
      have h0 : D.ev i D.g = 0 := by simp [CurveFunctionField.ev, red, hg, xc, hc]
      rw [h0] at he
      exact Point.some_ne_zero hab he.symm
    obtain ⟨hvy, hn, hr⟩ := (hRi i).2.2.2.1 x y h hvx
    have he2 : D.ev i D.g = .some _ _ hn := by rw [hg]; exact hr
    rw [he2] at he
    obtain ⟨rfl, rfl⟩ : D.π i x = a ∧ D.π i y = b := by simpa using he
    exact ⟨hvx, hvy, h3, h4, h', h5⟩
  let E (p : MvPolynomial (Fin 2) K) : D.L := MvPolynomial.eval₂ D.j ![x, y] p
  have val : ∀ i, D.ev i D.g ∉ Bad f p₁ q₁ p₂ q₂ → ∀ p, D.v i (E p) ≤ 1 ∧
      D.π i (E p) = p.eval ![D.π i x, D.π i y] := fun i hi p =>
    reduction_eval2 D.j (D.rd i) (D.cst i) _ _
      (by intro k; fin_cases k; exacts [(loc i hi).1, (loc i hi).2.1])
      (by intro k; fin_cases k <;> rfl) p
  have unit : ∀ i, D.ev i D.g ∉ Bad f p₁ q₁ p₂ q₂ → ∀ q : MvPolynomial (Fin 2) K,
      q.eval ![D.π i x, D.π i y] ≠ 0 → D.v i (E q) = 1 := fun i hi q hq =>
    le_antisymm (val i hi q).1 (not_lt.1 fun hlt =>
      hq ((val i hi q).2 ▸ ((D.rd i).ker _ (val i hi q).1).2 hlt))
  let ξ := E p₁ / E q₁
  let η := E p₂ / E q₂
  have xi := fun i hi => reduction_div (D.rd i) (val i hi p₁).1 (unit i hi q₁ (loc i hi).2.2.1)
  have et := fun i hi => reduction_div (D.rd i) (val i hi p₂).1 (unit i hi q₂ (loc i hi).2.2.2.1)
  have hδ : MvPolynomial.eval₂ D.j ![ξ, η] (WeierstrassDefectPoly W) = 0 := by
    by_contra hne
    refine (hinf _ hB).mono (fun i hi => ?_) (D.fin _ hne)
    have hr := reduction_eval2 (t := ![D.π i ξ, D.π i η]) D.j (D.rd i) (D.cst i) ![ξ, η]
      (by intro k; fin_cases k; exacts [(xi i hi).1, (et i hi).1])
      (by intro k; fin_cases k <;> rfl) (WeierstrassDefectPoly W)
    obtain ⟨h', h5⟩ := (loc i hi).2.2.2.2
    have h0 : MvPolynomial.eval ![D.π i ξ, D.π i η] (WeierstrassDefectPoly W) = 0 := by
      have := (equation_iff' _ _).1 h'.1
      rw [(xi i hi).2, (et i hi).2, (val i hi p₁).2, (val i hi p₂).2, (val i hi q₁).2,
        (val i hi q₂).2]
      simpa [WeierstrassDefectPoly] using this
    rw [h0] at hr
    exact (((D.rd i).ker _ hr.1).1 hr.2).ne
  have hn : (W.map D.j).toAffine.Nonsingular ξ η := by
    refine (equation_iff_nonsingular_of_Δ_ne_zero (by
      rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ)).1 ?_
    rw [equation_iff']
    simpa [WeierstrassDefectPoly] using hδ
  refine ⟨.some ξ η hn, _, hB, fun i hi => ?_⟩
  obtain ⟨h', h5⟩ := (loc i hi).2.2.2.2
  obtain ⟨-, hn', hr⟩ := (hRi i).2.2.2.1 ξ η hn (xi i hi).1
  refine hr.trans (h5 ▸ ?_)
  simp only [Point.some.injEq]
  rw [(xi i hi).2, (et i hi).2, (val i hi p₁).2, (val i hi p₂).2, (val i hi q₁).2,
    (val i hi q₂).2]
  exact ⟨rfl, rfl⟩

theorem count (D : CurveFunctionField W) (ψ : Pt (W.map D.j)) (hfin : {i | D.ev i ψ = 0}.Finite)
    (h : ∀ i, (D.ev i ψ = 0 ↔ 2 ≤ WithZero.log (LocalNaiveHeight (D.v i) ψ)) ∧
      (D.ev i ψ ≠ 0 → LocalNaiveHeight (D.v i) ψ = 1)) :
    2 * ({i | D.ev i ψ = 0}.ncard : ℤ) ≤ D.dg ψ := by
  have hs : Function.support (fun i => WithZero.log (LocalNaiveHeight (D.v i) ψ)) ⊆ hfin.toFinset := by
    intro i hi
    by_contra hc
    have hc' : D.ev i ψ ≠ 0 := by simpa using hc
    exact hi (by simp [(h i).2 hc'])
  rw [CurveFunctionField.dg, finsum_eq_sum_of_support_subset _ hs, Set.ncard_eq_toFinset_card _ hfin, mul_comm]
  calc ((hfin.toFinset.card : ℕ) : ℤ) * 2 = ∑ _i ∈ hfin.toFinset, 2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => (h i).1.1 (by simpa using hi)

end RationalEndomorphismKernelCount

theorem n3 (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hC : T.FunctionFieldPlacesExist) (hD : T.DegreeIsQuadraticForm) (h1 : T.N1) : T.N3 := by
  intro K _ _ W f hΔ hf
  obtain ⟨D⟩ := hC K W hΔ
  obtain ⟨hG, -, hpar, -, -, -, hz, hbij, -, -, -⟩ := hD K W D hΔ
  have := RationalEndomorphismKernelCount.pt_inf h1 W hΔ
  have hinf : ∀ B : Set (Pt W), B.Finite → {i | D.ev i D.g ∉ B}.Infinite := by
    intro B hB
    have : Infinite D.ι := Infinite.of_surjective _ hbij.2
    have h2 : ({i | D.ev i D.g ∈ B}).Finite := hB.preimage hbij.1.injOn
    exact h2.infinite_compl.mono fun i hi => hi
  obtain ⟨φ, B, hB, hφ⟩ := RationalEndomorphismKernelCount.exists_phi hR D hΔ hG hinf f hf
  have hQ := fun m => RationalEndomorphismKernelCount.quad D.dg hpar D.g φ D.two m
  have hE : ∀ ψ, Even (D.dg ψ) := fun ψ =>
    finsum_induction Even Even.zero (fun _ _ => Even.add)
      fun i => RationalEndomorphismKernelCount.log_even _ _ (hG i).int ψ
  obtain ⟨b, hb⟩ : Even (D.dg (D.g - φ) - D.dg (-φ) - 2) :=
    ((hE _).sub (hE _)).sub even_two
  obtain ⟨c, hc⟩ := hE (-φ)
  have hadd := fun i => (hR D.L K _ (D.v i) (D.π i) _ W (hG i)).2.1
  have evψ : ∀ i (m : ℤ), D.ev i (m • D.g - φ) = m • D.ev i D.g - D.ev i φ := fun i m => by
    have := map_sub (AddMonoidHom.mk' (D.ev i) (hadd i)) (m • D.g) φ
    rw [map_zsmul] at this
    exact this
  refine ⟨-b, c + B.ncard, fun m hm => ?_⟩
  have hψ0 : m • D.g - φ ≠ 0 := by
    intro h0
    have hoff : ∀ Q, Q ∉ B → f Q = m • Q := by
      intro Q hQ
      obtain ⟨i, rfl⟩ := hbij.2 Q
      have h3 := evψ i m
      have ev0 : D.ev i 0 = 0 := map_zero (AddMonoidHom.mk' (D.ev i) (hadd i))
      rw [h0, ev0, hφ i hQ] at h3
      exact (sub_eq_zero.1 h3.symm).symm
    obtain ⟨P, hP'⟩ := hm
    have fin2 : (B ∪ (fun R => R + P) ⁻¹' B).Finite :=
      hB.union (hB.preimage (add_left_injective P).injOn)
    obtain ⟨R, hR'⟩ := fin2.exists_notMem
    simp only [Set.mem_union, Set.mem_preimage, not_or] at hR'
    apply hP'
    have h2 := hoff _ hR'.2
    rw [map_add, hoff _ hR'.1, smul_add] at h2
    exact add_left_cancel h2
  obtain ⟨hfin, hpt⟩ := hz _ hψ0
  have hsub : {P | f P = m • P} ⊆ B ∪ (fun i => D.ev i D.g) '' {i | D.ev i (m • D.g - φ) = 0} := by
    intro P hP'
    by_cases hPB : P ∈ B
    · exact Or.inl hPB
    · obtain ⟨i, rfl⟩ := hbij.2 P
      refine Or.inr ⟨i, ?_, rfl⟩
      have hP2 : f (D.ev i D.g) = m • D.ev i D.g := hP'
      show D.ev i (m • D.g - φ) = 0
      rw [evψ, hφ i hPB, hP2, sub_self]
  have hfi := hfin.image (fun i => D.ev i D.g)
  have hF : ({P | f P = m • P} : Set (Pt W)).Finite := (hB.union hfi).subset hsub
  refine ⟨hF.to_subtype, ?_⟩
  have e1 : Nat.card {P // f P = m • P} = ({P | f P = m • P} : Set (Pt W)).ncard :=
    Nat.card_coe_set_eq _
  have e2 := Set.ncard_le_ncard hsub (hB.union hfi)
  have e3 := Set.ncard_union_le B ((fun i => D.ev i D.g) '' {i | D.ev i (m • D.g - φ) = 0})
  have e4 := Set.ncard_image_le (f := fun i => D.ev i D.g) hfin
  have e5 := RationalEndomorphismKernelCount.count D _ hfin hpt
  have e6 := hQ m
  rw [hb, hc] at e6
  have e7 : (({P | f P = m • P} : Set (Pt W)).ncard : ℤ) ≤
      B.ncard + ({i | D.ev i (m • D.g - φ) = 0}.ncard : ℤ) := by
    exact_mod_cast e2.trans (e3.trans (Nat.add_le_add_left e4 _))
  rw [e1]
  nlinarith

end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Classical
noncomputable section
namespace EllipticTateModule.OrdinaryReductionKernel
theorem grp {A B : Type} [AddCommGroup A] [AddCommGroup B] (ρ : A →+ B) (l : ℕ) (hl : l.Prime)
    (hd : ∀ Q : A, ∃ P, l • P = Q) (hc : Nat.card {Q : B // l • Q = 0} = l) (T : A) (hT : l • T = 0)
    (h0 : ρ T ≠ 0) (n : ℕ) : ∀ Q : B, l ^ n • Q = 0 → ∃ P : A, l ^ n • P = 0 ∧ ρ P = Q := by
  have := Fact.mk hl
  induction n with
  | zero => intro Q h; exact ⟨0, by simp, by simpa using h.symm⟩
  | succ n ih =>
    intro Q h
    obtain ⟨P, hP, e⟩ := ih (l • Q) (by rw [← mul_smul, ← pow_succ, h])
    obtain ⟨R, rfl⟩ := hd P
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (mem_zmultiples_of_prime_card
      (G := (nsmulAddMonoidHom (α := B) l).ker) hc (g := ⟨ρ T, by
        show l • ρ T = 0
        rw [← map_nsmul, hT, map_zero]⟩) (g' := ⟨Q - ρ R, by
        show l • (Q - ρ R) = 0
        rw [smul_sub, ← map_nsmul, e, sub_self]⟩) (fun h => h0 (congrArg Subtype.val h)))
    have hk' : k • ρ T = Q - ρ R := congrArg Subtype.val hk
    refine ⟨R + k • T, ?_, by rw [map_add, map_zsmul, hk']; abel⟩
    rw [pow_succ, mul_smul, smul_add, smul_comm l k, hT, smul_zero, add_zero, hP]

section
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'}
theorem reduction_sub₃ (h : IsResidueEmbedding v π) {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x - y) ≤ 1 ∧ π (x - y) = π x - π y := by
  have := v.map_sub_le hx hy
  exact ⟨this, by rw [eq_sub_iff_add_eq, ← h.add _ _ this hy, sub_add_cancel]⟩
theorem rprod (h : IsResidueEmbedding v π) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1) :
    v (∏ i ∈ s, f i) ≤ 1 ∧ π (∏ i ∈ s, f i) = ∏ i ∈ s, π (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul _ _ (hf a) ih.1, ih.2, map_mul]
    exact ⟨mul_le_one' (hf a) ih.1, rfl⟩
theorem reduction_quotient_eq_one (h : IsResidueEmbedding v π) {x a b : K} (hx : 1 < v x) (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v ((x - a) / (x - b)) ≤ 1 ∧ π ((x - a) / (x - b)) = 1 := by
  have e : v (x - b) = v x := v.map_sub_eq_of_lt_left (hb.trans_lt hx)
  have n : x - b ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact absurd (e ▸ hx) (by simp)
  have l : v ((a - b) / (x - b)) < 1 := by
    rw [map_div₀, e, div_lt_one₀ (zero_lt_one.trans hx)]; exact (v.map_sub_le ha hb).trans_lt hx
  have := reduction_sub₃ h v.map_one.le l.le
  rwa [(h.ker _ l.le).2 l, h.one, sub_zero, one_sub_div n, sub_sub_sub_cancel_right] at this
variable {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}
def rho (hR : T.ReductionIsHom) (h : Gd v π W W') : Pt W →+ Pt W' := AddMonoidHom.mk' _ (hR K K' Γ v π W W' h).2.1
theorem rx (hR : T.ReductionIsHom) (h : Gd v π W W') {P : Pt W} (h0 : rho hR h P ≠ 0) :
    v (xc P) ≤ 1 ∧ π (xc P) = xc (rho hR h P) := by
  obtain ⟨-, -, a, b, -⟩ := hR K K' Γ v π W W' h
  have := (a P).not.1 h0
  rw [E1, not_or, not_lt] at this
  refine ⟨this.2, ?_⟩
  rcases P with _ | ⟨x, y, p⟩
  · exact absurd rfl this.1
  · obtain ⟨-, q, e⟩ := b x y p this.2
    exact (congrArg xc e).symm
theorem val_xc_sub_eq_one (hR : T.ReductionIsHom) (hL : T.LocalParallelogramLaw) (h : Gd v π W W') {P Q : Pt W} (a : rho hR h P ≠ 0) (b : rho hR h Q ≠ 0)
    (c : rho hR h (P + Q) ≠ 0) (d : rho hR h (P - Q) ≠ 0) : v (xc P - xc Q) = 1 := by
  obtain ⟨t, -, e, f⟩ := hL K W P Q (fun h0 => by simpa [h0] using h.int.Δ)
  have := f Γ v h.int
  rw [e (by rintro rfl; simp at a) (by rintro rfl; simp at b) (by rintro rfl; simp at d)
    (by rintro rfl; simp at c)] at this
  simpa [LocalNaiveHeight, (rx hR h a).1, (rx hR h b).1, (rx hR h c).1, (rx hR h d).1] using this
end

variable {K : Type} [Field K] {W : WeierstrassCurve K} (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hG : T.FormalGroupFirstOrder)
  (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hW : W.Δ ≠ 0)
def cs : Pt W →+ Pt (W.map D.j) := AddMonoidHom.mk' D.c ((hP K D.L W).1 D.j _ rfl).2.1
include hG hR hD hW in
theorem hval (i : D.ι) (n : ℕ) (hn : (n : K) ≠ 0) (B : Pt W) :
    LocalNaiveHeight (D.v i) (n • D.g + cs D hP B) = exp (if n • D.ev i D.g + B = 0 then 2 else 0) := by
  obtain ⟨g, ec, -, -, -, -, -, -, -, two, -⟩ := hD K W D hW
  have e : rho hR (g i) (n • D.g + cs D hP B) = n • D.ev i D.g + B := by
    rw [map_add, map_nsmul]; exact congrArg _ (ec i B)
  split_ifs with h
  · have h2 := two i
    have e1 : E1 (D.v i) (D.g - cs D hP (D.ev i D.g)) := by
      refine ((hR _ _ _ _ _ _ _ (g i)).2.2.1 _).1 ?_
      show rho hR (g i) _ = 0
      rw [map_sub, sub_eq_zero]; exact (ec i _).symm
    have vn : D.v i ((n : ℤ) : D.L) = 1 := by
      have := D.cst i n
      rw [map_natCast] at this
      rw [Int.cast_natCast]
      exact this.1.eq_of_not_lt fun h => hn (this.2.symm.trans (((D.rd i).ker _ this.1).2 h))
    have := (hG _ _ _ _ _ _ (g i).int e1 e1).2.2.2.2 n vn
    rw [map_inv₀, map_inv₀, inv_inj, natCast_zsmul, smul_sub, ← map_nsmul, eq_neg_of_add_eq_zero_left h,
      map_neg, sub_neg_eq_add] at this
    rw [LocalNaiveHeight, this, ← h2, exp_log (by simp [LocalNaiveHeight])]; rfl
  · simpa [LocalNaiveHeight] using (rx hR (g i) (e ▸ h)).1
end EllipticTateModule.OrdinaryReductionKernel
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace OrdinaryReductionKernel
theorem prod_exp_int_eq_exp_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, exp (f i) = exp (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, exp_add]
variable {K : Type} [Field K] [IsAlgClosed K] {W : WeierstrassCurve K} (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw)
  (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (h1 : T.N1) (hW : W.Δ ≠ 0)
include hP hL hG hR hD h1 hW
theorem xval (i : D.ι) (n : ℕ) (hn : (n : K) ≠ 0) {B : Pt W} (hB : B ≠ 0) :
    D.v i (xc (n • D.g) - D.j (xc B)) = exp ((if n • D.ev i D.g = 0 then 2 else 0) -
      (if n • D.ev i D.g + B = 0 then 1 else 0) - (if n • D.ev i D.g + -B = 0 then 1 else 0)) := by
  have hv := fun i => hval D hP hG hR hD hW i n hn
  obtain ⟨g, -, -, -, -, -, -, bj, -⟩ := hD K W D hW
  have ne : ∀ C, n • D.g + cs D hP C ≠ 0 := fun C h => by
    obtain ⟨S, hS⟩ := (h1 K W n hW (by rintro rfl; simp at hn)).1 (-C)
    obtain ⟨k, rfl⟩ := bj.2 S
    have := hv k C
    rw [h, if_pos (add_eq_zero_iff_eq_neg.2 hS)] at this
    have h2 : LocalNaiveHeight (D.v k) (0 : Pt (W.map D.j)) = 1 := by
      show max 1 (D.v k 0) = 1
      simp
    rw [h2, eq_comm, exp_eq_one] at this
    omega
  obtain ⟨inj, -, hx⟩ := (hP K D.L W).1 D.j _ rfl
  obtain ⟨t, t0, e, f⟩ := hL _ _ (n • D.g) (cs D hP B) (fun h0 => by simpa [h0] using (g i).int.Δ)
  have := f _ _ (g i).int
  have hx' : xc (cs D hP B) = D.j (xc B) := hx B
  have z := hv i 0
  rw [map_zero, add_zero, add_zero] at z
  have et := e (by simpa using ne 0) (fun h => hB (inj (h.trans (map_zero (cs D hP)).symm)))
    (fun h => ne (-B) (by simp [h])) (fun h => ne B (by simp [h]))
  have c1 : LocalNaiveHeight (D.v i) (cs D hP B) = 1 := by simpa [LocalNaiveHeight, hx'] using (D.cst i _).1
  rw [et, hx'] at this t0
  rw [← exp_log ((D.v i).ne_zero_iff.2 (pow_ne_zero_iff two_ne_zero |>.1 t0))]
  rw [sub_eq_add_neg (n • D.g), ← map_neg, hv, hv, z, c1, map_pow,
    ← exp_log ((D.v i).ne_zero_iff.2 (pow_ne_zero_iff two_ne_zero |>.1 t0)), one_pow, mul_one, sq, sq] at this
  simp only [← exp_add, exp_inj] at this ⊢
  split_ifs at this ⊢ <;> omega

include D in
theorem key (l : ℕ) (hl : (l : K) ≠ 0) (s : Finset (Pt W)) (hs : ∀ T, T ∈ s ↔ l • T = 0) {S A B : Pt W}
    (hS : l • S ≠ 0) (hA : l • A ≠ 0) (hB : l • B ≠ 0) :
    (xc (l • S) - xc (l • A)) * ∏ T ∈ s, (xc S - xc (B + T)) =
      (xc (l • S) - xc (l • B)) * ∏ T ∈ s, (xc S - xc (A + T)) := by
  obtain ⟨g, -, -, -, -, -, -, bj, -, -, cn⟩ := hD K W D hW
  have pv : ∀ i, ∀ {C : Pt W}, l • C ≠ 0 → D.v i (∏ T ∈ s, (xc D.g - D.j (xc (C + T)))) =
      exp ((if D.ev i D.g = 0 then 2 * s.card else 0) - (if l • D.ev i D.g + l • C = 0 then 1 else 0) -
        (if l • D.ev i D.g + -(l • C) = 0 then 1 else 0) : ℤ) := fun i C hC => by
    have : ∀ T ∈ s, D.v i (xc D.g - D.j (xc (C + T))) = exp ((if D.ev i D.g = 0 then 2 else 0) -
        (if -(D.ev i D.g + C) = T then 1 else 0) - (if D.ev i D.g + -C = T then 1 else 0) : ℤ) := fun T hT => by
      have := xval D hP hL hG hR hD h1 hW i 1 (by simp) (B := C + T) (fun h => hC (by
        rw [eq_neg_of_add_eq_zero_left h, smul_neg, (hs T).1 hT, neg_zero]))
      rw [one_smul, one_smul, neg_add, ← add_assoc, ← add_assoc] at this
      simpa only [add_neg_eq_zero (b := T), neg_eq_iff_add_eq_zero] using this
    rw [map_prod, Finset.prod_congr rfl this, prod_exp_int_eq_exp_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, hs, smul_neg, neg_eq_zero, smul_add, Finset.sum_const]
    split_ifs <;> simp [mul_comm]
  have xv := fun i C => @xval _ _ _ _ D hP hL hG hR hD h1 hW i l hl C
  obtain ⟨i, rfl⟩ := bj.2 S
  obtain ⟨k, hk⟩ := bj.2 0
  have nz : ∀ {f : D.L} {a}, D.v i f = exp a → f ≠ 0 := fun h h0 => exp_ne_zero (by rw [← h, h0, map_zero])
  obtain ⟨c, hc⟩ := cn ((xc (l • D.g) - D.j (xc (l • A))) / (xc (l • D.g) - D.j (xc (l • B))) *
      ∏ T ∈ s, ((xc D.g - D.j (xc (B + T))) / (xc D.g - D.j (xc (A + T))))) fun k => by
    rw [Finset.prod_div_distrib, map_mul, map_div₀, map_div₀, xv k _ hA, xv k _ hB, pv k hA, pv k hB,
      ← exp_sub, ← exp_sub, ← exp_add, ← exp_zero, exp_le_exp]
    omega
  have big : ∀ n : ℕ, (n : K) ≠ 0 → 1 < D.v k (xc (n • D.g)) := fun n hn => by
    have := hval D hP hG hR hD hW k n hn 0
    rw [show D.ev k D.g = 0 from hk, smul_zero, map_zero, add_zero, add_zero, if_pos rfl, LocalNaiveHeight] at this
    by_contra h
    rw [max_eq_left (not_lt.1 h), eq_comm, exp_eq_one] at this
    omega
  have q := fun n hn a b => reduction_quotient_eq_one (D.rd k) (big n hn) (D.cst k a).1 (D.cst k b).1
  have q1 := q 1 (by simp)
  rw [one_smul] at q1
  have r := rprod (D.rd k) s _ fun T => (q1 (xc (B + T)) (xc (A + T))).1
  have c1 : c = 1 := by
    rw [← (D.cst k c).2, ← hc, (D.rd k).mul _ _ (q l hl _ _).1 r.1, r.2, (q l hl _ _).2]
    simp [q1]
  rw [c1, map_one, Finset.prod_div_distrib, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (nz (xv i _ hB)) (nz (pv i hA)))] at hc
  have a1 := rx hR (g i) (P := D.g) (fun h => hS ((congrArg (l • ·) h).trans (smul_zero l)))
  have a2 := rx hR (g i) (P := l • D.g) (by rw [map_nsmul]; exact hS)
  have b1 := fun c => reduction_sub₃ (D.rd i) a1.1 (D.cst i c).1
  have b2 := fun c => reduction_sub₃ (D.rd i) a2.1 (D.cst i c).1
  have b3 := fun C => rprod (D.rd i) s _ fun T => (b1 (xc (C + T))).1
  have := congrArg (D.π i) hc
  rw [(D.rd i).mul _ _ (b2 _).1 (b3 _).1, (D.rd i).mul _ _ (b2 _).1 (b3 _).1] at this
  simp only [b1, b2, b3, D.cst, a1, a2, map_nsmul] at this
  exact this
end OrdinaryReductionKernel
open OrdinaryReductionKernel
theorem ord (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hC : T.FunctionFieldPlacesExist) (hD : T.DegreeIsQuadraticForm) (h1 : T.N1) :
    T.ORD := by
  intro K K' _ _ _ _ Γ _ v π W W' l hl hK g sj hc
  have hW : W.Δ ≠ 0 := fun h0 => by simpa [h0] using g.int.Δ
  obtain ⟨hW', -, e1, -, su⟩ := hR K K' Γ v π W W' g
  obtain ⟨dv, fin, -⟩ := h1 K W l hW hl.ne_zero
  suffices ∃ T, l • T = 0 ∧ rho hR g T ≠ 0 by
    obtain ⟨T, a, b⟩ := this
    exact grp (rho hR g) l hl dv hc T a b
  by_contra! hT
  have : Finite {Q : Pt W' // l • Q = 0} := (h1 K' W' l hW' hl.ne_zero).2.1
  obtain ⟨⟨Q, hQ⟩, Q0⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.1 (hc.symm ▸ hl.one_lt))
    ⟨0, smul_zero l⟩
  replace Q0 : Q ≠ 0 := fun h => Q0 (Subtype.ext h)
  obtain ⟨a, ha⟩ := (h1 K' W' (l * 2) hW' (by simp [hl.ne_zero])).1 Q
  obtain ⟨A, hA⟩ : ∃ A, rho hR g A = a := su inferInstance sj a
  obtain ⟨B, hB⟩ : ∃ A, rho hR g A = Q := su inferInstance sj Q
  have a0 : l • a ≠ 0 := fun h => Q0 (by rw [← ha, mul_comm, mul_smul, h, smul_zero])
  have lA : rho hR g (l • A) ≠ 0 := by rwa [map_nsmul, hA]
  have lS : rho hR g (l • (A + B)) ≠ 0 := by rwa [map_nsmul, map_add, hA, hB, smul_add, hQ, add_zero]
  have lB : l • B ≠ 0 := fun h => Q0 (hB ▸ hT B h)
  have S0 : rho hR g (A + B) ≠ 0 := fun h => lS (by rw [map_nsmul, h, smul_zero])
  obtain ⟨D⟩ := hC K W hW
  have ft : {T : Pt W | l • T = 0}.Finite := fin
  have k := congrArg v (key D hP hL hG hR hD h1 hW l hK ft.toFinset (by simp) (S := A + B) (A := A)
    (by rintro h; simp [h] at lS) (by rintro h; simp [h] at lA) lB)
  have big := (((e1 (l • B)).1 (by
    show rho hR g _ = 0
    rw [map_nsmul, hB, hQ])).resolve_left lB)
  rw [map_mul, map_mul, map_prod, map_prod, v.map_sub_eq_of_lt_right ((rx hR g lS).1.trans_lt big),
    Finset.prod_eq_one (f := fun T => v (xc (A + B) - xc (A + T))), mul_one] at k
  · refine absurd big (not_lt.2 (k ▸ mul_le_one' (v.map_sub_le (rx hR g lS).1 (rx hR g lA).1)
      (Finset.prod_le_one' fun T h => v.map_sub_le (rx hR g S0).1 (rx hR g ?_).1)))
    rwa [map_add, hB, hT T (by simpa using h), add_zero]
  · intro T h
    have t := hT T (by simpa using h)
    refine val_xc_sub_eq_one hR hL g S0 ?_ ?_ ?_ <;> simp only [map_add, map_sub, t, hA, hB, add_zero]
    · rintro rfl; simp at a0
    · intro h
      have := congrArg (l • ·) h
      simp only [smul_add, hQ, add_zero, smul_zero] at this
      exact Q0 (by rw [← ha, mul_smul, two_smul, smul_add, this])
    · simpa using Q0
end EllipticTateModule
end
end
section
set_option linter.unusedSectionVars false
namespace EllipticTateModule.TorsionKernelCardinality
variable {l : ℕ} [Fact l.Prime] {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma card_comp (f g : B →+ B) (hf : Function.Surjective f) :
    Nat.card {x // g (f x) = 0} = Nat.card {y // g y = 0} * Nat.card {x // f x = 0} := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨fun x => (⟨f x, x.2⟩, ⟨x - s (f x), by simp [hs _]⟩),
    fun y => ⟨s y.1 + y.2, by simp [hs _, y.1.2, y.2.2]⟩, fun x => by simp, fun y => by simp [hs _, y.2.2]⟩

lemma card_pow (h : ∀ Q : B, ∃ P, l • P = Q) (n : ℕ) :
    Nat.card {x : B // l ^ n • x = 0} = Nat.card {x : B // l • x = 0} ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, pow_succ _ n, ← ih]
    simpa [mul_smul] using card_comp (B := B) (nsmulAddMonoidHom l) (nsmulAddMonoidHom (l ^ n)) h

structure B1 (l : ℕ) (t : ℕ → B) : Prop where
  succ : ∀ n, l • t (n + 1) = t n
  span : ∀ n P, l ^ n • P = 0 → ∃ c : ℤ, P = c • t n
  free : ∀ n (c : ℤ), c • t n = 0 ↔ (l : ℤ) ^ n ∣ c

lemma ex_t (h : ∀ Q : B, ∃ P, l • P = Q) (hc : Nat.card {x : B // l • x = 0} = l) : ∃ t : ℕ → B, B1 l t := by
  obtain ⟨u, hu⟩ := (isAddCyclic_of_prime_card (α := (nsmulAddMonoidHom l : B →+ B).ker) hc).exists_generator
  have ho : ∀ c : ℤ, c • (u : B) = 0 ↔ (l : ℤ) ∣ c := fun c => by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples hu]
    exact Iff.of_eq (congrArg (fun x : ℕ => (x : ℤ) ∣ c) hc)
  choose s hs using h
  let w : ℕ → B := fun n => s^[n] u
  have ws : ∀ n, l • w (n + 1) = w n := fun n => by simp only [w, Function.iterate_succ_apply', hs]
  have wp : ∀ n, (l : ℤ) ^ n • w n = u := fun n => by
    induction n with
    | zero => simp [w]
    | succ n ih => rw [pow_succ, mul_smul, natCast_zsmul, ws, ih]
  have ts : ∀ n, l • w n = l • l • w (n + 1) := fun n => by rw [ws]
  refine ⟨fun n => l • w n, fun n => (ts n).symm, fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => exact fun P h => ⟨0, by simpa using h⟩
    | succ n ih =>
      intro P h
      obtain ⟨c, hc⟩ := ih (l • P) (by rwa [← mul_smul, ← pow_succ])
      obtain ⟨m, hm⟩ := hu ⟨P - c • w n, by simp [AddMonoidHom.mem_ker, smul_sub, hc, smul_comm l c]⟩
      have : m • (u : B) = P - c • w n := congrArg Subtype.val hm
      exact ⟨c + m * l ^ n, by rw [ws, add_smul, mul_smul, wp, this]; abel⟩
  · induction n with
    | zero => exact fun c => by simp [w, show l • (u : B) = 0 from u.2]
    | succ n ih =>
      intro c
      rw [ws]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨m, rfl⟩ := (ih c).1 (by rw [smul_comm, h, smul_zero])
        rw [mul_comm, mul_smul, wp, ho] at h
        exact pow_succ (l : ℤ) n ▸ mul_dvd_mul_left _ h
      · rintro ⟨m, rfl⟩
        rw [pow_succ, mul_assoc, mul_comm, mul_smul, wp, ho]; exact dvd_mul_right _ _

noncomputable def vl (n : ℕ) (x : ℤ_[l]) : ℕ := (PadicInt.toZModPow n x).val
@[simp] lemma cast_vl_eq_toZModPow (n : ℕ) (x : ℤ_[l]) : (vl n x : ZMod (l ^ n)) = PadicInt.toZModPow n x := by simp [vl]
variable {t : ℕ → B}
lemma B1.key (h : B1 l t) (n : ℕ) (c c' : ℤ) : c • t n = c' • t n ↔ (c : ZMod (l ^ n)) = c' := by
  rw [← sub_eq_zero, ← sub_smul, h.free, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; simp

lemma B1.coord (h : B1 l t) (s : ℕ → B) (h0 : s 0 = 0) (hs : ∀ n, l • s (n + 1) = s n) :
    ∃ x : ℤ_[l], ∀ n, s n = vl n x • t n := by
  have : ∀ n, l ^ n • s n = 0 := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [pow_succ, mul_smul, hs, ih]
  choose c hc using fun n => h.span n _ (this n)
  have d : ∀ n, (l : ℤ) ^ n ∣ c (n + 1) - c n := fun n => by
    rw [← h.free, sub_smul, ← hc, ← h.succ n, smul_comm, ← hc, hs, sub_self]
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub c l d), fun n => ?_⟩
  rw [hc, ← natCast_zsmul, h.key, Int.cast_natCast, cast_vl_eq_toZModPow, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub c l d]

lemma B1.zero (h : B1 l t) : t 0 = 0 := by simpa using (h.free 0 1).2 (by simp)

lemma B1.one (h : B1 l t) {d : ℤ_[l]} (hd : ∀ n, t n = vl n d • t n) : d = 1 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    have := (h.key n 1 (vl n d)).1 (by simpa using hd n)
    simpa using this.symm

lemma B1.quad (h : B1 l t) {d : ℤ_[l]} (F : B →+ B) (hd : ∀ n, F (t n) = vl n d • t n) (a : ℤ) (q : ℕ)
    (hq : ∀ P, F (F P) - a • F P + q • P = 0) : d ^ 2 - a * d + q = 0 :=
  PadicInt.ext_of_toZModPow.1 fun n => by
    have := (h.key n (vl n d * vl n d - a * vl n d + q) 0).1 (by
      simpa [hd, add_smul, sub_smul, mul_smul] using hq (t n))
    simpa [sq] using this

theorem B1.tri (h : B1 l t) {e : ℕ → Fin 2 → A} (he : Bas l e) (r : A →+ B) (hr : ∃ P, l ^ 1 • P = 0 ∧ r P = t 1) :
    ∃ X : GL (Fin 2) ℤ_[l], ∀ (f : A →+ A) (F : B →+ B) (M : GL (Fin 2) ℤ_[l]), (∀ P, r (f P) = F (r P)) →
      Mx l e f M.val → (X * M * X⁻¹).val 1 0 = 0 ∧ ∀ n, F (t n) = vl n ((X * M * X⁻¹).val 1 1) • t n := by
  choose c hc using fun j => h.coord (fun n => r (e n j)) (by simp [he.zero]) fun n => by rw [← map_nsmul, he.succ]
  obtain ⟨P, hP, hr⟩ := hr
  obtain ⟨m, rfl⟩ := he.span 1 P hP
  have u : IsUnit (!![(m 1 : ℤ_[l]), -m 0; c 0, c 1]).det := by
    have := (h.key 1 (m 0 * vl 1 (c 0) + m 1 * vl 1 (c 1)) 1).1 (by simpa [hc, add_smul, mul_smul] using hr)
    have k : (m 1 * c 1 + m 0 * c 0 - 1 : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, add_comm]; simpa using this
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p] at k
    simpa [Matrix.det_fin_two] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (neg_mem k)
  refine ⟨Matrix.GeneralLinearGroup.mk'' _ u, fun f F M hf hM => ?_⟩
  replace hM : ∀ n j, f (e n j) = ∑ i, vl n (M.val i j) • e n i := hM
  set X := Matrix.GeneralLinearGroup.mk'' _ u
  obtain ⟨d, hd⟩ := h.coord (fun n => F (t n)) (by simp [h.zero]) fun n => by rw [← map_nsmul, h.succ]
  have row : ∀ j, (X.val * M.val) 1 j = d * X.val 1 j := fun j => PadicInt.ext_of_toZModPow.1 fun n => by
    have := (h.key n (vl n (M.val 0 j) * vl n (c 0) + vl n (M.val 1 j) * vl n (c 1)) (vl n (c j) * vl n d)).1 (by
      simpa [hM n j, hc, hd, add_smul, mul_smul] using hf (e n j))
    have x : ∀ j, X.val 1 j = c j := fun j => by fin_cases j <;> rfl
    simpa [Matrix.mul_apply, x, mul_comm] using this
  have : ∀ j, (X * M * X⁻¹).val 1 j = d * (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) 1 j := fun j => by
    rw [← X.mul_inv, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    simp only [row, mul_assoc]
  simpa [this] using hd
end EllipticTateModule.TorsionKernelCardinality
end
