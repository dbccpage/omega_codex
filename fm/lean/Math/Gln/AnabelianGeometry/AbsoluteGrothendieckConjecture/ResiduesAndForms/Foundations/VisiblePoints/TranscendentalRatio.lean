import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Curve

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem uniq_dim_le_one_of_trdeg {K : Type} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (htr : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ p) ≤ 1) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 := by
  obtain ⟨s, -, g, hg, hgi⟩ :=
    exists_integral_inj_algHom_of_quotient p (Ideal.IsPrime.ne_top inferInstance)
  have hind : AlgebraicIndependent K (fun i => g (X i)) := by
    have hcomp : g = aeval (fun i => g (X i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    rw [algebraicIndependent_iff_injective_aeval, ← hcomp]
    exact hg
  have hs : s ≤ 1 := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans htr
  rcases Nat.lt_or_ge s 1 with h0 | h1
  · obtain rfl : s = 0 := by omega
    haveI := curve_integral_of_fin0 g hgi
    have hF : IsField (MvPolynomial (Fin n) K ⧸ p) :=
      isField_of_isIntegral_of_isField' (Field.toIsField K)
    rw [ringKrullDim_eq_zero_of_isField hF]
    exact zero_le_one
  · obtain rfl : s = 1 := by omega
    haveI : Ring.KrullDimLE 1 (MvPolynomial (Fin 1) K) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_mvPolynomial_fin_one]; rfl
    have hnf : ¬ IsField (MvPolynomial (Fin 1) K) := by
      intro hF
      have := ringKrullDim_eq_zero_of_isField hF
      rw [ringKrullDim_mvPolynomial_fin_one] at this
      exact one_ne_zero this
    rw [curve_dim_one_of_integral hnf g.toRingHom hg hgi]

theorem uniq_alg_of_ratio {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    {x y : A} (hx : x ≠ 0)
    (hr : IsAlgebraic K (algebraMap A (FractionRing A) y / algebraMap A (FractionRing A) x)) :
    IsAlgebraic (Algebra.adjoin K {x}) y := by
  obtain ⟨q, hq0, hq⟩ := hr
  set L := FractionRing A
  set ι := algebraMap A L
  set r := ι y / ι x with hrdef
  set m := q.natDegree with hm
  have hxR : x ∈ Algebra.adjoin K {x} := Algebra.self_mem_adjoin_singleton K x
  let c : ℕ → Algebra.adjoin K {x} := fun i =>
    ⟨algebraMap K A (q.coeff i) * x ^ (m - i),
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hxR _)⟩
  let Q : Polynomial (Algebra.adjoin K {x}) :=
    ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (c i)
  have hQm : Q.coeff m = c m := by
    simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.self_mem_range_succ m) h
  have hcm : c m ≠ 0 := by
    intro h
    have h2 := congrArg Subtype.val h
    simp only [c, Nat.sub_self, pow_zero, mul_one, ZeroMemClass.coe_zero] at h2
    have h3 : q.coeff m = 0 := (algebraMap K A).injective (by rw [h2, map_zero])
    exact hq0 (Polynomial.leadingCoeff_eq_zero.mp h3)
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hcm
    rw [← hQm, h, Polynomial.coeff_zero]
  have hιx : ι x ≠ 0 := by
    intro h
    exact hx (IsFractionRing.injective A L (by rw [h, map_zero]))
  have hιy : ι y = r * ι x := by
    rw [hrdef, div_mul_cancel₀ _ hιx]
  have key : ι (Polynomial.aeval y Q) = ι x ^ m * Polynomial.aeval r q := by
    rw [Polynomial.aeval_eq_sum_range (p := q), Finset.mul_sum]
    simp only [Q, map_sum, Polynomial.aeval_monomial]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : ι x ^ m = ι x ^ (m - i) * ι x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    have hc : algebraMap (Algebra.adjoin K {x}) A (c i) = algebraMap K A (q.coeff i) * x ^ (m - i) :=
      rfl
    rw [hpow, Algebra.smul_def, map_mul, hc, map_mul, map_pow, map_pow, hιy,
      ← IsScalarTower.algebraMap_apply K A L]
    ring
  refine ⟨Q, hQ0, ?_⟩
  apply IsFractionRing.injective A L
  rw [key, hq, mul_zero, map_zero]

theorem uniq_isAlgebraic_quot {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    [p.IsPrime] (R : Subalgebra K (MvPolynomial (Fin n) K ⧸ p))
    (hX : ∀ j, IsAlgebraic R (Ideal.Quotient.mk p (X j))) :
    Algebra.IsAlgebraic R (MvPolynomial (Fin n) K ⧸ p) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk p (C a) = algebraMap R (MvPolynomial (Fin n) K ⧸ p)
        (algebraMap K R a) := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  | add P Q hP hQ => rw [map_add]; exact hP.add hQ
  | mul_X P j hP => rw [map_mul]; exact hP.mul (hX j)

theorem uniq_dim_trans (K : Type) [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (hp : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 2) :
    ∃ l j, (MvPolynomial.X l : MvPolynomial (Fin n) K) ∉ p ∧
      Transcendental K
        (algebraMap (MvPolynomial (Fin n) K ⧸ p) (FractionRing (MvPolynomial (Fin n) K ⧸ p))
            (Ideal.Quotient.mk p (MvPolynomial.X j)) /
          algebraMap (MvPolynomial (Fin n) K ⧸ p) (FractionRing (MvPolynomial (Fin n) K ⧸ p))
            (Ideal.Quotient.mk p (MvPolynomial.X l))) := by
  by_contra hcon
  push_neg at hcon
  have htr : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ p) ≤ 1 := by
    by_cases hall : ∀ l, (X l : MvPolynomial (Fin n) K) ∈ p
    · haveI : Algebra.IsAlgebraic (⊥ : Subalgebra K (MvPolynomial (Fin n) K ⧸ p))
          (MvPolynomial (Fin n) K ⧸ p) := uniq_isAlgebraic_quot p ⊥ fun j => by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hall j)]
        exact isAlgebraic_zero
      haveI : Algebra.IsAlgebraic K (MvPolynomial (Fin n) K ⧸ p) := by
        exact ⟨fun a => Subalgebra.isAlgebraic_of_isAlgebraic_bot (Algebra.IsAlgebraic.isAlgebraic a)⟩
      rw [trdeg_eq_zero]
      exact zero_le_one
    · push_neg at hall
      obtain ⟨l, hl⟩ := hall
      have hxl : Ideal.Quotient.mk p (X l) ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hl
      haveI := uniq_isAlgebraic_quot p (Algebra.adjoin K {Ideal.Quotient.mk p (X l)})
        fun j => uniq_alg_of_ratio hxl (not_not.mp (hcon l j hl))
      have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := K) (A := MvPolynomial (Fin n) K ⧸ p)
        (s := {Ideal.Quotient.mk p (X l)})
      rwa [Cardinal.mk_singleton] at h1
  have h2 := uniq_dim_le_one_of_trdeg p htr
  rw [hp] at h2
  exact absurd h2 (by decide)

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
