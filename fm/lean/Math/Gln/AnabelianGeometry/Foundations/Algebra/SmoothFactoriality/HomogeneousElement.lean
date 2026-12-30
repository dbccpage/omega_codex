import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
open Classical MvPolynomial Algebra

namespace PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff

variable {k : Type} [Field k] {d : ℕ}

theorem eval₂_finSuccEquiv {D : Type} [CommRing D] (φ : MvPolynomial (Fin d) k →+* D) (y0 : D)
    (p : MvPolynomial (Fin (d + 1)) k) :
    Polynomial.eval₂ φ y0 (finSuccEquiv k d p) =
      eval₂ (φ.comp C) (Fin.cases y0 (fun i => φ (X i))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, eval₂_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, eval₂_mul, eval₂_X]
    congr 1
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]
    | succ j => simp [finSuccEquiv_X_succ]

theorem hc_monomial (α : Fin (d + 1) →₀ ℕ) (c : k) (e : ℕ) :
    homogeneousComponent e (monomial α c) = if α.degree = e then monomial α c else 0 := by
  ext β
  rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent]
  by_cases h1 : β.degree = e
  · rw [if_pos h1]
    by_cases h2 : α.degree = e
    · rw [if_pos h2]
    · rw [if_neg h2, CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
      rintro rfl; exact h2 h1
  · rw [if_neg h1]
    by_cases h2 : α.degree = e
    · rw [if_pos h2, CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
      rintro rfl; exact h1 h2
    · rw [if_neg h2, CompatibilityTheory.MvPolynomial.coeff_zero]

theorem coeff_aeval_C_mul_X_eq_homogeneousComponent₂ {C' : Type} [CommRing C'] [Algebra k C'] (y : Fin (d + 1) → C')
    (Q : MvPolynomial (Fin (d + 1)) k) (e : ℕ) :
    Polynomial.coeff (aeval (fun i => Polynomial.C (y i) * Polynomial.X) Q) e =
      aeval y (homogeneousComponent e Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [aeval_monomial, hc_monomial]
    have h1 : (α.prod fun i n => (Polynomial.C (y i) * Polynomial.X) ^ n) =
        Polynomial.C (α.prod fun i n => y i ^ n) * Polynomial.X ^ (α.degree) := by
      simp only [mul_pow, ← map_pow, Finsupp.prod]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [h1, Polynomial.algebraMap_apply, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h2 h3 h3
    · rw [aeval_monomial]
    · exact absurd h2.symm h3
    · exact absurd h3.symm h2
    · simp
  | add p q hp hq => simp [hp, hq]

theorem exists_homog (P' : Ideal (MvPolynomial (Fin (d + 1)) k)) [hP : P'.IsPrime]
    (F : MvPolynomial (Fin (d + 1)) k) (hF : F ∈ P') (hmon : (finSuccEquiv k d F).Monic)
    (h : MvPolynomial (Fin d) k) (hh0 : h ≠ 0) (hhP : rename Fin.succ h ∈ P') :
    ∃ (G : MvPolynomial (Fin (d + 1)) k) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ G ∈ P' := by
  let C' := MvPolynomial (Fin (d + 1)) k ⧸ P'
  let y : Fin (d + 1) → C' := fun i => Ideal.Quotient.mk P' (X i)
  have hy : ∀ p, aeval y p = Ideal.Quotient.mk P' p := by
    intro p
    have : (aeval y : MvPolynomial (Fin (d + 1)) k →ₐ[k] C') = Ideal.Quotient.mkₐ k P' :=
      algHom_ext (fun i => by rw [aeval_X]; rfl)
    exact congrArg (fun f : MvPolynomial (Fin (d + 1)) k →ₐ[k] C' => f p) this
  let y' : Fin d → C' := fun i => y i.succ
  let D := Algebra.adjoin k (Set.range y')
  let φ : MvPolynomial (Fin d) k →+* D :=
    (aeval (fun i => (⟨y' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : D))).toRingHom
  have hφ : ∀ p, ((φ p : D) : C') = aeval y' p := by
    intro p
    show (D.val.comp (aeval (fun i => (⟨y' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : D)))) p = _
    rw [MvPolynomial.comp_aeval]
    rfl
  have hint0 : IsIntegral D (y 0) := by
    refine ⟨(finSuccEquiv k d F).map φ, hmon.map φ, ?_⟩
    rw [Polynomial.eval₂_map, eval₂_finSuccEquiv]
    have e1 : ((algebraMap D C').comp φ).comp C = algebraMap k C' := by
      ext c; simp [hφ]
    have e2 : (Fin.cases (y 0) (fun i => ((algebraMap D C').comp φ) (X i)) : Fin (d + 1) → C') = y := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp [hφ, y']
    rw [e1, e2, ← aeval_def, hy, Ideal.Quotient.eq_zero_iff_mem.2 hF]
  have hint : Algebra.IsIntegral D C' := by
    constructor
    intro c
    have hle : Algebra.adjoin k (Set.range y) ≤ (integralClosure D C').restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact hint0
      | succ j => exact isIntegral_algebraMap (x := (⟨y' j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : D))
    have hc : c ∈ Algebra.adjoin k (Set.range y) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨p, hy p⟩
    exact hle hc
  haveI : Algebra.IsAlgebraic D C' := Algebra.IsIntegral.isAlgebraic
  have htr : trdeg k C' < d := by
    by_contra hge
    push Not at hge
    have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y' (by simpa using hge)
    have h2 : aeval y' h = 0 := by
      have : aeval y' h = aeval y (rename Fin.succ h) := by rw [aeval_rename]; rfl
      rw [this, hy, Ideal.Quotient.eq_zero_iff_mem.2 hhP]
    exact hh0 (hb.1 (by rw [h2, map_zero]))
  have htrX : trdeg k (Polynomial C') = trdeg k C' + 1 := by
    rw [← trdeg_add_eq k C' (A := Polynomial C'), Polynomial.trdeg_of_isDomain]
  let w : Fin (d + 1) → Polynomial C' := fun i => Polynomial.C (y i) * Polynomial.X
  have hdep : ¬ AlgebraicIndependent k w := by
    intro hw
    have h1 := hw.cardinalMk_le_trdeg
    rw [htrX, Cardinal.mk_fin] at h1
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (htr.trans (Cardinal.natCast_lt_aleph0 (n := d)))
    rw [hm] at htr h1
    norm_cast at htr h1
    omega
  obtain ⟨Q, hQ, hQ0⟩ : ∃ Q, aeval w Q = 0 ∧ Q ≠ 0 := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hdep
    push Not at hdep
    exact hdep
  obtain ⟨e, he⟩ : ∃ e, homogeneousComponent e Q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQ0
    rw [← sum_homogeneousComponent Q]
    simp [hall]
  refine ⟨homogeneousComponent e Q, e, he, homogeneousComponent_isHomogeneous e Q, ?_⟩
  have := coeff_aeval_C_mul_X_eq_homogeneousComponent₂ y Q e
  rw [hQ, Polynomial.coeff_zero, hy] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm

end PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff
