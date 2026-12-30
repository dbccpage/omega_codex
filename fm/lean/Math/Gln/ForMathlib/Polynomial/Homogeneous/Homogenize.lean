import Gln.ForMathlib.Field.Adjoin
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ForMathlib.Polynomial.Homogeneous.Basic
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree

namespace MvPolynomial

theorem IsHomogeneous.of_support_subset {σ R S : Type*} [CommSemiring R] [CommSemiring S] {d : ℕ}
    {f : MvPolynomial σ R} {g : MvPolynomial σ S} (hf : f.IsHomogeneous d)
    (subset : g.support ⊆ f.support) : g.IsHomogeneous d :=
  fun _ ne => hf (mem_support_iff.1 (subset (mem_support_iff.2 ne)))

variable {R A ι τ : Type*} [CommRing R] [CommRing A]

noncomputable def homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)

theorem isHomogeneous_homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    (homogenize b T e f).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] using
    (isHomogeneous_X_pow b (e - i)).mul
      ((homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := T))

section Value

variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}

theorem aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [_root_.funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]

theorem eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy

variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]

theorem aeval_homogenize_of_ne_zero (degree_le : f.totalDegree ≤ e) {y : ι → K} (hy : y b ≠ 0) :
    aeval y (homogenize b T e f) = y b ^ e * aeval (fun l ↦ y (T l) / y b) f :=
  aeval_homogenize degree_le fun _ ↦ (div_mul_cancel₀ _ hy).symm

theorem aeval_div_eq_zero_of_forall_isHomogeneous {x : ι → K} {y : ι → L} (hx : x b ≠ 0)
    (hy : y b ≠ 0)
    (relations : ∀ (a : MvPolynomial ι R) e, a.IsHomogeneous e → aeval x a = 0 → aeval y a = 0)
    {p : MvPolynomial ι R} (hp : aeval (fun i ↦ x i / x b) p = 0) :
    aeval (fun i ↦ y i / y b) p = 0 := by
  have zero : aeval y (homogenize b id p.totalDegree p) = 0 :=
    relations _ _ (isHomogeneous_homogenize ..)
      (by simp [aeval_homogenize_of_ne_zero le_rfl hx, hp])
  simpa [aeval_homogenize_of_ne_zero le_rfl hy, hy] using zero

end Value

noncomputable def dehomogenize : MvPolynomial (Option τ) R →ₐ[R] MvPolynomial τ R :=
  aeval fun o => o.elim 1 X

theorem aeval_dehomogenize [Algebra R A] {x : Option τ → A} (one : x none = 1)
    (H : MvPolynomial (Option τ) R) : aeval (x ∘ some) (dehomogenize H) = aeval x H := by
  rw [dehomogenize, comp_aeval_apply]
  congr 2 with (_ | i) <;> simp [one]

theorem IsHomogeneous.aeval_div_dehomogenize {L : Type*} [Field L] [Algebra R L]
    {H : MvPolynomial (Option τ) R} {d : ℕ} (hH : H.IsHomogeneous d) {y : Option τ → L}
    (hy : y none ≠ 0) :
    MvPolynomial.aeval (fun i => y (some i) / y none) (dehomogenize H) =
      MvPolynomial.aeval y H / y none ^ d :=
  (aeval_dehomogenize (x := fun o => y o / y none) (div_self hy) H).trans (hH.aeval_div y _)

theorem dehomogenize_monomial (ν : Option τ →₀ ℕ) (r : R) :
    dehomogenize (monomial ν r) = monomial ν.some r := by
  rw [dehomogenize, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ ↦ pow_add _]
  simp [monomial_eq]

theorem map_dehomogenize (φ : R →+* A) (H : MvPolynomial (Option τ) R) :
    map φ (dehomogenize H) = dehomogenize (map φ H) := by
  induction H using induction_on' <;> simp [*, dehomogenize_monomial]

theorem exists_dehomogenize_eq {p : MvPolynomial τ R} {d : ℕ} (hp : p.totalDegree ≤ d) :
    ∃ H : MvPolynomial (Option τ) R, H.IsHomogeneous d ∧ dehomogenize H = p := by
  refine ⟨homogenize none some d p, isHomogeneous_homogenize .., ?_⟩
  rw [dehomogenize, aeval_homogenize hp (x := X)] <;> simp

theorem IsHomogeneous.totalDegree_dehomogenize_le {H : MvPolynomial (Option τ) R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (dehomogenize H).totalDegree ≤ d := by
  have linear : ∀ o : Option τ, (o.elim 1 X : MvPolynomial τ R).totalDegree ≤ 1 :=
    Option.forall.2 ⟨by simp, fun j ↦ (isHomogeneous_X R j).totalDegree_le⟩
  grw [dehomogenize, totalDegree_aeval_le_mul linear, hH.totalDegree_le, mul_one]

theorem _root_.Finsupp.optionElim_sub_degree_some {a : Option τ →₀ ℕ} {d : ℕ}
    (ha : a.weight 1 = d) : a.some.optionElim (d - a.some.degree) = a := by
  have degree_eq : a none + a.some.degree = d := by
    rw [← ha, Finsupp.weight_apply, Finsupp.sum_option_index _ _ (by simp) (by simp)]
    simp [Finsupp.degree_apply, Finsupp.sum]
  rw [← degree_eq, Nat.add_sub_cancel, a.optionElim_some]

theorem IsHomogeneous.coeff_dehomogenize {H : MvPolynomial (Option τ) R} {d : ℕ}
    (hH : H.IsHomogeneous d) (μ : τ →₀ ℕ) :
    (dehomogenize H).coeff μ = H.coeff (μ.optionElim (d - μ.degree)) := by
  classical
  induction hH using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | monomial a r weight_eq =>
    have same : a.some = μ ↔ a = μ.optionElim (d - μ.degree) :=
      ⟨fun eq ↦ by rw [← eq, Finsupp.optionElim_sub_degree_some weight_eq], fun eq ↦ by simp [eq]⟩
    simp only [dehomogenize_monomial, coeff_monomial, same]

theorem IsHomogeneous.dehomogenize_ne_zero {H : MvPolynomial (Option τ) R} {d : ℕ}
    (hH : H.IsHomogeneous d) (ne : H ≠ 0) : dehomogenize H ≠ 0 := by
  obtain ⟨a, ha⟩ := CompatibilityTheory.MvPolynomial.exists_coeff_ne_zero ne
  refine CompatibilityTheory.MvPolynomial.ne_zero_iff.2 ⟨a.some, ?_⟩
  rwa [hH.coeff_dehomogenize, Finsupp.optionElim_sub_degree_some (hH ha)]

end MvPolynomial
