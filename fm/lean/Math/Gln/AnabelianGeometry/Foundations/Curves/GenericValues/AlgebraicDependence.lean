import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.UnitOfPlace
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.AlgebraicDependence

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem key_double_sum_eq_sum_finProdFinEquiv (t e : C.F) (n N : ℕ) (c : ℕ → ℕ → Ω) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N + 1), c i j • (t ^ j * e ^ i) =
      ∑ k : Fin ((n + 1) * (N + 1)), c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 •
        (t ^ ((finProdFinEquiv.symm k).2 : ℕ) * e ^ ((finProdFinEquiv.symm k).1 : ℕ)) := by
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun ij : Fin (n + 1) × Fin (N + 1) => c ij.1 ij.2 • (t ^ (ij.2 : ℕ) * e ^ (ij.1 : ℕ))) _
    (fun ij => by simp), Fintype.sum_prod_type, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_range _

theorem exists_polynomial_relation_coeff_mem (hF : B.IsFunField Ω C.F) (L : IntermediateField K Ω)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    {t e : C.F} (ht : t ∈ C.FunctionSubfieldOver L) (he : e ∈ C.FunctionSubfieldOver L) (htc : t ∉ Set.range (algebraMap Ω C.F)) :
    ∃ (n : ℕ) (q : ℕ → Polynomial Ω), (∀ i j, (q i).coeff j ∈ L) ∧ (∃ i ≤ n, q i ≠ 0) ∧
      ∑ i ∈ Finset.range (n + 1), aeval t (q i) * e ^ i = 0 := by
  obtain ⟨n, p, ⟨i0, hi0, hp0⟩, hsum⟩ := PadicSections.G.CurveTranscendenceDegree.dep hF (PadicSections.G.CurveTranscendenceDegree.transc hF htc) e
  set N := ∑ i ∈ Finset.range (n + 1), (p i).natDegree with hN
  have hdeg : ∀ i ∈ Finset.range (n + 1), (p i).natDegree < N + 1 := fun i hi =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => (p i).natDegree)
      (fun _ _ => Nat.zero_le _) hi)
  have hi0r : i0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi0)
  have hsum' : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N + 1),
      (p i).coeff j • (t ^ j * e ^ i) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [aeval_eq_sum_range' (hdeg i hi), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (smul_mul_assoc _ _ _).symm
  rw [key_double_sum_eq_sum_finProdFinEquiv] at hsum'
  set c0 := (p i0).coeff (p i0).natDegree with hc0
  have hyp375 : c0 ≠ 0 := by
    rw [hc0, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.2 hp0
  obtain ⟨π, hπ⟩ : ∃ π : Module.Dual L Ω, π c0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hyp375 ((Module.forall_dual_apply_eq_zero_iff L c0).1 hcon)
  have hx : ∀ k : Fin ((n + 1) * (N + 1)),
      t ^ ((finProdFinEquiv.symm k).2 : ℕ) * e ^ ((finProdFinEquiv.symm k).1 : ℕ) ∈ C.FunctionSubfieldOver L :=
    fun k => mul_mem (pow_mem ht _) (pow_mem he _)
  have h2 := hLD π _ _ _ hx hsum'
  have h3 := h2
  rw [← key_double_sum_eq_sum_finProdFinEquiv C t e n N (fun i j => ((π ((p i).coeff j) : L) : Ω))] at h3
  refine ⟨n, fun i => ∑ j ∈ Finset.range (N + 1), monomial j ((π ((p i).coeff j) : L) : Ω),
    ?_, ⟨i0, hi0, ?_⟩, ?_⟩
  · intro i j
    rw [Polynomial.finsetSum_coeff]
    refine IntermediateField.sum_mem _ fun j' _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (π _).2
    · exact IntermediateField.zero_mem _
  · intro h0
    have h4 := congrArg (fun q : Polynomial Ω => q.coeff (p i0).natDegree) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Finset.sum_ite_eq', Finset.mem_range.2 (hdeg i0 hi0r), if_true] at h4
    exact hπ (by exact_mod_cast h4)
  · rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial, Algebra.smul_def, mul_assoc]

end Cv

end PadicSections.G.ThetaVarieties
