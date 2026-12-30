import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsStatements

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

def CharpolyCoeffPolynomial : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ [Module.Finite (IntermediateField.adjoin k₁ {z}) L], ∀ y : L,
      y ∈ adjoinIntegralClosure (k₁ := k₁) z → ∀ i, ∃ P : Polynomial k₁,
        (((LinearMap.charpoly (Algebra.lmul (IntermediateField.adjoin k₁ {z}) L y)).coeff i :
          IntermediateField.adjoin k₁ {z}) : L) = Polynomial.aeval z P

theorem GrdNineACoord_interp {k K : Type} [Field k] [Infinite k] [Field K] [Algebra k K] {r : ℕ}
    (R : Submodule k K) (F : MvPolynomial (Fin r) K)
    (hF : ∀ t : Fin r → k, eval (fun i => algebraMap k K (t i)) F ∈ R) :
    ∀ μ, coeff μ F ∈ R := by
  classical
  intro μ
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 (fun ℓ => ?_)
  set G : MvPolynomial (Fin r) k := ∑ ν ∈ F.support, monomial ν (ℓ (R.mkQ (coeff ν F))) with hG
  have hGe : ∀ t, eval t G = 0 := by
    intro t
    have h1 := hF t
    rw [← Submodule.Quotient.mk_eq_zero] at h1
    have h2 := congrArg ℓ h1
    rw [map_zero] at h2
    rw [← h2, hG, map_sum, CompatibilityTheory.MvPolynomial.eval_eq]
    show _ = ℓ (R.mkQ _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [eval_monomial, Finsupp.prod]
    have h3 : coeff ν F * ∏ i ∈ ν.support, algebraMap k K (t i) ^ ν i =
        (∏ i ∈ ν.support, t i ^ ν i) • coeff ν F := by
      rw [Algebra.smul_def, map_prod, mul_comm]
      simp only [map_pow]
    rw [h3, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hG0 : G = 0 := MvPolynomial.funext (fun t => by rw [hGe t, map_zero])
  by_cases hμ : μ ∈ F.support
  · have := congrArg (coeff μ) hG0
    rw [hG, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero, Finset.sum_eq_single μ] at this
    · simpa using this
    · intro b _ hb; rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hb]
    · intro h; exact absurd hμ h
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hμ, Submodule.Quotient.mk_zero, map_zero]

theorem GrdNineACoord_of_pol (hP : CharpolyCoeffPolynomial) : CharpolyCoeffInCoordinates := by
  intro k₁ L _ _ _ p z hS _ U hU hUA
  classical
  have : IsAlgClosed k₁ := hS.1
  set K := IntermediateField.adjoin k₁ {z}
  set bU := Module.finBasis k₁ U
  set r := Module.finrank k₁ U
  set φ : (Fin r → k₁) ≃ₗ[k₁] U := bU.equivFun.symm
  set Φ : (Fin r → K) →ₗ[K] Module.End K L :=
    (Pi.basisFun K (Fin r)).constr K (fun j => Algebra.lmul K L (bU j : L))
  set C : ℕ → MvPolynomial (Fin r) K :=
    fun i => (LinearMap.polyCharpoly Φ (Pi.basisFun K (Fin r))).coeff i with hCdef
  have hΦ : ∀ t : Fin r → k₁, Φ (fun j => algebraMap k₁ K (t j)) = Algebra.lmul K L (φ t : L) := by
    intro t
    rw [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    simp only [LinearEquiv.refl_apply, φ, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
      Submodule.coe_smul, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← algebraMap_smul K (t j) (bU j : L), map_smul]
  have hcoef : ∀ (t : Fin r → k₁) i, (LinearMap.charpoly (Algebra.lmul K L (φ t : L))).coeff i =
      eval (fun j => algebraMap k₁ K (t j)) (C i) := by
    intro t i
    rw [← hΦ, ← LinearMap.polyCharpoly_coeff_eval Φ (Pi.basisFun K (Fin r))]
    congr 1
  have hhom : ∀ i, (C i).IsHomogeneous (Module.finrank K L - i) := by
    intro i
    by_cases hi : i ≤ Module.finrank K L
    · exact LinearMap.polyCharpoly_coeff_isHomogeneous Φ _ i _ (by omega)
    · have : C i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [LinearMap.polyCharpoly_natDegree]; omega
      rw [this]; exact isHomogeneous_zero _ _ _
  set zK : K := IntermediateField.AdjoinSimple.gen k₁ z with hzK
  have hzL : (zK : L) = z := IntermediateField.AdjoinSimple.algebraMap_gen k₁ z
  have haev : ∀ P : Polynomial k₁, ((Polynomial.aeval zK P : K) : L) = Polynomial.aeval z P := by
    intro P
    rw [← hzL]
    exact (Polynomial.aeval_algHom_apply K.val zK P).symm
  set R : Submodule k₁ K := Subalgebra.toSubmodule (Polynomial.aeval zK).range
  have hval : ∀ i (t : Fin r → k₁), eval (fun j => algebraMap k₁ K (t j)) (C i) ∈ R := by
    intro i t
    obtain ⟨P, hPe⟩ := hP k₁ L p z hS (φ t : L) (hUA _ (φ t).2) i
    rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range]
    refine ⟨P, Subtype.val_injective ?_⟩
    rw [← hcoef t i]
    exact (haev P).trans hPe.symm
  have hex : ∀ i μ, ∃ P : Polynomial k₁, Polynomial.aeval zK P = coeff μ (C i) := by
    intro i μ
    have := GrdNineACoord_interp R (C i) (hval i) μ
    rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at this
    exact this
  choose Pc hPc using hex
  set D : ℕ := (Finset.range (Module.finrank K L + 1)).sup
    (fun i => (C i).support.sup (fun μ => (Pc i μ).natDegree)) + 1 with hD
  refine ⟨r, φ, D, fun i n => ∑ μ ∈ (C i).support, monomial μ ((Pc i μ).coeff n), ?_, ?_⟩
  · intro i n
    apply IsHomogeneous.sum
    intro μ hμ
    apply isHomogeneous_monomial
    have := hhom i (CompatibilityTheory.MvPolynomial.mem_support_iff.1 hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  · intro t i
    have hdeg : ∀ μ ∈ (C i).support, (Pc i μ).natDegree < D := by
      intro μ hμ
      by_cases hi : i ≤ Module.finrank K L
      · have h1 : (Pc i μ).natDegree ≤ (C i).support.sup (fun μ => (Pc i μ).natDegree) :=
          Finset.le_sup (f := fun μ => (Pc i μ).natDegree) hμ
        have h2 : (C i).support.sup (fun μ => (Pc i μ).natDegree) ≤ D - 1 := by
          rw [hD, Nat.add_sub_cancel]
          exact Finset.le_sup (f := fun i => (C i).support.sup (fun μ => (Pc i μ).natDegree))
            (Finset.mem_range.2 (by omega))
        omega
      · have : C i = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [LinearMap.polyCharpoly_natDegree]; omega
        rw [this] at hμ; simp at hμ
    have hprod : ∀ μ : Fin r →₀ ℕ, (((∏ j ∈ μ.support, algebraMap k₁ K (t j) ^ μ j : K)) : L) =
        algebraMap k₁ L (∏ j ∈ μ.support, t j ^ μ j) := by
      intro μ
      show algebraMap K L _ = _
      rw [map_prod, map_prod]
      simp only [map_pow, ← IsScalarTower.algebraMap_apply]
    calc (((LinearMap.charpoly (Algebra.lmul K L (φ t : L))).coeff i : K) : L)
        = ∑ μ ∈ (C i).support, Polynomial.aeval z (Pc i μ) *
            algebraMap k₁ L (∏ j ∈ μ.support, t j ^ μ j) := by
          rw [hcoef t i, CompatibilityTheory.MvPolynomial.eval_eq]
          show algebraMap K L _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl (fun μ _ => ?_)
          rw [map_mul, ← hPc]
          exact congrArg₂ (· * ·) (haev _) (hprod μ)
      _ = ∑ μ ∈ (C i).support, ∑ n ∈ Finset.range D,
            algebraMap k₁ L ((Pc i μ).coeff n * ∏ j ∈ μ.support, t j ^ μ j) * z ^ n := by
          refine Finset.sum_congr rfl (fun μ hμ => ?_)
          rw [Polynomial.aeval_eq_sum_range' (hdeg μ hμ), Finset.sum_mul]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Algebra.smul_def, map_mul]
          ring
      _ = ∑ n ∈ Finset.range D, ∑ μ ∈ (C i).support,
            algebraMap k₁ L ((Pc i μ).coeff n * ∏ j ∈ μ.support, t j ^ μ j) * z ^ n :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun μ _ => ?_)
          rw [eval_monomial, Finsupp.prod]

end G
end PadicSections
