import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Tsen.FormsOnSubspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Tsen.DegreeFiltration

namespace AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
noncomputable section
section
variable {k M : Type} [Field k] [Field M] [Algebra k M] [Algebra (RatFunc k) M] [IsScalarTower k (RatFunc k) M]

theorem algebraMap_ratFunc_polynomial_eq_aeval (q : Polynomial k) : algebraMap (RatFunc k) M (algebraMap (Polynomial k) (RatFunc k) q) =
    Polynomial.aeval (algebraMap (RatFunc k) M RatFunc.X) q := by
  rw [Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem exists_common_denominator_powersSpanDegreeLe {μ : Type} [Fintype μ] (b : Module.Basis μ (RatFunc k) M) (U : Submodule k M) (hU : U.FG) :
    ∃ (h : M) (r : ℕ), h ≠ 0 ∧ ∀ u ∈ U,
      h * u ∈ powersSpanDegreeLe k (algebraMap (RatFunc k) M RatFunc.X) r * Submodule.span k (Set.range b) := by
  obtain ⟨n, w, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hU
  obtain ⟨h, hh⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial k))
    fun q : Fin n × μ => b.repr (w q.1) q.2
  choose g hg using hh
  refine ⟨algebraMap (RatFunc k) M (algebraMap (Polynomial k) (RatFunc k) h),
    Finset.univ.sup fun q : Fin n × μ => (g q).natDegree, ?_, ?_⟩
  · rw [map_ne_zero]
    exact RatFunc.algebraMap_ne_zero (nonZeroDivisors.coe_ne_zero h)
  · intro u hu
    rw [← LinearMap.mulLeft_apply k _ u, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ hu
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← b.sum_repr (w i), Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    have h1 := hg (i, l)
    rw [Algebra.smul_def] at h1
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, ← h1, algebraMap_ratFunc_polynomial_eq_aeval]
    exact Submodule.mul_mem_mul (P_aeval _ _ _
      (Finset.le_sup (f := fun q : Fin n × μ => (g q).natDegree) (Finset.mem_univ _)))
      (Submodule.subset_span ⟨l, rfl⟩)

theorem linearIndependent_X_pow_mul_basis {μ : Type} (b : Module.Basis μ (RatFunc k) M) (n : ℕ) :
    LinearIndependent k fun q : Fin n × μ => algebraMap (RatFunc k) M RatFunc.X ^ (q.1 : ℕ) * b q.2 := by
  have h1 : LinearIndependent k fun s : ℕ => (RatFunc.X : RatFunc k) ^ s := by
    have h := (Polynomial.basisMonomials k).linearIndependent.map'
      (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap
      (LinearMap.ker_eq_bot.2 (RatFunc.algebraMap_injective k))
    have h3 : (fun s : ℕ => (RatFunc.X : RatFunc k) ^ s) =
        (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap ∘ Polynomial.basisMonomials k := by
      funext s
      simp [← Polynomial.X_pow_eq_monomial]
    rw [h3]
    exact h
  have h2 := linearIndependent_smul (h1.comp (fun s : Fin n => (s : ℕ)) Fin.val_injective) b.linearIndependent
  simpa [Algebra.smul_def] using h2

theorem tsen_exists_common_zero_of_isHomogeneous (h0 : TsenBaseNontrivialSolution) [IsAlgClosed k] [FiniteDimensional (RatFunc k) M] {ι σ : Type} [Fintype ι]
    [Fintype σ] (e : ℕ) (f : ι → MvPolynomial σ M) (he : 0 < e) (hc : e * Fintype.card ι < Fintype.card σ)
    (hf : ∀ i : ι, (f i).IsHomogeneous e) : ∃ x : σ → M, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (f i) = 0 := by
  classical
  let b := Module.finBasis (RatFunc k) M
  have hm : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  let A : Submodule k M := Submodule.span k (⋃ i : ι, ((f i).coeffs : Set M))
  have hA : A.FG := Submodule.fg_span (Set.finite_iUnion fun i => Finset.finite_toSet _)
  have hA1 : ∀ (i : ι) (d : σ →₀ ℕ), MvPolynomial.coeff d (f i) ∈ A := fun i =>
    MvPolynomial.mem_coeffsIn.1 (MvPolynomial.mem_coeffsIn_iff_coeffs_subset.2
      ((Set.subset_iUnion (fun i : ι => ((f i).coeffs : Set M)) i).trans Submodule.subset_span))
  have hB : (Submodule.span k (Set.range b)).FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨h, r, hh, hU⟩ := exists_common_denominator_powersSpanDegreeLe b _ (hA.mul (hB.pow e))
  obtain ⟨W, hW0, hW1, hW2⟩ := exists_finite_powersSpanDegreeLe_mul_le_finrank_le _ (e * (Fintype.card ι * (r + 1))) r b _ h hh hU
  refine exists_common_zero_of_card_mul_finrank_lt h0 e f he hf A hA1 _ (linearIndependent_X_pow_mul_basis b (Fintype.card ι * (r + 1) + 1)) W (le_trans ?_ hW1) ?_
  · rw [← degreeFiltration_mul_span, mul_pow, mul_left_comm]
    exact mul_le_mul_left (powersSpanDegreeLe_pow_le _ _ _) _
  · rw [Fintype.card_fin] at hW2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    generalize Module.finrank (RatFunc k) M = m at hW2 hm ⊢
    generalize Fintype.card ι = n at hW2 hc ⊢
    calc n * Module.finrank k W ≤ n * ((e * (n * (r + 1)) + r + 1) * m) := Nat.mul_le_mul_left _ hW2
      _ = ((e * n + 1) * (n * (r + 1))) * m := by ring
      _ < ((e * n + 1) * (n * (r + 1) + 1)) * m :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)) hm
      _ = (e * n + 1) * ((n * (r + 1) + 1) * m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hc
end

theorem tsenTheorem_of_existsNontrivialSolution (h0 : TsenBaseNontrivialSolution) : TsenTheorem := by
  intro k _ _ _ M _ _ _ ι σ _ _ e f he hc hf
  let _ : Algebra k M := ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra
  have _ : IsScalarTower k (RatFunc k) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact tsen_exists_common_zero_of_isHomogeneous (k := k) h0 e f he hc hf

end
end AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem₂
