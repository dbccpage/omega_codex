import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem padic_norm_eq_of_isConjRoot {x y : PadicAlgCl p} (h : IsConjRoot ℚ_[p] x y) : ‖x‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [isConjRoot_def.mp h]

theorem padic_norm_algHom_eq {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra ℚ_[p] F] [Algebra F (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] F (PadicAlgCl p)] (σ τ : K →ₐ[F] PadicAlgCl p) (x : K) : ‖σ x‖ = ‖τ x‖ := by
  apply padic_norm_eq_of_isConjRoot
  have h : IsConjRoot F (σ x) (τ x) := by
    rw [isConjRoot_def, minpoly.algHom_eq σ σ.injective, minpoly.algHom_eq τ τ.injective]
  exact IsConjRoot.of_isScalarTower (Algebra.IsIntegral.isIntegral _) h

theorem padic_norm_algEquiv_apply (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p)
    (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ :=
  padic_norm_algHom_eq (σ : PadicAlgCl p →ₐ[L] PadicAlgCl p) (AlgHom.id L _) x

theorem padic_norm_algebraNorm_eq_pow_finrank {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra ℚ_[p] F]
    [Algebra F (PadicAlgCl p)] [IsScalarTower ℚ_[p] F (PadicAlgCl p)] (τ : K →ₐ[F] PadicAlgCl p) (x : K) :
    ‖algebraMap F (PadicAlgCl p) (Algebra.norm F x)‖ = ‖τ x‖ ^ Module.finrank F K := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  rw [Algebra.norm_eq_prod_embeddings, norm_prod, Finset.prod_congr rfl (fun σ _ => padic_norm_algHom_eq σ τ x),
    Finset.prod_const, Finset.card_univ, AlgHom.card]

theorem padic_norm_natCast_eq_one_of_not_dvd {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : PadicAlgCl p)‖ = 1 := by
  have : (n : PadicAlgCl p) = algebraMap ℚ_[p] _ (n : ℚ_[p]) := by simp
  rw [this, norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hn

theorem exists_norm_algebraMap_eq_of_rootOfUnity {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra ℚ_[p] F]
    [Algebra F (PadicAlgCl p)] [IsScalarTower ℚ_[p] F (PadicAlgCl p)] (τ : K →ₐ[F] PadicAlgCl p) (g : K) (n : ℕ)
    (hn : ¬ p ∣ n) (hg : g ^ n = 1) (hext : ∀ σ : K →ₐ[F] PadicAlgCl p, σ g = τ g → σ = τ) (x : K) :
    ∃ y : F, ‖algebraMap F (PadicAlgCl p) y‖ = ‖τ x‖ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hgn : ∀ σ : K →ₐ[F] PadicAlgCl p, σ g ^ n = 1 := fun σ => by rw [← map_pow, hg, map_one]
  have hg1 : ‖τ g‖ = 1 := by
    have := congrArg norm (hgn τ)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp this
  have hg0 : τ g ≠ 0 := by intro h; rw [h] at hg1; simp at hg1
  have key : ∑ i ∈ Finset.range n, (τ g)⁻¹ ^ i * algebraMap F (PadicAlgCl p) (Algebra.trace F K (x * g ^ i))
      = n * τ x := by
    simp_rw [trace_eq_sum_embeddings, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ σ : K →ₐ[F] PadicAlgCl p, ∑ i ∈ Finset.range n, (τ g)⁻¹ ^ i * σ (x * g ^ i)
        = σ x * ∑ i ∈ Finset.range n, (σ g / τ g) ^ i := by
      intro σ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, div_eq_mul_inv, mul_pow]; ring
    simp_rw [h1]
    rw [Finset.sum_eq_single τ]
    · simp [div_self hg0, mul_comm]
    · intro σ _ hσ
      have hw : σ g / τ g ≠ 1 := fun h => hσ (hext σ ((div_eq_one_iff_eq hg0).mp h))
      rw [geom_sum_eq hw, div_pow, hgn, hgn]; simp
    · simp
  have hle : ∀ i, ‖algebraMap F (PadicAlgCl p) (Algebra.trace F K (x * g ^ i))‖ ≤ ‖τ x‖ := by
    intro i
    rw [trace_eq_sum_embeddings]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ _ => ?_
    rw [padic_norm_algHom_eq σ τ, map_mul, map_pow, norm_mul, norm_pow, hg1]; simp
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.mpr hn0)
    (fun i => (τ g)⁻¹ ^ i * algebraMap F (PadicAlgCl p) (Algebra.trace F K (x * g ^ i)))
  rw [key, norm_mul, padic_norm_natCast_eq_one_of_not_dvd hn, norm_mul, norm_pow, norm_inv, hg1] at hi
  exact ⟨_, le_antisymm (hle i) (by simpa using hi)⟩
end ProPGrothendieck.AbsoluteGenusZero
