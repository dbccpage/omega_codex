import Gln.GaussianModel.Cohomology.State.Duality

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety GaussianFoundations.Laurent Topology
variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.IsSmooth] {R S : Type} [OpField R] [Algebra k R] [IsHard (lin R)]
  [OpField S] [Algebra k S] {x y : ClassSpace X R}

theorem eq_zero_of_chi (h : ∀ y, chi (x * y) = 0) : x = 0 := by
  obtain ⟨C, -, H⟩ := exists_dual X
  obtain ⟨y, -, l⟩ := H R x
  exact norm_le_zero_iff.1 (h y ▸ l)

theorem ext_chi (h : ∀ z, chi (x * z) = chi (y * z)) : x = y :=
  sub_eq_zero.1 (eq_zero_of_chi fun z => by rw [sub_mul, map_sub, h, sub_self])

variable (X) in
theorem exists_norm_le_chi : ∃ C > (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] [IsHard (lin R)] (x : ClassSpace X R) (c : ℝ),
    (∀ y : ClassSpace X R, ‖y‖ ≤ 1 → chi (x * y) ≤ c) → ‖x‖ ≤ C * c := by
  obtain ⟨C, p, H⟩ := exists_dual X
  refine ⟨C, p, fun R _ _ _ x c h => ?_⟩
  obtain ⟨y, b, l⟩ := H R x
  have := h (C⁻¹ • y) (by rwa [norm_smul, norm_inv, Real.norm_of_nonneg p.le, inv_mul_le_one₀ p])
  rw [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_le_iff₀ p] at this
  exact l.trans this

variable (X) in
theorem exists_norm_le_map : ∃ C > (0 : ℝ), ∀ (R S : Type) [OpField R] [Algebra k R] [IsHard (lin R)] [OpField S] [Algebra k S] (φ : R →ₒ[k] S)
    (x : ClassSpace X R), ‖x‖ ≤ C * ‖map φ.alg x‖ := by
  obtain ⟨C, p, H⟩ := exists_norm_le_chi X
  obtain ⟨D, q, M⟩ := exists_norm_mul_le X
  refine ⟨C * (D + 1), by positivity, fun R S _ _ _ _ _ φ x => (H R x _ fun y b => ?_).trans (mul_assoc ..).ge⟩
  rw [← chi_map φ.alg, ClassSpace.map_mul]
  calc _ ≤ D * ‖map φ.alg x‖ * ‖map φ.alg y‖ := (le_abs_self _).trans ((abs_chi_le _).trans (M ..))
    _ ≤ (D + 1) * ‖map φ.alg x‖ * 1 := by gcongr; exacts [by linarith, (norm_map_le ..).trans b]
    _ = _ := mul_one _

variable (X) (φ : R →ₒ[k] S)

theorem isClosedEmbedding_map : IsClosedEmbedding (map (X := X) φ.alg) := by
  obtain ⟨C, p, H⟩ := exists_norm_le_map X
  exact ((map φ.alg).antilipschitz_of_bound (K := ⟨C, p.le⟩) (H R S φ)).isClosedEmbedding (map φ.alg).uniformContinuous

theorem map_injective : Function.Injective (map (X := X) φ.alg) := (isClosedEmbedding_map X φ).injective

theorem isClosed_range_map : IsClosed (Set.range (map (X := X) φ.alg)) := (isClosedEmbedding_map X φ).isClosed_range

end GaussianCohomology.ClassSpace
