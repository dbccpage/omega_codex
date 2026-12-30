import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InfiniteOrderDense
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.NilpotentLogarithm

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {χ : Z.E →* ℤ_[p]ˣ}
theorem bc_pow_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ_[p]) (N : ℕ) : bc A ^ N = 0 ↔ A ^ N = 0 := by
  have : bc A ^ N = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix (A ^ N) := (map_pow (algebraMap ℚ_[p] ℂ_[p]).mapMatrix A N).symm
  rw [this]
  exact map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ_[p] ℂ_[p]).injective)
variable (sw : IsCyclotomicWeightSubgroup D χ)
include sw
theorem exists_character_not_isOfFinOrder (P : OpenNormalSubgroup Z.E) : ∃ s, lm p (zC p (χ s)) ≠ 0 ∧ ¬ IsOfFinOrder (χ s) := by
  obtain ⟨s, φ, b, -⟩ := sw.2.2.2.2.2.2.2 (fun _ => 0) (fun _ => 1) ⊤ fun _ => ⟨⟨continuous_const, P, 0, continuousOn_const, Subsingleton.elim _ _,
    fun _ _ => ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩⟩, fun _ _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have n : lm p (zC p (χ s)) ≠ 0 := fun z => by simp [z] at b
  exact ⟨s, n, mt (tendsto_log_character sw.2.2.2.2.1 (fun e => (sw.2.2.2.2.2.1 e).2) (sw.2.2.2.2.2.1 s).1).2 n⟩
theorem virtually_unipotent_of_weight_zero {m : ℕ} {σ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]} (c : Continuous σ) (k : Z.κ.ker ≤ σ.ker) (h : ∀ s, ¬ IsOfFinOrder (χ s) → IsNilpotent (lm p (bc (σ s)))) :
    ∃ P : OpenNormalSubgroup Z.E, ∀ e ∈ P, (bc (σ e) ^ 1 - 1) ^ m = 0 := by
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 ((c.tendsto' 1 1 (map_one σ)).eventually eventually_eq_one_add_prime_sq_mul))
  obtain ⟨s, -, n⟩ := exists_character_not_isOfFinOrder sw P
  have := mem_closed_of_not_isOfFinOrder_mem χ n P (C := {e | (σ e - 1) ^ m = 0}) (isClosed_eq (by fun_prop) continuous_const) fun e a b => by
    obtain ⟨L, u, v, -⟩ := k_lm c k (sw.2.2.2.2.2.1 e).1
    obtain ⟨N, w⟩ := h e b
    have i := interior_subset (hP a)
    have := aeval_self_charpoly (σ e - 1)
    rwa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨N, sub_one_pow_eq_zero_of_log_pow_eq_zero u i N ((bc_pow_eq_zero_iff L N).1 (v ▸ w))⟩).eq_zero, Polynomial.aeval_X_pow, Fintype.card_fin] at this
  refine ⟨P, fun e a => ?_⟩
  have q : bc (σ e) - 1 = bc (σ e - 1) := ((map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix _ _).trans (congrArg _ (map_one _))).symm
  rw [pow_one, q]
  exact (bc_pow_eq_zero_iff _ m).2 (this e a)
end ProPGrothendieck.SO.S
