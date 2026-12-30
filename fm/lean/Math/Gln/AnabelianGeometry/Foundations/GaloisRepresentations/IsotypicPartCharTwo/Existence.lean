import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Matrix
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPartCharTwo.Representation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.StableLattice

noncomputable section

namespace PadicSections
namespace G

open Matrix

theorem continuous_padicInt_algebraMap_comp (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] :
    Continuous ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom) := by
  have := IsModuleTopology.toContinuousSMul ℚ_[l] E
  exact (continuous_algebraMap ℚ_[l] E).comp continuous_subtype_val

theorem kloostermanIntegralRep_exists (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [AddCommGroup M]
    [Module ℤ_[l] M] {r : ℕ} (b : Module.Basis (Fin r) ℤ_[l] M) (ρ : Γ →* (M ≃ₗ[ℤ_[l]] M))
    (hρ : ∀ c : ℕ, ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧
      ∀ g ∈ U, ∀ x : M, ∃ y : M, ρ g x - x = ((l : ℤ_[l]) ^ c) • y)
    (P : Matrix (Fin r) (Fin r) E) (hP : P * P = P)
    (hc : ∀ g, AutMatrixBaseChange (E := E) b (ρ g) * P = P * AutMatrixBaseChange (E := E) b (ρ g))
    (h2 : Module.finrank E (IdempotentRange P) = 2) :
    ∃ V : Γ →* GeneralLinearGroup (Fin 2) E,
      (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) ∧
      (∀ g i j, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i j)) ∧
      (∀ g, IdempotentRangeCompression P (AutMatrixBaseChange (E := E) b (ρ g)) = 1 → V g = 1) ∧
      ∀ g (m : ℕ), Matrix.trace ((V g : Matrix (Fin 2) (Fin 2) E) ^ m) =
        Matrix.trace (AutMatrixBaseChange (E := E) b (ρ g) ^ m * P) := by
  have := IsModuleTopology.isTopologicalRing ℚ_[l] E
  set R : Γ →* Matrix (Fin r) (Fin r) E := (AutMatrixBaseChange (E := E) b).comp ρ with hR
  obtain ⟨V, u, ⟨L, hL⟩, htr, hsp, hact, h1⟩ := exists_rankTwo_rep_of_idempotent R P hP hc h2
  have hRe : ∀ g j k, R g j k =
      (algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom (b.repr (ρ g (b k)) j) := by
    intro g j k
    simp [hR, AutMatrixBaseChange, LinearMap.toMatrix_apply]
  obtain ⟨Q, hQ⟩ := exists_stable_lattice_integralClosure l E (Set.range fun g => (V g : Matrix (Fin 2) (Fin 2) E)) r u hsp
    (by
      rintro _ ⟨g, rfl⟩ k
      refine ⟨fun j => b.repr (ρ g (b k)) j, ?_⟩
      rw [hact]
      exact Finset.sum_congr rfl fun j _ => by rw [hRe])
  let V' : Γ →* GeneralLinearGroup (Fin 2) E := (MulAut.conj Q⁻¹).toMonoidHom.comp V
  have hV' : ∀ g, (V' g : Matrix (Fin 2) (Fin 2) E) =
      (Q⁻¹ : GeneralLinearGroup (Fin 2) E) * (V g : Matrix (Fin 2) (Fin 2) E) * (Q : Matrix (Fin 2) (Fin 2) E) := by
    intro g
    simp [V', MulAut.conj_apply, Units.val_mul]
  refine ⟨V', ?_, ?_, ?_, ?_⟩
  · intro i j
    let L' : Matrix (Fin r) (Fin r) E →ₗ[E] E :=
      { toFun := fun N => ((Q⁻¹ : GeneralLinearGroup (Fin 2) E) * L N * (Q : Matrix (Fin 2) (Fin 2) E)) i j
        map_add' := fun N N' => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c N => by simp }
    have e : (fun g => (V' g : Matrix (Fin 2) (Fin 2) E) i j) =
        fun g => ∑ k, ∑ k', R g k k' * L' (Matrix.single k k' 1) := by
      funext g
      rw [← linearMap_matrix_eq_sum_single L' (R g), hV', hL]
      rfl
    rw [e]
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun k' _ => ?_
    refine Continuous.mul ?_ continuous_const
    simp_rw [hRe]
    exact (continuous_padicInt_algebraMap_comp l E).comp (continuous_repr_of_congruent_one_on_open_subgroup b ρ hρ k k')
  · intro g i j
    rw [hV']
    exact hQ _ ⟨g, rfl⟩ i j
  · intro g hg
    have : V g = 1 := h1 g hg
    simp [V', this]
  · intro g m
    have e : (V' g : Matrix (Fin 2) (Fin 2) E) ^ m = (V' (g ^ m) : Matrix (Fin 2) (Fin 2) E) := by
      rw [map_pow, Units.val_pow_eq_pow_val]
    rw [e, hV', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [show ((Q : Matrix (Fin 2) (Fin 2) E) * ((Q⁻¹ : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]]
    rw [Matrix.mul_one, map_pow, Units.val_pow_eq_pow_val, htr g m]
    simp [hR]

end G
end PadicSections
