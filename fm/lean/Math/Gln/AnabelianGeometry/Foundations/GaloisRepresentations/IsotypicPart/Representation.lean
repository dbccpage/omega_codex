import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.IdempotentImage

noncomputable section

namespace PadicSections
namespace G

open Matrix

variable {E Γ : Type} [Field E] [Group Γ] {r : ℕ}

def CompressionToRange (P : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin r) (Fin r) E →ₗ[E] Module.End E (IdempotentRange P) where
  toFun N := IdempotentRangeCompression P N
  map_add' N N' := by
    ext w : 2; simp [idempotentRangeCompression_apply, Matrix.add_mulVec, Matrix.mulVec_add]
  map_smul' c N := by
    ext w : 2; simp [idempotentRangeCompression_apply, Matrix.smul_mulVec, Matrix.mulVec_smul]

def RangeRepresentationMatrix (R : Γ →* Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) E)
    (hP : P * P = P) (hc : ∀ g, R g * P = P * R g) (b : Module.Basis (Fin 2) E (IdempotentRange P)) :
    Γ →* Matrix (Fin 2) (Fin 2) E where
  toFun g := LinearMap.toMatrix b b (IdempotentRangeCompression P (R g))
  map_one' := by rw [R.map_one, idempotentRangeCompression_one P hP, LinearMap.toMatrix_one]
  map_mul' g h := by rw [R.map_mul, idempotentRangeCompression_mul P hP _ _ (hc g), LinearMap.toMatrix_mul]

theorem exists_rank_two_rep_trace_eq_span_eq_top (R : Γ →* Matrix (Fin r) (Fin r) E) (P : Matrix (Fin r) (Fin r) E)
    (hP : P * P = P) (hc : ∀ g, R g * P = P * R g)
    (h2 : Module.finrank E (IdempotentRange P) = 2) :
    ∃ (V : Γ →* GeneralLinearGroup (Fin 2) E) (u : Fin r → Fin 2 → E),
      (∃ L : Matrix (Fin r) (Fin r) E →ₗ[E] Matrix (Fin 2) (Fin 2) E,
        ∀ g, (V g : Matrix (Fin 2) (Fin 2) E) = L (R g)) ∧
      (∀ g (m : ℕ), Matrix.trace ((V g : Matrix (Fin 2) (Fin 2) E) ^ m) =
        Matrix.trace (R g ^ m * P)) ∧
      Submodule.span E (Set.range u) = ⊤ ∧
      (∀ g k, (V g : Matrix (Fin 2) (Fin 2) E) *ᵥ u k = ∑ j, R g j k • u j) := by
  let b : Module.Basis (Fin 2) E (IdempotentRange P) := Module.finBasisOfFinrankEq E _ h2
  let f := RangeRepresentationMatrix R P hP hc b
  let π := (Matrix.toLin' P).rangeRestrict
  have hfix : ∀ w : IdempotentRange P, π (w : Fin r → E) = w := by
    intro w; ext1; simp [π, Matrix.toLin'_apply, idempotentRangeCompression_fix P hP w]
  refine ⟨f.toHomUnits, fun k => b.equivFun (π (Pi.single k 1)), ?_, ?_, ?_, ?_⟩
  · refine ⟨(LinearMap.toMatrix b b).toLinearMap ∘ₗ CompressionToRange P, fun g => ?_⟩
    rfl
  · intro g m
    have e1 : ((f.toHomUnits g : GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) ^ m =
        f (g ^ m) := by
      rw [map_pow]; rfl
    rw [e1]
    change Matrix.trace (LinearMap.toMatrix b b (IdempotentRangeCompression P (R (g ^ m)))) = _
    rw [map_pow R, ← LinearMap.trace_eq_matrix_trace, idempotentRangeCompression_trace]
  · rw [Submodule.eq_top_iff']
    intro x
    let w : IdempotentRange P := b.equivFun.symm x
    have hw : (w : Fin r → E) = ∑ k, (w : Fin r → E) k • Pi.single k 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have : x = ∑ k, (w : Fin r → E) k • b.equivFun (π (Pi.single k 1)) := by
      rw [show (∑ k, (w : Fin r → E) k • b.equivFun (π (Pi.single k 1))) =
          b.equivFun (π (∑ k, (w : Fin r → E) k • Pi.single k 1)) by simp [map_sum, map_smul],
        ← hw, hfix]
      exact (b.equivFun.apply_symm_apply x).symm
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro g k
    have key : IdempotentRangeCompression P (R g) (π (Pi.single k 1)) = ∑ j, R g j k • π (Pi.single j 1) := by
      apply Subtype.ext
      rw [idempotentRangeCompression_apply]
      have hπ : ∀ v, (π v : Fin r → E) = P *ᵥ v := fun v => Matrix.toLin'_apply P v
      simp only [Submodule.coe_sum, Submodule.coe_smul, hπ]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hP]
      ext i
      simp [Matrix.mulVec_single_one, Finset.sum_apply, Matrix.mul_apply, mul_comm]
    change LinearMap.toMatrix b b (IdempotentRangeCompression P (R g)) *ᵥ b.equivFun (π (Pi.single k 1)) = _
    rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr, key]
    simp [map_sum, map_smul]

end G
end PadicSections
