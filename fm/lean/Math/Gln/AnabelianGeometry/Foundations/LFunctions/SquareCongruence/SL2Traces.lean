import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_normalisedTrace_pow_eq_pow_add_inv_pow (hT : TrPow) {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E]
    [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (hs : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)))
    (g : HE.GK C) : ∃ b : EllAdicAlgClosure l, b ≠ 0 ∧ ∀ k : ℕ, y0 j W s (g ^ k) = b ^ k + b⁻¹ ^ k := by
  set A : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l) := (s g : EllAdicAlgClosure l)⁻¹ • (j.toRingHom.mapMatrix (W g : Matrix (Fin 2) (Fin 2) E)) with hA
  have hdet : A.det = 1 := by
    rw [hA, Matrix.det_smul, ← RingHom.map_det]
    simp only [Fintype.card_fin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hs g, inv_pow, inv_mul_cancel₀]
    exact pow_ne_zero _ (Units.ne_zero _)
  obtain ⟨b, hb0, hb⟩ := hT (EllAdicAlgClosure l) ⟨A, hdet⟩
  refine ⟨b, hb0, fun k => ?_⟩
  rw [← hb k]
  simp only [y0, map_pow, Units.val_pow_eq_pow_val]
  show j (Matrix.trace ((W g : Matrix (Fin 2) (Fin 2) E) ^ k)) / (s g : EllAdicAlgClosure l) ^ k = Matrix.trace (A ^ k)
  rw [hA, smul_pow, Matrix.trace_smul, ← map_pow, smul_eq_mul, inv_pow, div_eq_inv_mul]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace]
  simp [Matrix.map_apply]

end FunctionFieldLFunctionRoots
end G
end PadicSections
