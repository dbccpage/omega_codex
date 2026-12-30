import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalCentre₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalMaassForms

theorem map_blockScalar {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n i : ℕ) (a : Aˣ) (b : Bˣ) (h : f a = b) :
    GeneralLinearGroup.map f (blockScalarDiagonal i a : GL (Fin n) A) = blockScalarDiagonal i b := by
  ext p r
  simp only [GeneralLinearGroup.map_apply, blockScalarDiagonal, Matrix.diagonal_apply]
  split_ifs <;> simp [h]

theorem blockScalar_one {A : Type} [CommRing A] (n i : ℕ) : (blockScalarDiagonal i (1 : Aˣ) : GL (Fin n) A) = 1 := by
  ext p r
  simp [blockScalarDiagonal, Matrix.one_apply, Matrix.diagonal_apply]

theorem main : ConverseTheoremPreliminaries.St_base → ClassicalMaassForms.St_q0 → ClassicalMaassForms.RationalScalarIsPositiveReal := by
  intro hB h0 n τ e x
  obtain ⟨-, -, h3, -⟩ := h0 n τ e
  obtain ⟨-, hz1, hz2⟩ := (hB.ln ℚ).zr x
  refine ⟨Units.mk0 (Real.exp x) (Real.exp_ne_zero _), Real.exp_pos _, ?_⟩
  rw [h3 (blockScalarDiagonal n (zr ℚ x)) (fun v => by
    unfold gv; rw [map_blockScalar _ _ _ _ 1 (by simpa using hz2 v)]; exact blockScalar_one _ _)]
  congr 1
  unfold gr
  apply map_blockScalar
  simp only [RingHom.comp_apply, hz1, Module.finrank_self, Nat.cast_one, div_one, Units.val_mk0]
  rfl

end GeneralLinearForms.Proofs₂.RationalCentre₂
