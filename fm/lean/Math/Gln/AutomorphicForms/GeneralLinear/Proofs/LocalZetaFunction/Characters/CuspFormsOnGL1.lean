import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetEquation
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CircleHomomorphisms
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co (blockScalar_mul)

variable {k : Type} [Field k] [NumberField k]

section pure
variable {R : Type} [CommRing R]

theorem scalar_det_eq_self_GL1 (y : GL (Fin 1) R) : blockScalarDiagonal 1 (GeneralLinearGroup.det y) = y := by
  refine Units.ext ?_
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  show (Matrix.diagonal fun a : Fin 1 => if a.val < 1 then ((GeneralLinearGroup.det y : Rˣ) : R) else 1) 0 0 = y.val 0 0
  rw [Matrix.diagonal_apply_eq, if_pos (by simp)]
  show Matrix.det y.val = _
  rw [Matrix.det_fin_one]

theorem det_scalar_eq_self_GL1 (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) R) = z := by
  refine Units.ext ?_
  show Matrix.det (Matrix.diagonal fun a : Fin 1 => if a.val < 1 then (z : R) else 1) = z
  rw [Matrix.det_fin_one, Matrix.diagonal_apply_eq, if_pos (by simp)]

theorem comm1 (x y : GL (Fin 1) R) : x * y = y * x := by
  rw [← scalar_det_eq_self_GL1 x, ← scalar_det_eq_self_GL1 y, ← blockScalar_mul, ← blockScalar_mul, mul_comm]

theorem dia_one_one_eq_one {n : ℕ} : (blockScalarDiagonal 1 (1 : Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]; congr 1; funext a; simp
end pure

theorem le_one_of_pow {a b C : ℝ} (b0 : 0 < b) (h : ∀ m : ℕ, a ^ m * b ≤ C) : a ≤ 1 := by
  by_contra h1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / b) (not_le.1 h1)
  rw [div_lt_iff₀ b0] at hm
  exact absurd (h m) (not_le.2 hm)

theorem chi_ex {φ : G k 1 → ℂ} (hφ : IsCuspForm φ) : ∃ χ : (Ad k)ˣ →* ℂ, IsChar χ ∧ ∀ y g, φ (g * y) = χ (GeneralLinearGroup.det y) * φ g := by
  choose c hc using hφ.cen
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ.ne (funext h)
  obtain ⟨C, hC⟩ := hφ.bdd
  have m1 : c 1 = 1 := by
    have := hc 1 g₀
    rw [dia_one_one_eq_one, one_mul] at this
    exact mul_right_cancel₀ hg₀ (this.symm.trans (one_mul _).symm)
  have mm : ∀ a b, c (a * b) = c a * c b := fun a b => by
    have := hc (a * b) g₀
    rw [blockScalar_mul, mul_assoc, hc a, hc b, ← mul_assoc] at this
    exact (mul_right_cancel₀ hg₀ this).symm
  have le1 : ∀ z, ‖c z‖ ≤ 1 := fun z => by
    refine le_one_of_pow (norm_pos_iff.2 hg₀) (C := C) fun m => ?_
    have : ∀ m : ℕ, c (z ^ m) = c z ^ m := fun m => by
      induction m with
      | zero => simpa using m1
      | succ m ih => rw [pow_succ, mm, ih, pow_succ]
    rw [← norm_pow, ← norm_mul, ← this, ← hc]
    exact hC _
  refine ⟨{ toFun := c, map_one' := m1, map_mul' := mm }, ⟨?_, fun z => ?_, fun x => ?_⟩, fun y g => ?_⟩
  · have e : c = fun z => φ (blockScalarDiagonal 1 z * g₀) / φ g₀ := funext fun z => by rw [hc, mul_div_cancel_right₀ _ hg₀]
    show Continuous c
    rw [e]
    exact (hφ.cont.comp ((GeneralLinearForms.Proofs₂.IdeleCharacters.continuous_scalarBlock 1 1).mul continuous_const)).div_const _
  · show ‖c z‖ = 1
    refine le_antisymm (le1 z) ?_
    have h : ‖c z‖ * ‖c z⁻¹‖ = 1 := by rw [← norm_mul, ← mm, mul_inv_cancel, m1, norm_one]
    nlinarith [le1 z⁻¹, norm_nonneg (c z), norm_nonneg (c z⁻¹)]
  · show c _ = 1
    have e : (blockScalarDiagonal 1 (Units.map (algebraMap k (Ad k)).toMonoidHom x) : G k 1) = GeneralLinearGroup.map (algebraMap k (Ad k)) (blockScalarDiagonal 1 x) := by
      refine Units.ext ?_
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi; subst hj
      rfl
    have := hc (Units.map (algebraMap k (Ad k)).toMonoidHom x) g₀
    rw [e, hφ.inv] at this
    exact (mul_right_cancel₀ hg₀ (this.symm.trans (one_mul _).symm))
  · show φ (g * y) = c _ * φ g
    rw [← hc, scalar_det_eq_self_GL1, comm1]

end GeneralLinearForms.Proofs₂.CuspFormsOnGL1
