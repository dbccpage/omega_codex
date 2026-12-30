import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem gv_dg_zr_eq_one (L : IdeleLogNormProperties k) (x : Fin n → ℝ) (v : Pl k) : gv v (dg fun i => zr k (x i) : G k n) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show pv v ((diagonal fun i => ((zr k (x i) : (Ad k)ˣ) : Ad k)) a b) = (1 : Matrix (Fin n) (Fin n) _) a b
  by_cases h : a = b
  · subst h
    rw [diagonal_apply_eq, one_apply_eq, (L.zr _).2.2 v]
  · rw [diagonal_apply_ne _ h, one_apply_ne h, map_zero]

theorem one_add_nm_ginf_le_hh (g : G k n) : 1 + nm (glInfiniteComponent g) ≤ hh g := by
  have h1 : 1 ≤ ∏ᶠ v, localMatrixSize v (gv v g) :=
    finprod_induction (p := fun t : ℝ => 1 ≤ t) le_rfl (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy)
      (fun v => le_max_left _ _)
  have h0 : 0 ≤ 1 + nm (glInfiniteComponent g) := by unfold nm; positivity
  unfold hh
  exact le_mul_of_one_le_right h0 h1

theorem split (A : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (a κ κ₀ : G k n) (ha : ∀ v, gv v a = 1) (hN : Near Set.univ 1 M (κ₀⁻¹ * κ)) :
    ∃ u, Near Set.univ 0 M u ∧ a * κ = jE (glInfiniteComponent (a * κ * κ₀⁻¹)) * κ₀ * u := by
  refine ⟨κ₀⁻¹ * (jE (glInfiniteComponent (a * κ * κ₀⁻¹)))⁻¹ * (a * κ), ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩, by group⟩
  · have : glInfiniteComponent (κ₀⁻¹ * (jE (glInfiniteComponent (a * κ * κ₀⁻¹)))⁻¹ * (a * κ)) = 1 := by
      simp only [map_mul, map_inv, (A.jE _).1]
      group
    rw [this]
    simp
  · have : gv v (κ₀⁻¹ * (jE (glInfiniteComponent (a * κ * κ₀⁻¹)))⁻¹ * (a * κ)) = gv v (κ₀⁻¹ * κ) := by
      simp only [map_mul, map_inv, (A.jE _).2 v, ha v]
      group
    rw [this]
    exact hN.2.2 v

end GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
