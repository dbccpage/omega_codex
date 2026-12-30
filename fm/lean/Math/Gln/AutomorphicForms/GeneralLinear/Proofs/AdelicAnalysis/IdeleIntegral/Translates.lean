import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Convergence
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : TwistsAndConjugates.UniformiserAndDetCompatibility → St_bas → IdelesWithGivenOrders := by
  intro hpl hbas k _ _
  have B := hbas k
  have hϖ : ∀ v : Pl k, ∃ ϖ, Unif v ϖ := fun v => (hpl k 1 v).1
  choose ϖ hϖ using hϖ
  have hn : ∀ (v : Pl k) (j : ℤ), ‖((ϖ v ^ j : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ = q v ^ (-j) := by
    intro v j
    refine ((B.nrm v _).2.1 j).1 ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ v, ← WithZero.exp_zsmul]
    simp
  have hae : ∀ n : Pl k →₀ ℤ, ∀ᶠ v in cofinite, ‖((ϖ v ^ (n v) : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ≤ 1 := by
    intro n
    refine Filter.eventually_cofinite.2 (n.support.finite_toSet.subset fun v hv => ?_)
    by_contra h0
    apply hv
    have : n v = 0 := by simpa using h0
    simp [this]
  have hx : ∀ n : Pl k →₀ ℤ, ∃ x : Ad k, pinf x = 1 ∧ ∀ v, pv v x = ((ϖ v ^ (n v) : (v.adicCompletion k)ˣ) : v.adicCompletion k) :=
    fun n => B.ex 1 _ (hae n)
  choose x hx1 hx2 using hx
  have hmul : ∀ n : Pl k →₀ ℤ, x n * x (-n) = 1 := by
    intro n
    refine B.ext _ _ ?_ fun v => ?_
    · rw [map_mul, hx1, hx1, map_one, mul_one]
    · rw [map_mul, hx2, hx2, map_one, ← Units.val_mul, Finsupp.neg_apply, _root_.zpow_neg, mul_inv_cancel, Units.val_one]
  refine ⟨fun n => ⟨x n, x (-n), hmul n, by rw [mul_comm]; exact hmul n⟩, fun n => ⟨hx1 n, fun v => ?_⟩⟩
  show ‖pv v (x n)‖ = _
  rw [hx2, hn]

end GeneralLinearForms.Proofs₂.IdeleIntegralTranslates
