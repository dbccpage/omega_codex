import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralRestriction

open RamanujanSelberg Matrix Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacters

theorem continuous_scalarBlock {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] (n i : ℕ) :
    Continuous fun t : Bˣ => (blockScalarDiagonal i t : GL (Fin n) B) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun t : Bˣ => diagonal fun a : Fin n => if a.val < i then (t : B) else 1
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    split_ifs
    · exact Units.continuous_val
    · exact continuous_const
  · show Continuous fun t : Bˣ => diagonal fun a : Fin n => if a.val < i then ((t⁻¹ : Bˣ) : B) else 1
    refine Continuous.matrix_diagonal (continuous_pi fun a => ?_)
    split_ifs
    · exact Units.continuous_coe_inv
    · exact continuous_const

theorem circ_hom (f : ℝ → ℂ) (hc : Continuous f) (hm : ∀ x y, f (x + y) = f x * f y)
    (h1 : ∀ x, ‖f x‖ = 1) : ∃ u : ℝ, ∀ x, f x = exp (-(u * x) * I) := by
  have hne : ∀ x, f x ≠ 0 := fun x h => by simpa [h] using h1 x
  have f0 : f 0 = 1 := by
    have h := hm 0 0
    rw [add_zero] at h
    exact (mul_left_cancel₀ (hne 0) (by rw [mul_one]; exact h.symm))
  let g : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hne x⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hFl⟩, huniq⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0
    (by apply Subtype.ext; simp [g, f0])
  have hexp : ∀ x, exp (F x) = f x := fun x => congrArg Subtype.val (congrFun hFl x)
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    let G : C(ℝ, ℂ) := ⟨fun t => F (t + y) - F y, by fun_prop⟩
    have hG : G = F := huniq G ⟨by simp [G], by
      funext t; apply Subtype.ext
      simp only [Function.comp_apply, G, ContinuousMap.coe_mk, g]
      rw [exp_sub, hexp, hexp, hm, mul_div_cancel_right₀ _ (hne y)]⟩
    have := congrArg (fun H : C(ℝ, ℂ) => H x) hG
    simp only [G, ContinuousMap.coe_mk] at this
    rw [← this]; ring
  let A : ℝ →+ ℂ := AddMonoidHom.mk' F hadd
  have hlin : ∀ x : ℝ, F x = x * F 1 := by
    intro x
    have := map_real_smul A F.continuous x 1
    simpa [A, Complex.real_smul] using this
  have hre : (F 1).re = 0 := by
    have := h1 1
    rw [← hexp, Complex.norm_exp] at this
    exact Real.exp_eq_one_iff _ |>.mp this
  refine ⟨-(F 1).im, fun x => ?_⟩
  rw [← hexp, hlin]
  congr 1
  apply Complex.ext <;> simp [hre] <;> ring

end GeneralLinearForms.Proofs₂.IdeleCharacters
