import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.WhittakerValue

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZariskiDensity
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors

theorem circ_inf : {t : ℂ | ‖t‖ = 1}.Infinite := by
  intro hf
  have h1 : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite one_pos
  apply h1
  refine (hf.image Complex.re).subset ?_
  intro x hx
  refine ⟨⟨x, Real.sqrt (1 - x ^ 2)⟩, ?_, rfl⟩
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  show ‖(⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)‖ = 1
  rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt h0]
  rw [show x * x + (1 - x ^ 2) = 1 by ring, Real.sqrt_one]

theorem unit_torus_iterated_infinite : ∀ n : ℕ, ItD n {x : Fin n → ℂ | ∀ i, ‖x i‖ = 1}
  | 0 => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1 => by
    refine ⟨_, unit_torus_iterated_infinite n, fun x hx => ?_⟩
    refine circ_inf.mono ?_
    intro t ht i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hx j

theorem main : GammaMultiplicativity.IteratedInfiniteSetZariskiDense → UnitTorusZariskiDense := fun h n => h n _ (unit_torus_iterated_infinite n)

end GeneralLinearForms.Proofs₂.SphericalZariskiDensity
