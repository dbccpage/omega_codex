import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.JacquetSwapChain

theorem sort_chain {μ : Measure ℝ} (hμ : IsSelfDualMeasure μ) {L' L : List CharacterEntry} (h : L'.Perm L) :
    ∀ P : List CharacterEntry, (∀ x ∈ L, ∀ y ∈ L, ¬ IsLinkedBelow ℝ x y) → Sub μ (P.length + L.length) 1 (P ++ L') (P ++ L) := by
  induction h with
  | nil => exact fun P _ f hf => ⟨f, hf, rfl⟩
  | cons x _ ih =>
    intro P hP
    simpa [add_assoc, add_comm 1] using ih (P ++ [x]) fun a ha b hb => hP a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  | swap x y l => exact fun P hP => s_ArchimedeanWhittaker_St_swap ℝ μ 1 hμ one_ne_zero P l x y (hP x (by simp) y (by simp))
  | trans h1 h2 ih1 ih2 =>
    intro P hP
    exact sub_trans (h2.length_eq ▸ ih1 P fun x hx y hy => hP x (h2.subset hx) y (h2.subset hy)) (ih2 P hP)

theorem s_sort : St_sort := by
  intro _ m F X _ hl L 𝒰 hp ⟨κ, hκ, h⟩
  have hre : ∀ x ∈ X.L, x.2.re = 0 := fun x hx => hl _ (Multiset.mem_map_of_mem _ hx)
  have hs := sort_chain X.sd hp.symm [] fun x hx y hy e => by
    simp only [IsLinkedBelow, iL, dd, Module.finrank_self, ite_true, inv_eq_zero] at e
    exact Gammaℝ_ne_zero_of_re_pos (by simp [hre x hx, hre y hy]; positivity) e
  rw [List.length_nil, zero_add, show X.L.length = m + 1 from X.isL.1 X.τ] at hs
  refine ⟨κ, hκ, fun f hf => ?_⟩
  choose f' hf' e using fun i => hs (f i) (hf i)
  simpa only [Int.cast_one, ← show ∀ i, Wf X.μ 1 L (f i) = Wf X.μ 1 X.L (f' i) from e] using h f' hf'

end GeneralLinearForms.Least
