import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Asymptotics
open scoped Classical ComplexConjugate ENNReal Topology ContDiff BoundedContinuousFunction Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem abs_smooth {E B J Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [Fintype Q]
    (U : Set E) (hU : IsOpen U) (f : J → E → B) (d : J → Q → J) (c : Q → E → (E →L[ℝ] ℝ)) (hc : ∀ q, ContDiffOn ℝ ∞ (c q) U)
    (h : ∀ j, ∀ y ∈ U, HasFDerivAt (f j) (∑ q, (c q y).smulRight (f (d j q) y)) y) : ∀ j, ContDiffOn ℝ ∞ (f j) U := by
  have key : ∀ m : ℕ, ∀ j, ContDiffOn ℝ m (f j) U := by
    intro m
    induction m with
    | zero => exact fun j => contDiffOn_zero.2 fun y hy => (h j y hy).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun y hy => (h j y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine ContDiffOn.congr (f := fun y => ∑ q, (c q y).smulRight (f (d j q) y)) ?_ fun y hy => (h j y hy).fderiv
      exact ContDiffOn.sum fun q _ => ((hc q).of_le (by exact_mod_cast le_top)).smulRight (ih _)
  exact fun j => contDiffOn_infty.2 fun m => key m j

theorem isBigO_apply_list_sum_sub {α B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (𝓕 : Filter α) (T : α → B →L[ℂ] B) (e : ι → α → B) (τ : α → ℝ)
    (h3 : ∀ i', (fun x => T x (e i' x) - e i' x) =O[𝓕] τ) (l : List ι) :
    (fun x => T x (l.map fun i => e i x).sum - (l.map fun i => e i x).sum) =O[𝓕] τ := by
  induction l with
  | nil => simpa using isBigO_zero _ _
  | cons i l ih =>
    refine ((h3 i).add ih).congr_left fun x => ?_
    simp only [List.map_cons, List.sum_cons, map_add]; abel

theorem isBigO_list_prod_sub_sub_sum {α B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (𝓕 : Filter α) (T : ι → α → B →L[ℂ] B) (hT : ∀ i x w, ‖T i x w‖ ≤ ‖w‖)
    (v : B) (e : ι → α → B) (τ : α → ℝ) (h1 : ∀ i, (fun x => T i x v - v - e i x) =O[𝓕] τ)
    (h3 : ∀ i i', (fun x => T i x (e i' x) - e i' x) =O[𝓕] τ) (l : List ι) :
    (fun x => (l.map fun i => T i x).prod v - v - (l.map fun i => e i x).sum) =O[𝓕] τ := by
  induction l with
  | nil => simpa using isBigO_zero _ _
  | cons i l ih =>
    have a1 : (fun x => T i x ((l.map fun i => T i x).prod v - v - (l.map fun i => e i x).sum)) =O[𝓕] τ :=
      (isBigO_of_le _ fun x => hT i x _).trans ih
    refine ((a1.add (h1 i)).add (isBigO_apply_list_sum_sub 𝓕 (T i) e τ (h3 i) l)).congr_left fun x => ?_
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ContinuousLinearMap.mul_apply, map_sub]; abel

end GeneralLinearForms.Proofs₂.SmoothnessCriterion₂
