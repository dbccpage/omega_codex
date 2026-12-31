import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.DifferentiationUnderIntegral
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.ProjectedExtension

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open Finset Newton
open Thom (Bdd BoundedUpToOrder Bdd₀)
open scoped ContDiff MatrixGroups

variable {n : ℕ} {ι : Type} {w : ι → ℝ} {f : ι → Weights n}

lemma right_toForm (γ : SL(n, ℂ)) (f : Weights n) : right γ (toForm f) = toForm (translate 1 γ f) :=
  Forms.ext fun x hx => by
    rw [right_apply, toForm_apply _ hx, toForm_apply _ ((rightAt_mem γ x).2 hx), map_smul, rightF, pull_exteriorUnit]
    exact congrArg (fun g : Matrix (Fin n) (Fin n) ℂ => f (g * γ.1) • exteriorUnit) (one_mul (Matrix.of x.1)).symm

theorem bdd_toForm (h : ∀ D ∈ envelope n, ∀ K : Set (Mat n), IsCompact K → (∀ g ∈ K, (Matrix.of g).det ≠ 0) →
    ∃ C, ∀ i, ∀ g ∈ K, ‖D (f i) g‖ ≤ C * |w i|) : Bdd (dom n) w fun i => ⇑(toForm (f i)) := by
  have base (D) (d : D ∈ envelope n) : Bdd₀ (dom n) w fun i => ⇑(toForm (D (f i))) :=
    ⟨isOpen_dom, fun i => Forms.smooth _, fun K k s => by
      obtain ⟨C, c⟩ := h D d _ (k.image continuous_fst) (Set.forall_mem_image.2 fun x m => (s m).2)
      refine ⟨|C| * ‖(exteriorUnit : ExteriorFockSpace (Idx n))‖, by positivity, fun i x m => ?_⟩
      grw [toForm_apply _ (s m), norm_smul, c i _ ⟨x, m, rfl⟩, mul_right_comm, ← le_abs_self C]⟩
  suffices ∀ k, ∀ D ∈ envelope n, BoundedUpToOrder (dom n) w k fun i => ⇑(toForm (D (f i))) from fun k => this k 1 (one_mem _)
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    refine fun D d => ⟨base D d, fun v => ?_⟩
    let c (i j : Fin n) : Coef n := ∑ l, v.1 i l • invEntryCoef l j
    refine (BoundedUpToOrder.sum isOpen_dom univ fun (a : Bool × Fin n × Fin n) _ =>
      BoundedUpToOrder.bilin (ContinuousLinearMap.lsmul ℝ ℂ) (Bdd.const isOpen_dom ((c a.2.1 a.2.2).bar a.1).smooth k)
        (ih (leftDer a.1 a.2.1 a.2.2 * D) (mul_mem (Algebra.subset_adjoin ⟨_, _, _, rfl⟩) d))).congr fun i x hx => ?_
    have e : v.1 = ∑ i, ∑ j, c i j x • leftField i j x.1 := by
      ext a l
      rw [sum_comm]
      simp [leftField, c, sum_mul, mul_assoc]
      rw [sum_comm]
      simp [← mul_sum, sum_inv_mul hx]
    rw [fderiv_eq_wirtinger_add, wirtinger_toForm _ _ hx, wirtinger_toForm _ _ hx, e, add_comm]
    simp [Fintype.sum_prod_type, hx, leftDer_apply hx.2, wirtinger_sum_right, wirtinger_smul_right, Finset.sum_smul, mul_smul]

end FormsAsCovers.Infinity.Capelli
