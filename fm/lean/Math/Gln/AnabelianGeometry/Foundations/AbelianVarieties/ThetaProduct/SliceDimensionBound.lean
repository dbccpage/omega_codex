import Mathlib

noncomputable section

open Classical

namespace PadicSections.G

namespace SliceSpanDimensionBound

variable {F : Type} [Field F]

theorem evals_span {α : Type} (W : Submodule F (α → F)) [FiniteDimensional F W]
    (φ : Module.Dual F W) : ∃ c : α →₀ F, ∀ w : W, φ w = c.sum (fun x t => t * (w : α → F) x) := by
  let ev : α → Module.Dual F W := fun x => (LinearMap.proj x).comp W.subtype
  let S : Submodule F (Module.Dual F W) := Submodule.span F (Set.range ev)
  have hco : S.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext x
    exact hw (ev x) (Submodule.subset_span ⟨x, rfl⟩)
  have hS : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hco, Submodule.dualAnnihilator_bot]
  have hφ : φ ∈ Submodule.span F (Set.range ev) := by
    show φ ∈ S
    rw [hS]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hφ
  refine ⟨c, fun w => ?_⟩
  rw [← hc]
  simp [Finsupp.sum, LinearMap.sum_apply, ev]

theorem slices_le {α β : Type} (W1 : Submodule F (α → F)) (W2 : Submodule F (β → F))
    [FiniteDimensional F W1] [FiniteDimensional F W2] (V : Submodule F (α × β → F))
    (hV : ∀ g ∈ V, (∀ y, (fun x => g (x, y)) ∈ W1) ∧ ∀ x, (fun y => g (x, y)) ∈ W2) :
    V ≤ Submodule.span F (Set.range fun ij : Fin (Module.finrank F W1) × Fin (Module.finrank F W2) =>
      fun z : α × β => (Module.finBasis F W1 ij.1 : α → F) z.1 * (Module.finBasis F W2 ij.2 : β → F) z.2) := by
  intro g hg
  set b1 := Module.finBasis F W1
  set b2 := Module.finBasis F W2
  let a : Fin (Module.finrank F W1) → β → F := fun i y => b1.coord i ⟨_, (hV g hg).1 y⟩
  have ha : ∀ i, a i ∈ W2 := by
    intro i
    obtain ⟨c, hc⟩ := evals_span W1 (b1.coord i)
    have e : a i = c.sum (fun x t => t • (fun y => g (x, y))) := by
      funext y
      show b1.coord i ⟨_, (hV g hg).1 y⟩ = _
      rw [hc]
      simp [Finsupp.sum, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ((hV g hg).2 x)
  have e1 : ∀ x y, g (x, y) = ∑ i, a i y * (b1 i : α → F) x := by
    intro x y
    have := congrArg (fun v : W1 => (v : α → F) x) (b1.sum_repr ⟨_, (hV g hg).1 y⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    rfl
  have e2 : ∀ i y, a i y = ∑ j, b2.repr ⟨a i, ha i⟩ j * (b2 j : β → F) y := by
    intro i y
    have := congrArg (fun v : W2 => (v : β → F) y) (b2.sum_repr ⟨a i, ha i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have eg : g = ∑ ij : Fin (Module.finrank F W1) × Fin (Module.finrank F W2),
      b2.repr ⟨a ij.1, ha ij.1⟩ ij.2 • fun z : α × β => (b1 ij.1 : α → F) z.1 * (b2 ij.2 : β → F) z.2 := by
    funext z
    obtain ⟨x, y⟩ := z
    rw [e1 x y, Finset.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [eg]
  exact Submodule.sum_mem _ fun ij _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)

theorem slices_bound {α β : Type} (W1 : Submodule F (α → F)) (W2 : Submodule F (β → F))
    [FiniteDimensional F W1] [FiniteDimensional F W2] (V : Submodule F (α × β → F))
    (hV : ∀ g ∈ V, (∀ y, (fun x => g (x, y)) ∈ W1) ∧ ∀ x, (fun y => g (x, y)) ∈ W2) :
    FiniteDimensional F V ∧ Module.finrank F V ≤ Module.finrank F W1 * Module.finrank F W2 := by
  have hle := slices_le W1 W2 V hV
  haveI := FiniteDimensional.span_of_finite F (Set.finite_range (fun ij : Fin (Module.finrank F W1) × Fin (Module.finrank F W2) =>
      fun z : α × β => (Module.finBasis F W1 ij.1 : α → F) z.1 * (Module.finBasis F W2 ij.2 : β → F) z.2))
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans ?_)
  simp

end SliceSpanDimensionBound

end PadicSections.G
