import Gln.GaussianModel.FiniteCovers.Probes.CellwiseFlags

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter
variable {Z : Flow} {α β ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {K : (Z → ℝ) → α} {ψ : Z → ℝ} {w : ℝ} {P : α → Prop} {s : Finset ι} {U : ι → Set Z}

def Glued (s : Finset ι) {A : α} {a : ι → α} (x : GaussianFoundations.Flag (Jets A)) (X : ∀ i, GaussianFoundations.Flag (Jets (a i))) : Prop :=
  ∀ t, (x t).1 = s.inf fun i => (X i t).1

theorem cell_nonneg (o : IsOpenProfile ψ) (U : Set Z) : 0 ≤ mass (U.indicator ψ) := integral_nonneg (indicator_nonneg fun z _ => o.nonneg z)

theorem sum_cells_le (o : IsOpenProfile ψ) {f g : ι → ℝ} (l : ∀ i ∈ s, 0 < mass ((U i).indicator ψ) → ∀ z ∈ U i, ψ z ≠ 0 → f i ≤ g i) :
    ∑ i ∈ s, mass ((U i).indicator ψ) * f i ≤ ∑ i ∈ s, mass ((U i).indicator ψ) * g i := by
  refine Finset.sum_le_sum fun i m => ?_
  rcases (cell_nonneg o (U i)).eq_or_lt with e | p; · simp [← e]
  obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero p.ne'
  exact mul_le_mul_of_nonneg_left (l i m p z (indicator_apply_ne_zero.1 n).1 (indicator_apply_ne_zero.1 n).2) p.le

theorem sum_cells_const (o : IsOpenProfile ψ) (c : IsPartition ψ s U) (a : ℝ) : ∑ i ∈ s, mass ((U i).indicator ψ) * a = mass ψ * a := by
  rw [← Finset.sum_mul, c.sum_mass o.profile.integrable]

section
variable (o : IsOpenProfile ψ) (p : 0 < mass ψ) (c : IsPartition ψ s U) {f : ι → ℝ} {x a : ℝ} (e : mass ψ * x = ∑ i ∈ s, mass ((U i).indicator ψ) * f i)
include o p c e

theorem le_of_cells (l : ∀ i ∈ s, 0 < mass ((U i).indicator ψ) → ∀ z ∈ U i, ψ z ≠ 0 → f i ≤ a) : x ≤ a :=
  le_of_mul_le_mul_left (by rw [e, ← sum_cells_const o c]; exact sum_cells_le o l) p

theorem ge_of_cells (l : ∀ i ∈ s, 0 < mass ((U i).indicator ψ) → ∀ z ∈ U i, ψ z ≠ 0 → a ≤ f i) : a ≤ x :=
  le_of_mul_le_mul_left (by rw [e, ← sum_cells_const o c]; exact sum_cells_le o l) p

end

variable (h : Fibred K ψ w P) (c : IsPartition ψ s U)
include h c

theorem rk_inf_cells (X : ∀ i, Jets (K ((U i).indicator ψ))) :
    K ψ ≤ (s.inf fun i => (X i).1) ∧ w * (rk (s.inf fun i => (X i).1) - rk (K ψ)) = ∑ i ∈ s, mass ((U i).indicator ψ) * rk (X i) := by
  have e : (s.inf fun i => (X i).1) = glue s (fun i => K ((U i).indicator ψ)) fun i => (X i).1 := by simp [glue, (X _).ge]
  rw [e, (h.splits c).rk_glue, add_sub_cancel_left, Finset.mul_sum]
  refine ⟨(h.splits c).le_glue _, Finset.sum_congr rfl fun i _ => ?_⟩
  have := h.pos
  rw [← corank_mul_share, (h.restrict (c.isOpen i)).jetCorank_eq_mass_div₂, Jets.rk_def]; field_simp

theorem rk_of_cells {x : Jets (K ψ)} {X : ∀ i, Jets (K ((U i).indicator ψ))} (e : x.1 = s.inf fun i => (X i).1) :
    mass ψ * rk x = ∑ i ∈ s, mass ((U i).indicator ψ) * rk (X i) := by
  have := h.pos
  rw [← (rk_inf_cells h c X).2, ← e, ← Jets.corank_mul_rank, h.jetCorank_eq_mass_div₂]; field_simp

theorem glued_cellFlag {y : Z → GaussianFoundations.Flag α} (n : Stepwise y) (r : ∀ z t, ∃ r, HasShare K ψ (y z t) r) {Y : ι → GaussianFoundations.Flag α}
    (e : ∀ i ∈ s, ∀ z ∈ U i, y z = Y i) : Glued s (cellFlag K ψ y) fun i => (Y i).map (jet (K ((U i).indicator ψ))) := fun t => by
  rw [h.val_cellFlag' n r, h.cellwise_eq_glue' (n.comp (· t)) (r · t) c (X := (Y · t)) fun i m z a _ => by rw [e i m z a]]; rfl

theorem glued_map {y : GaussianFoundations.Flag α} (r : ∀ t, ∃ r, HasShare K ψ (y t) r) : Glued s (y.map (jet (K ψ))) fun i => y.map (jet (K ((U i).indicator ψ))) :=
  h.cellFlag_const y ▸ glued_cellFlag h c (.const y) (fun _ => r) fun _ _ _ _ => rfl

namespace Glued
variable {x y : GaussianFoundations.Flag (Jets (K ψ))} {X Y : ∀ i, GaussianFoundations.Flag (Jets (K ((U i).indicator ψ)))} (g : Glued s x X)
include g

theorem meanOn_eq {a : Jets (K ψ)} {A : ∀ i, Jets (K ((U i).indicator ψ))} (e : a.1 = s.inf fun i => (A i).1) :
    mass ψ * x.meanOn a = ∑ i ∈ s, mass ((U i).indicator ψ) * (X i).meanOn (A i) := by
  refine ((integrates_meanOn x a).mul _).unique (.sum s fun i => (integrates_meanOn _ _).mul _) fun t => ?_
  have := rk_of_cells h c (x := x t ⊓ a) (X := fun i => X i t ⊓ A i) (by rw [Jets.val_inf, g t, e]; exact Finset.inf_inf.symm)
  by_cases l : t ≤ 0 <;> simp [l, mul_sub, this, rk_of_cells h c e]

theorem mean_eq : mass ψ * x.mean = ∑ i ∈ s, mass ((U i).indicator ψ) * (X i).mean := by
  simpa using g.meanOn_eq h c (a := ⊤) (A := fun _ => ⊤) (by simp)

theorem pair_eq (k : Glued s y Y) : mass ψ * pair x y = ∑ i ∈ s, mass ((U i).indicator ψ) * pair (X i) (Y i) := by
  refine ((integrates_pair x y).mul _).unique (.sum s fun i => (integrates_pair _ _).mul _) fun t => ?_
  by_cases l : t ≤ 0 <;> simp [l, mul_sub, g.meanOn_eq h c (k t), g.mean_eq h c]

theorem norm_eq : mass ψ * ‖x‖ ^ 2 = ∑ i ∈ s, mass ((U i).indicator ψ) * ‖X i‖ ^ 2 := by simpa only [pair_self] using g.pair_eq h c g

theorem map {f : Flag.Map α β} (sp : f.IsSpec) {Q : β → Prop} (k : Fibred (fun φ => f (K φ)) ψ w Q) :
    Glued s (x.map (Jets.map sp _)) fun i => (X i).map (Jets.map sp _) := fun t => by
  refine eq_of_le_of_rk_le (Finset.le_inf fun i m => f.mono ((g t).trans_le (Finset.inf_le m))) ?_
  have a := (rk_inf_cells k c fun i => (X i).map (Jets.map sp _) t).2
  have b := (rk_inf_cells h c (X · t)).2
  simp only [Flag.map_apply, (Jets.isSpec_map sp _).rk_eq, sp.rk_eq] at a
  simp only [Flag.map_apply, Jets.val_map, sp.rk_eq, g t] at a ⊢
  linarith [mul_left_cancel₀ h.pos.ne' (a.trans b.symm)]

end Glued
end FiniteCoverTheory.Generic
