import Gln.GaussianModel.FiniteCovers.Probes.CellwiseFlags
import Gln.GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter

variable {Z : Flow} {α ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

namespace Fibred
variable {K : (Z → ℝ) → α} {ψ : Z → ℝ} {w : ℝ} {P : α → Prop} (h : Fibred K ψ w P)
include h

theorem pair_eq_sum {V : GaussianFoundations.Flag α} (v : ∀ t, ∃ r, HasShare K ψ (V t) r) {τ : Z → GaussianFoundations.Flag α} (c : CellIn P τ) {s : Finset ι} {U : ι → Set Z}
    (u : IsPartition ψ s U) {y : ι → GaussianFoundations.Flag α} (e : ∀ i ∈ s, ∀ z ∈ U i, ψ z ≠ 0 → τ z = y i) : mass ψ * pair (V.map (jet (K ψ))) (cellFlag K ψ τ) =
      ∑ i ∈ s, mass ((U i).indicator ψ) * pair (V.map (jet (K ((U i).indicator ψ)))) ((y i).map (jet _)) := by
  have q (a b) : mass ψ * rk (V.map (jet (K ψ)) a ⊓ jet _ (glue s (fun i => K ((U i).indicator ψ)) b)) =
      ∑ i ∈ s, mass ((U i).indicator ψ) * rk (V.map (jet (K ((U i).indicator ψ))) a ⊓ jet _ (b i)) := by
    have m {ψ} (h : Fibred K ψ w P) : mass ψ = w * cork (K ψ) := by rw [h.jetCorank_eq_mass_div₂, mul_div_cancel₀ _ h.pos.ne']
    simp only [m h, m (h.restrict (u.isOpen _)), mul_assoc, Jets.rk_def, corank_mul_share, ← Finset.mul_sum, Jets.val_inf, Flag.map_apply, val_jet]
    rw [← h.cellwise_const, h.cellwise_eq_glue' (.const _) (fun _ => v a) u (X := fun _ => V a) (by simp), sup_eq_left.2 ((h.splits u).le_glue _),
      glue_inf, (h.splits u).excess_glue]
  have r (b) : mass ψ * rk (jet (K ψ) (glue s (fun i => K ((U i).indicator ψ)) b)) = ∑ i ∈ s, mass ((U i).indicator ψ) * rk (jet (K ((U i).indicator ψ)) (b i)) := by
    have m {ψ} (h : Fibred K ψ w P) : mass ψ = w * cork (K ψ) := by rw [h.jetCorank_eq_mass_div₂, mul_div_cancel₀ _ h.pos.ne']
    simp only [m h, m (h.restrict (u.isOpen _)), mul_assoc, rk_jet, corank_mul_share, ← Finset.mul_sum, (h.splits u).excess_glue]
  have o (b) : mass ψ * (V.map (jet (K ψ))).meanOn (jet _ (glue s (fun i => K ((U i).indicator ψ)) b)) =
      ∑ i ∈ s, mass ((U i).indicator ψ) * (V.map (jet (K ((U i).indicator ψ)))).meanOn (jet _ (b i)) :=
    ((integrates_meanOn ..).mul _).unique (.sum s fun i => (integrates_meanOn ..).mul _) fun t => by
      split_ifs <;> simp only [mul_sub, q, r, Finset.sum_sub_distrib, sub_zero]
  have top := o fun _ => ⊤
  simp only [glue, top_sup_eq, Finset.inf_top, Map.top, meanOn_top] at top
  refine ((integrates_pair ..).mul _).unique (.sum s fun i => (integrates_pair ..).mul _) fun t => ?_
  rw [h.cellFlag_apply c, h.cellwise_eq_glue (c.stepwise.comp (· t)) (c.isIn · t) u (X := (y · t)) fun i m z a b => by rw [e i m z a b]]
  split_ifs <;> simp only [mul_sub, o, top, Finset.sum_sub_distrib, sub_zero, Flag.map_apply]

end Fibred

namespace Probes
variable {y z : GaussianFoundations.Flag α} {a b c : ℝ}

theorem abs_pair_sub (h : z.LawSupportedIn (Icc (-c) c)) (y y' : GaussianFoundations.Flag α) : |pair z y - pair z y'| ≤ c * dist y y' := by
  rw [z.pair_comm, z.pair_comm]; exact Existence.Flags.abs_pair_sub h y y'

theorem integrates_excess_step (h : y.LawSupportedIn (Ici a)) (Y : α) :
    Integrates ((Ioi a).indicator fun t => exc (y t) Y) (y.mean - y.meanOn Y - a * cork Y) := by
  refine ((y.integrates_mean.sub (y.integrates_meanOn Y)).sub ((const a : GaussianFoundations.Flag α).integrates_mean.sub ((const a).integrates_meanOn Y))).congr
    (fun t => ?_) (by simp [cork]; ring)
  obtain l | l := le_or_gt t a
  · simp [Flag.const_apply, l, top_unique ((lawSupportedIn_Ici_iff.1 h).ge.trans (y.antitone l))]
  · simp [Flag.const_apply, l, l.not_ge, excess_eq_rank_sub_rank_inf₂]; ring

theorem integral_excess_step (h : y.LawSupportedIn (Ici a)) (Y : α) :
    IntegrableOn (fun s => exc (y (s + a)) Y) (Ioi 0) ∧ ∫ s in Ioi 0, exc (y (s + a)) Y = y.mean - y.meanOn Y - a * cork Y :=
  Integrates.on ⟨(integrates_excess_step h Y).1.comp_add_right a, (integral_add_right_eq_self _ a).trans (integrates_excess_step h Y).2⟩ measurableSet_Ioi
    fun t => by simp [indicator_apply]

theorem corank_mul_excess_jet {K Y : α} (l : K ≤ Y) (X : α) : cork K * exc (jet K X) (jet K Y) = exc X Y := by
  simp only [exc, ← jet_sup, mul_sub, Jets.corank_mul_rank, val_jet, sup_assoc, sup_eq_left.2 l, sub_sub_sub_cancel_right]

end Probes
end FiniteCoverTheory
