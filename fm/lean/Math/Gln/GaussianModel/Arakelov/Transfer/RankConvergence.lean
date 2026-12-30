import Gln.GaussianModel.Varieties.Pascal.Main
import Gln.GaussianModel.Varieties.Pascal.Existence

namespace Arakelov.Transfer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent GaussianCohomology Filter Topology GaussianVarieties GaussianVarieties.Pascal Setting Ground

theorem steady {Λ α β : Type} [Fintype Λ] [DecidableEq Λ] [Fintype α] [Fintype β] (A : Matrix α β (Λ × Qbar × ℝ ⊕ Qbar)) : ∃ r : ℝ,
    Tendsto (fun w : ℕ => ((Matrix.comp _ _ _ _ _ (A.map (Sum.elim (Line.jet fun _ => w) (· • 1)))).rank / w ^ Fintype.card Λ : ℝ)) atTop (𝓝 r) := by
  obtain ⟨_⟩ := nonempty_ground
  obtain ⟨J, _, s, A, rfl⟩ := exists_finite A
  have k : Neutral (rest A fun k => graphIn (algebraMap Qbar R k)) := solutions_mem fun p q => by cases A p q; exacts [Class.top _, graphIn_mem (N := constants L) _]
  have := ((tendsto_finiteLine matrices (fun a => name (s a.2.1).1) (fun _ => 0) (markOf s ·.2) (Neutral.map (f := reader A) k)).comp tendsto_natCast_atTop_atTop).const_sub
    (Fintype.card α - rk (rest A (fun k => graphIn (algebraMap Qbar R k)) ⊓ Lin.Sub.ker (reader A)))
  simp only [Function.comp_def, Real.exp_zero, one_mul, Nat.ceil_natCast] at this
  refine ⟨_, this.congr' ((eventually_gt_atTop 0).mono fun w pos => (mrank_stage A s (algebraMap Qbar R) pos).symm.trans ?_)⟩
  beta_reduce; rw [← Transfer.mrank_scalar (algebraMap Qbar R)]; congr 2; ext p q
  simp only [Matrix.of_apply, Matrix.map_apply, Matrix.comp_apply]; cases A p.1 q.1 <;> simp [Matrix.one_apply, apply_ite (algebraMap Qbar R)]

end Arakelov.Transfer
