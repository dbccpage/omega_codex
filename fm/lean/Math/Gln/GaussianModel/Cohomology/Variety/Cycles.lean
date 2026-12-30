import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.HyperplaneClass

noncomputable section
namespace RamanujanBound.Variety
open Jacobian

variable {k : Type} {B : Type*} [Field k] [AddCommGroup B] {X : Variety k} [X.Projective] {l : X.Mod → B} {V : X.Mod} {r : ℕ}

variable (X) in
abbrev pointsOfDimLT (r : ℕ) : Set X.Point := {x | x.dim < r}

theorem IsAdditive.twist_sub_mem (hl : IsAdditive .univ l) {H : AddSubgroup B} (z : ∀ V : X.Mod, V.IsCoherentSupportedIn (X.pointsOfDimLT r) → l V ∈ H) (o : V.IsCoherentSupportedIn (X.pointsOfDimLT (r + 1))) (g : X.G) :
    l (V.twist g) - l V ∈ H := ((hl.twist g).sub hl).mem (o.mono (Set.subset_univ _)) H fun x m e => by
  have tw := hl.twist_twist (x.over.on.mono (Set.subset_univ _))
  have (a) {c} (h : c ∈ x.cone) : l (x.sheaf.twist a) - l (x.sheaf.twist (a + -c)) ∈ H := by
    obtain ⟨s, rfl, n⟩ : ∃ s : X.Form, s.deg = c ∧ s.val ∉ x.ideal := have ⟨s, m, n⟩ := h; ⟨⟨c, s, m⟩, rfl, n⟩
    rw [← tw, ← divisor_eq ((hl.twist a).mono (Set.subset_univ _)) n]
    refine z _ (.twist (on_quot fun y h => ?_) a)
    rw [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at h
    exact (Point.dim_lt (lt_of_le_of_ne (show x ≤ y from h.2) fun e => n (e ▸ h.1))).trans_le (Nat.le_of_lt_succ (o.supp m))
  obtain ⟨c, a, b⟩ := x.exists_add_mem_cone g
  have := sub_mem (this (e + (g + c)) b) (this (e + (g + c)) a)
  rwa [sub_sub_sub_cancel_left, add_neg_cancel_right, show e + (g + c) + -c = g + e by abel, ← tw] at this

theorem IsAdditive.fwdDiff_twist (hl : IsAdditive .univ l) {j : ℕ} (z : ∀ V : X.Mod, V.IsCoherentSupportedIn (X.pointsOfDimLT j) → l V = 0) (o : V.IsCoherentSupportedIn (X.pointsOfDimLT (j + r))) (g : X.G) :
    (fwdDiff 1)^[r] (fun n : ℕ => l (V.twist (n • g))) = 0 := by
  induction r generalizing l j with
  | zero => exact funext fun _ => z _ (o.twist _)
  | succ r ih =>
    rw [← ih ((hl.twist g).sub hl) (j := j + 1) (fun _ o => hl.twist_sub_mem (H := ⊥) z o g) (by rwa [add_right_comm]), Function.iterate_succ_apply]
    congr 1; ext n
    rw [fwdDiff, hl.twist_twist (o.mono (Set.subset_univ _)), succ_nsmul']

end RamanujanBound.Variety
