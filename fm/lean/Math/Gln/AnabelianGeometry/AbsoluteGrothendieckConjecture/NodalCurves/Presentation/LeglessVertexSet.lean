import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.TreeEdgeCount

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] {n k : ℕ}

theorem ps_empty (G : CuspidalGraphOfGroups F k n) (hs : Function.Surjective (edgeDifferenceMap G)) (h3 : ∀ v, 3 ≤ G.nv v)
    (C : Fin (G.r + 1) → Prop) (e1 e2 : Fin k) (hl : ∀ j, ¬ C (G.vx (Sum.inr j)))
    (hc : ∀ e, e ≠ e1 → e ≠ e2 → (C (G.vo e) ↔ C (G.vt e))) (v : Fin (G.r + 1)) : ¬ C v := by
  classical
  intro hv
  have h1 := ps_in_lt G hs C v hv
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter] at h1
  have h2 : 3 * (∑ w, if C w then 1 else 0) ≤ ∑ b : GraphFlag k n, if C (G.vx b) then 1 else 0 := by
    rw [← Fintype.sum_fiberwise G.vx, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have h4 : (∑ b : {b : GraphFlag k n // G.vx b = w}, if C (G.vx b.1) then 1 else 0) =
        G.nv w * (if C w then 1 else 0) := by
      rw [Finset.sum_congr rfl (g := fun _ => if C w then 1 else 0) (fun b _ => by rw [b.2]),
        Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (G.ev w), Fintype.card_fin, smul_eq_mul]
    rw [h4]
    exact Nat.mul_le_mul_right _ (h3 w)
  have h5 : (∑ b : GraphFlag k n, if C (G.vx b) then 1 else 0) ≤
      ∑ e : Fin k, (2 * (if C (G.vo e) ∧ C (G.vt e) then 1 else 0) + (if e = e1 then 1 else 0) +
        (if e = e2 then 1 else 0)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hl, if_false, Finset.sum_const_zero, add_zero, Fintype.sum_bool]
    refine Finset.sum_le_sum fun e _ => ?_
    have h6 := hc e
    show (if C (G.vt e) then 1 else 0) + (if C (G.vo e) then 1 else 0) ≤ _
    by_cases a1 : e = e1 <;> by_cases a2 : e = e2 <;> by_cases a3 : C (G.vo e) <;>
      by_cases a4 : C (G.vt e) <;> simp only [a3, a4, and_self, and_true, and_false, if_true, if_false] <;>
      first
        | (rw [if_pos a1]; omega)
        | (rw [if_pos a2]; omega)
        | omega
        | exact absurd ((h6 a1 a2).1 a3) a4
        | exact absurd ((h6 a1 a2).2 a4) a3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at h5
  simp only [Finset.mem_univ, if_true] at h5
  omega

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
