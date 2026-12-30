import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.ValueSpace

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {n k : ℕ}

theorem ps_R_top (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (hn : 1 ≤ n) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0) : LinearMap.range (vertexRelationMap G Λ) = ⊤ := by
  classical
  by_contra h
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h) inferInstance
  set m : Fin (G.r + 1) → ZMod p := fun v => f (fun j => if v = j then 1 else 0) with hm
  have hfm : ∀ y, f y = ∑ v, y v * m v := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ f y]; simp [m, smul_eq_mul]
  have hz : ∀ w, ∑ b : GraphFlag k n, Λ b * flagValueMap G b w * m (G.vx b) = 0 := fun w => by
    rw [← ps_R_dual, ← hfm]
    have : f (vertexRelationMap G Λ w) ∈ (LinearMap.range (vertexRelationMap G Λ)).map f :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
    rw [hf] at this
    exact (Submodule.mem_bot _).1 this
  have hleg : ∀ j, m (G.vx (Sum.inr j)) = 0 := fun j => by
    have := hz (Pi.single (Sum.inr (Sum.inr (Sum.inl (Sum.inr j)))) 1)
    simp only [ps_eps_leg, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_left (hΛ _)
  have hedge : ∀ e, Λ (Sum.inl (e, false)) * m (G.vo e) = Λ (Sum.inl (e, true)) * m (G.vt e) := fun e => by
    have := hz (Pi.single (Sum.inr (Sum.inr (Sum.inl (Sum.inl e)))) 1)
    simp only [ps_eps_edge, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact sub_eq_zero.1 this
  have hiff : ∀ e, m (G.vo e) = 0 ↔ m (G.vt e) = 0 := fun e => by
    constructor
    · intro h0
      have := hedge e
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hΛ _)
    · intro h0
      have := hedge e
      rw [h0, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hΛ _)
  have hall : ∀ v, m v = 0 := by
    intro v
    have := hC (fun v _ => if m v = 0 then (1 : ZMod p) else 0) (fun v => IsLocallyConstant.const _)
      (fun _ _ _ _ => rfl) (fun e f => by simp only [hiff e]) v (G.vx (Sum.inr ⟨0, hn⟩)) 1 1
    simp only [hleg, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact zero_ne_one this
  apply hf0
  refine LinearMap.ext fun y => ?_
  rw [hfm, LinearMap.zero_apply]
  simp [hall]

theorem ps_R_ker (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (hn : 1 ≤ n) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0) :
    finrank (ZMod p) (LinearMap.ker (vertexRelationMap G Λ)) + (G.r + 1) = 2 * (∑ v : Fin (G.r + 1), G.gv v) + 2 * k + n := by
  have := LinearMap.finrank_range_add_finrank_ker (vertexRelationMap G Λ)
  rw [ps_R_top G hC hn Λ hΛ, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, ps_card_I] at this
  omega

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
