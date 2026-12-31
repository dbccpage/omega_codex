import Gln.ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.SmallElementsCommute

set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator

namespace ArtinGaloisProofs.e_jordan

theorem eq_inv_sub {n : ℕ} (g1 g2 : GL (Fin n) ℂ) :
    ((g1⁻¹ * g2 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1 =
      ((g1⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ((g2 : Matrix (Fin n) (Fin n) ℂ) - g1) := by
  rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

theorem jordan_unitary (n : ℕ) : ∃ J : ℕ, ∀ H : Subgroup (GL (Fin n) ℂ), Finite H →
    (∀ h ∈ H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
      unitary (Matrix (Fin n) (Fin n) ℂ)) →
    ∃ A : Subgroup (GL (Fin n) ℂ), A ≤ H ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      A.relIndex H ≤ J := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    (by norm_num : (0:ℝ) < 1 / 4)
  refine ⟨Nat.card t, fun H hH hU => ?_⟩
  let S : Set (GL (Fin n) ℂ) := {g | g ∈ H ∧ ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < 1 / 2}
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x :=
    fun x hx y hy => small_comm H hU x hx.1 y hy.1 hx.2 hy.2
  refine ⟨Subgroup.closure S, (Subgroup.closure_le _).2 (fun g hg => hg.1), ?_, ?_⟩
  · intro a ha b hb
    have := (Subgroup.isMulCommutative_closure (k := S) (fun x hx y hy _ => hcomm x hx y hy)).is_comm.comm (⟨a, ha⟩ : Subgroup.closure S) ⟨b, hb⟩
    exact congrArg Subtype.val this
  · rw [Subgroup.relIndex, Subgroup.index]
    have : Finite t := ht.to_subtype
    have hmem : ∀ h : H, ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈
        Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      intro h
      have e := norm_mul_unitary_matrix (1 : Matrix (Fin n) (Fin n) ℂ) _ (hU _ h.2)
      rw [Matrix.one_mul] at e
      rw [mem_closedBall_zero_iff, e]
    have hc : ∀ h : H, ∃ y ∈ t, dist ((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) y < 1 / 4 := by
      intro h
      simpa [Metric.mem_ball] using Set.mem_iUnion₂.1 (hcov (hmem h))
    choose ctr hctr hdist using hc
    let f : H ⧸ (Subgroup.closure S).subgroupOf H → t := fun q => ⟨ctr q.out, hctr _⟩
    have hf : Function.Injective f := by
      intro q1 q2 hq
      have he : ctr q1.out = ctr q2.out := congrArg Subtype.val hq
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      apply Subgroup.subset_closure
      refine ⟨(q1.out⁻¹ * q2.out).2, ?_⟩
      have h1 := hdist q1.out
      have h2 := hdist q2.out
      rw [he] at h1
      rw [dist_eq_norm] at h1 h2
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [eq_inv_sub, norm_unitary_mul_matrix _ _ (hU _ (H.inv_mem q1.out.2))]
      calc ‖((q2.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - (q1.out : GL (Fin n) ℂ)‖
          ≤ ‖((q2.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - ctr q2.out‖ +
            ‖ctr q2.out - ((q1.out : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / 4 + 1 / 4 := by
            rw [norm_sub_rev (ctr q2.out)]
            exact add_lt_add h2 h1
        _ = 1 / 2 := by norm_num
    exact Nat.card_le_card_of_injective f hf

end ArtinGaloisProofs.e_jordan
