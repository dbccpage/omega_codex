import Mathlib
noncomputable section
open Filter Topology
namespace ArtinSoluble.X.A12.DerivativeAlongBasis
variable {ι B : Type} [Fintype ι] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem hasDerivAt_of_basis (e : B → ℝ → Bˣ) (he : ∀ X t, (e X t : B) = NormedSpace.exp (t • X)) (add : ∀ X s t, e X (s + t) = e X s * e X t)
    (b : ι → B) (c : ι → B →L[ℝ] ℝ) (hb : ∀ X, ∑ i, c i X • b i = X) {f : Bˣ → ℂ} {D : ι → Bˣ → ℂ} (cont : ∀ i, Continuous (D i))
    (der : ∀ i g, HasDerivAt (fun t => f (g * e (b i) t)) (D i g) 0) (X : B) (g : Bˣ) :
    HasDerivAt (fun t => f (g * e X t)) (∑ i, c i X • D i g) 0 := by
  have e0 (X) : e X 0 = 1 := Units.ext (by simp [he])
  have ec (X) : Continuous (e X) := Units.isOpenEmbedding_val.continuous_iff.2 (by
    simp only [Function.comp_def, he]
    exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const X t).continuousAt)
  have ed (X) : HasStrictDerivAt (fun t => (e X t : B)) X 0 := by simpa [he] using hasStrictDerivAt_exp_smul_const X (0 : ℝ)
  replace der (i g s) : HasDerivAt (fun t => f (g * e (b i) t)) (D i (g * e (b i) s)) s := by
    have := der i (g * e (b i) s)
    rw [← sub_self s] at this
    simpa only [mul_assoc, ← add, add_sub_cancel] using this.comp_sub_const s s
  have key (s : Finset ι) : ∃ Φ : B → Bˣ, Continuous Φ ∧ Φ 0 = 1 ∧ HasStrictFDerivAt (fun x => (Φ x : B)) (∑ i ∈ s, (c i).smulRight (b i)) 0 ∧
      HasFDerivAt (fun x => f (g * Φ x)) (∑ i ∈ s, (c i).smulRight (D i g)) 0 := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨fun _ => 1, continuous_const, rfl, hasStrictFDerivAt_const _ _, hasFDerivAt_const _ _⟩
    | cons i s _ ih =>
      obtain ⟨Φ, Φc, Φ0, u, v⟩ := ih
      simp only [Finset.sum_cons]
      refine ⟨fun x => Φ x * e (b i) (c i x), Φc.mul ((ec _).comp (c i).continuous), by simp [Φ0, e0], ?_, ?_⟩
      · refine (u.mul' ((HasStrictDerivAt.hasStrictFDerivAt (x := c i 0) (by rw [map_zero]; exact ed (b i))).comp 0
          (c i).hasStrictFDerivAt)).congr_fderiv ?_
        ext; simp [Φ0, e0]
      suffices HasFDerivAt (fun x => f (g * Φ x * e (b i) (c i x)) - f (g * Φ x)) ((c i).smulRight (D i g)) 0 by
        simpa only [sub_add_cancel, mul_assoc] using this.fun_add v
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine .trans_isBigO (.of_bound fun ε ε0 => ?_) ((c i).isBigO_id _)
      have : Continuous fun y : B × ℝ => D i (g * Φ y.1 * e (b i) y.2) := (cont i).comp ((continuous_const.mul Φc.fst').mul (ec _).snd')
      obtain ⟨U, hU, V, hV, sub⟩ := mem_nhds_prod_iff.1 (this.tendsto' (0, 0) (D i g) (by simp [Φ0, e0]) (Metric.closedBall_mem_nhds _ ε0))
      obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hV
      filter_upwards [hU, (c i).continuous.tendsto' 0 0 (map_zero _) (Metric.ball_mem_nhds _ δ0)] with x m l
      have := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
        (fun t _ => ((der i (g * Φ x) t).fun_sub ((hasDerivAt_id t).smul_const (D i g))).hasDerivWithinAt)
        (fun t h => by rw [one_smul]; exact mem_closedBall_iff_norm.1 (@sub (x, t) ⟨m, hδ h⟩)) (Metric.mem_ball_self δ0) l
      rw [sub_right_comm] at this
      simpa [Φ0, e0] using this
  obtain ⟨Φ, -, Φ0, u, v⟩ := key .univ
  rw [show ∑ i, (c i).smulRight (b i) = (ContinuousLinearEquiv.refl ℝ B : B →L[ℝ] B) by ext; simp [hb]] at u
  have one : (Φ 0 : B) = e X 0 := by rw [Φ0, e0]
  have inv := u.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ed X).hasDerivAt one
  refine ((v.comp_hasDerivAt_of_eq 0 inv ?_).congr_deriv (by simp)).congr_of_eventuallyEq ?_
  · rw [Function.comp_apply, ← one]; exact u.localInverse_apply_image.symm
  have t := (ed X).hasDerivAt.continuousAt.tendsto
  rw [← one] at t
  exact (t.eventually u.eventually_right_inverse).mono fun _ h => congrArg (fun x => f (g * x)) (Units.ext h.symm)

end ArtinSoluble.X.A12.DerivativeAlongBasis
