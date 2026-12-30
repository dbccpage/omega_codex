import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.SmallElements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem hypO1_rankTwoExample (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) : PowerTrivialModLevel p plφ V := by
  obtain ⟨N, hN⟩ := exists_ball_subset_of_isOpen V hV
  refine ⟨N + 2, fun k => ?_⟩
  set s : MultiplicativePadicPlane p → MultiplicativePadicPlane p := fun x => Multiplicative.ofAdd
    ![0, ((p ^ (k + (N + 2)) : ℕ) : ℤ_[p]) * Multiplicative.toAdd x 0] with hsdef
  have hφ : ∀ x, (plφ ^ p ^ (k + (N + 2)) : MulAut (MultiplicativePadicPlane p)) x = x * s x :=
    fun x => plφ_pow_eq _ x
  have hsN : ∀ x, s x ∈ NN p k V := by
    intro x
    apply small_NN hN k
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [hsdef, toAdd_ofAdd, Matrix.cons_val_zero, norm_zero]; exact (Pn_pos_rankTwo _).le
    · simp only [hsdef, toAdd_ofAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      refine (norm_pmul _ _).trans (Pn_le_Pn_of_ge (by omega))
  have hsV : ∀ x, s x ∈ V := fun x => (hsN x).1
  refine ⟨fun x => ?_, fun y _ => ?_, fun V' hV'1 hV'2 lam hlam x hx => ?_⟩
  · rw [hφ]; exact Subgroup.mul_mem_cancel_right V (hsV x)
  · rw [hφ, inv_mul_cancel_left]; exact hsN y
  · set t : MultiplicativePadicPlane p := Multiplicative.ofAdd
      ![0, (p : ℤ_[p]) ^ (k + N) * Multiplicative.toAdd x 0] with htdef
    have htN : t ∈ NN p k V := by
      apply small_NN hN k
      intro i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [htdef, toAdd_ofAdd, Matrix.cons_val_zero, norm_zero]; exact (Pn_pos_rankTwo _).le
      · simp only [htdef, toAdd_ofAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact norm_pmul _ _
    have htV' : t ∈ V' := hV'1 (Subgroup.subset_closure htN)
    have hst : s x = t ^ (p ^ 2) := by
      apply Multiplicative.toAdd.injective
      funext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp [hsdef, htdef]
      · simp only [hsdef, htdef, toAdd_pow, toAdd_ofAdd, Pi.smul_apply, nsmul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast
        ring
    rw [hφ, hlam.2 _ hx _ (hst ▸ V'.pow_mem htV' _), add_sub_cancel_left, hst,
      plane_isHom_map_pow hlam htV', norm_mul]
    push_cast
    rw [PadicInt.norm_p_pow]
    have h1 := PadicInt.norm_le_one (lam t)
    have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := (Pn_pos_rankTwo 2).le
    have e : (p : ℝ) ^ (-((2 : ℕ) : ℤ)) = (p : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [← e]
    nlinarith

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
