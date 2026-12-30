import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.Extension

namespace AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
noncomputable section

theorem orthonormalBasisExistence_holds : OrthonormalBasisExistence := by
  intro E _ K _ _ j h N hN H
  have key : ∀ l : ℕ, l ≤ h → ∃ e : Fin l → Fin h → E, IsOrthonormalFamilyFor N (fun a b => j (e a b)) := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun y => ?_⟩
      have hy : y = 0 := Subsingleton.elim _ _
      subst hy
      rw [Fin.sum_univ_zero, norm_zero, normOn_zero hN]
    | succ l ih =>
      intro hl
      obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨w, hw⟩ := exists_out j (Nat.lt_of_succ_le hl) (fun a b => j (e a b))
      obtain ⟨y, ρ, hd, hmin⟩ := H l e w he hw
      have hρ : j ρ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hd
        exact hw (fun a => j (y a)) (sub_eq_zero.1 (hN.eq_zero _ hd))
      refine ⟨Fin.snoc e (ρ⁻¹ • (w - ∑ a, y a • e a)), ?_⟩
      have hfam : (fun (a : Fin (l + 1)) (b : Fin h) =>
          j ((Fin.snoc e (ρ⁻¹ • (w - ∑ a, y a • e a)) : Fin (l + 1) → Fin h → E) a b)) =
          (Fin.snoc (fun (a : Fin l) (b : Fin h) => j (e a b))
            ((j ρ)⁻¹ • ((fun b => j (w b)) - ∑ a, j (y a) • fun b => j (e a b))) :
            Fin (l + 1) → Fin h → K) := by
        funext a
        induction a using Fin.lastCases with
        | last =>
          funext b
          simp [Finset.sum_apply, map_sum]
        | cast i =>
          funext b
          simp
      rw [hfam]
      exact on_snoc hN he (fun b => j (w b)) (fun a => j (y a)) (j ρ) hρ hd hmin
  obtain ⟨e, he⟩ := key h le_rfl
  refine ⟨Matrix.of fun b a => e a b, fun x => ?_⟩
  have hx : ((Matrix.of fun b a => e a b).map j).mulVec x = ∑ a, x a • fun b => j (e a b) := by
    funext b
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hx]
  exact he x

end
end AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
