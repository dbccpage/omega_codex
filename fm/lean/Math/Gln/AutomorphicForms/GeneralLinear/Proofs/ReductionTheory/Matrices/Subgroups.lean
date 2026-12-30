import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.SubgroupClosure

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {R : Type} [CommRing R] {n : ℕ}

theorem lastRow_eq_val_pred₃ (hn : 0 < n) (g : GL (Fin n) R) : lastRow₄ g = g.val ⟨n - 1, by omega⟩ := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · rw [if_pos (by simp; omega)]
  · intro c _ hc
    have : c.val + 1 ≠ n := fun e => hc (Fin.ext (by simp; omega))
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unipotent_iff_columnUnipotent_zero (g : GL (Fin n) R) : Uni g ↔ IsUnipotentTrivialColumns₂ 0 g :=
  ⟨fun h => ⟨h, fun _ _ hb => absurd hb (Nat.not_lt_zero _)⟩, fun h => h.1⟩

theorem uni_iff_zs1 (g : GL (Fin n) R) : Uni g ↔ IsUnipotentTrivialColumns₂ 1 g := by
  refine ⟨fun h => ⟨h, fun a b hb hab => ?_⟩, fun h => h.1⟩
  have hb' : b ≤ a := Fin.le_def.2 (by omega)
  rw [h a b hb', if_neg hab]

theorem Zs_self_iff_eq_one (g : GL (Fin n) R) : IsUnipotentTrivialColumns₂ n g ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ columnUnipotent_one n⟩
  apply Units.ext; ext a b
  rw [Units.val_one, one_apply]
  by_cases hab : a = b
  · subst hab; rw [h.1 a a le_rfl]
  · rw [h.2 a b b.2 hab, if_neg hab]

theorem mirabolicChain_self (g : GL (Fin n) R) : IsUnipotentFromRow n g := fun a _ ha _ => absurd a.2 (by omega)

theorem mirabolic_pred_iff_lastRow_eq (hn : 0 < n) (g : GL (Fin n) R) : IsUnipotentFromRow (n - 1) g ↔ lastRow₄ g = lastRow₄ 1 := by
  rw [lastRow_eq_val_pred₃ hn, lastRow_eq_val_pred₃ hn, Units.val_one]
  constructor
  · intro hq; funext b
    rw [one_apply]
    exact hq _ b le_rfl (Fin.le_def.2 (by simp; omega))
  · intro e a b ha hb
    have hL : a = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hL]
    have := congrFun e b
    rw [one_apply] at this
    exact this

theorem det_uni {g : GL (Fin n) R} (h : Uni g) : GeneralLinearGroup.det g = 1 := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, Units.val_one, det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]
  · intro i j hij
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [h i j (le_of_lt hij), if_neg hne]

theorem main : GeneralLinearForms.ReductionTheory.UnipotentSubgroupClosure := by
  intro R _ n
  exact ⟨fun p => ⟨mirabolic_one₂ p, fun _ _ => mirabolic_mul₂, fun _ => mirabolicChain_inv⟩,
    fun l => ⟨columnUnipotent_one l, fun _ _ => columnUnipotent_mul₃, fun _ => columnUnipotent_inv₃⟩,
    fun g => ⟨unipotent_iff_mirabolic_zero g, unipotent_iff_columnUnipotent_zero g, uni_iff_zs1 g, Zs_self_iff_eq_one g, mirabolicChain_self g, fun hn => mirabolic_pred_iff_lastRow_eq hn g, det_uni⟩⟩

end GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups
