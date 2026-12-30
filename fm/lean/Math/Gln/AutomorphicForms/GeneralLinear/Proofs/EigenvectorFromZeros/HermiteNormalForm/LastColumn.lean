import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.TriangularForm

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂.HeckeSeriesInvariance

section
variable {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)

theorem col_c (a : Fin (n + 1)) (r : Fin n) : (col n x : GL (Fin (n + 1)) R).val a r.castSucc = if a = r.castSucc then 1 else 0 := by
  rw [ColumnsBlocksConjugation.col_apply, dif_neg (fun h => absurd h.2 (ne_of_lt r.2)), add_zero]
theorem col_cl (i : Fin n) : (col n x : GL (Fin (n + 1)) R).val i.castSucc (Fin.last n) = x i := by
  rw [ColumnsBlocksConjugation.col_apply, if_neg (Fin.castSucc_lt_last i).ne, dif_pos ⟨i.2, rfl⟩, zero_add]; rfl
theorem col_last_last : (col n x : GL (Fin (n + 1)) R).val (Fin.last n) (Fin.last n) = 1 := by
  rw [ColumnsBlocksConjugation.col_apply, if_pos rfl, dif_neg (fun h => absurd h.1 (lt_irrefl n)), add_zero]
end

variable {F : Type} [NormedField F] [IsUltrametricDist F] {m : ℕ}

theorem good (π : Fˣ) (hπ : ‖π.val‖ < 1) {δ : ℝ} (hδ : δ < 1) (j : ℕ) {y : GL (Fin (m + 1 + 1)) F} (hy : Uni y)
    (l : Fin (m + 1 + 1) → ℤ) (hB : Omg δ (‖π.val‖ ^ j) (y * dg fun i => π ^ l i)) :
    ∃ (b : Fin (m + 1) → F) (n : GL (Fin (m + 1)) F) (ν : Fin (m + 1) → ℤ), (∀ i, ‖b i‖ ≤ 1) ∧ Uni n ∧ 0 ≤ ν ∧
      ∑ i, ν i = j ∧ (y * dg fun i => π ^ l i) =
        (col (m + 1) b : GL (Fin (m + 1 + 1)) F) * up (m + 1).le_succ (n * dg fun i => π ^ ν i) ∧
      ((∀ i, i ≠ 0 → ν i = 0) → IntegralMatrixGroup n) := by
  obtain ⟨f1, f2, f3⟩ := tri_facts π hπ hδ j hy l hB
  have hz : ∀ c : Fin (m + 1), y.val (Fin.last (m + 1)) c.castSucc = 0 := fun c => by
    rw [hy _ _ (Fin.le_last _), if_neg (Fin.castSucc_lt_last c).ne']
  obtain ⟨-, z2, z3⟩ := blk y.val y.inv y.val_inv y.inv_val hz
  have hn : Uni (⟨_, _, z2, z3⟩ : GL (Fin (m + 1)) F) := fun a b hab => by
    show y.val a.castSucc b.castSucc = _
    rw [hy _ _ (Fin.castSucc_le_castSucc_iff.2 hab)]
    simp only [Fin.castSucc_inj]
  refine ⟨fun i => y.val i.castSucc (Fin.last (m + 1)), ⟨_, _, z2, z3⟩, fun i => l i.castSucc, fun i => ?_, hn,
    fun i => f1 _, ?_, ?_, fun h => integralMatrixGroup_of_norm_det_eq_one (fun a b => ?_) (by rw [uni_det hn, norm_one])⟩
  · have := hB.1 i.castSucc (Fin.last (m + 1))
    rwa [tri_apply, f3, zpow_zero, Units.val_one, mul_one] at this
  · rw [Fin.sum_univ_castSucc, f3, add_zero] at f2; exact f2
  · apply Units.ext
    ext a b
    rw [tri_apply, Units.val_mul]
    refine Fin.lastCases ?_ (fun b => ?_) b
    · rw [mul_blockEmbed_last, f3, zpow_zero, Units.val_one, mul_one]
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [col_last_last, hy _ _ le_rfl, if_pos rfl]
      · rw [col_cl]
    · rw [mul_blockEmbed_castSucc]
      simp only [col_c, tri_apply]
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [hz, zero_mul]
        refine (Finset.sum_eq_zero fun r _ => ?_).symm
        rw [if_neg (Fin.castSucc_lt_last r).ne', zero_mul]
      · simp only [Fin.castSucc_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rfl
  · by_cases eb : b = 0
    · subst eb
      rw [hn a 0 (Fin.zero_le a)]; split_ifs <;> simp
    · have := hB.1 a.castSucc b.castSucc
      have hb0 : l b.castSucc = 0 := h b eb
      rw [tri_apply, hb0, zpow_zero, Units.val_one, mul_one] at this
      exact this

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
