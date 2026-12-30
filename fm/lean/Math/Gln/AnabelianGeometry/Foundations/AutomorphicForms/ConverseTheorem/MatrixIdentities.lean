import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.KernelTranslate
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace ConverseTheoremMatrixIdentities
variable {K : Type} [Field K] {k : ℕ}
def ex (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (u : Fin (k + 1) → K) : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
  of (Fin.snoc (fun a => Fin.snoc (M a) (u a)) (Fin.snoc 0 1))
theorem ex_mul (M M' : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (u u') : ex M u * ex M' u' = ex (M * M') (M *ᵥ u' + u) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [ex, mul_apply, Fin.sum_univ_castSucc (n := k + 1), mulVec, dotProduct]
theorem ex_col (u : Fin (k + 1) → K) : ex 1 u = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [ex, Matrix.sum_apply, single_apply, one_apply, (Fin.castSucc_ne_last _).symm]
theorem ex_one : ex (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) 0 = 1 := by simp [ex_col]
theorem isUp (h : GL (Fin (k + 1)) K) (g) : IsUp h g ↔ g.val = ex h.val 0 := by
  constructor
  · rintro ⟨u1, u2⟩
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [ex, u1, u2]
  · intro e
    refine ⟨fun a b => by simp [e, ex], fun a => ?_⟩
    induction a using Fin.lastCases <;> simp [e, ex]
theorem up_val (h : GL (Fin (k + 1)) K) : (up h).val = ex h.val 0 := by
  have e : ∃ g, IsUp h g := ⟨⟨ex h.val 0, ex h⁻¹.val 0, by simp [ex_mul, ex_one], by simp [ex_mul, ex_one]⟩, (isUp _ _).2 rfl⟩
  rw [up, dif_pos e]; exact (isUp _ _).1 e.choose_spec
theorem col_val (u : Fin (k + 1) → K) : (col u).val = ex 1 u := by
  have e : ∃ g : GL (Fin (k + 2)) K, g.val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) :=
    ⟨⟨ex 1 u, ex 1 (-u), by simp [ex_mul, ex_one], by simp [ex_mul, ex_one]⟩, ex_col u⟩
  rw [col, dif_pos e, e.choose_spec, ex_col]
theorem cy_val_apply_eq_ite_finRotate (a b) : (cy k K).val a b = if a = finRotate _ b then 1 else 0 := by
  have e : ∃ g : GL (Fin k) K, ∀ a b, g.val a b = if a = finRotate k b then 1 else 0 :=
    ⟨⟨of fun a b => if a = finRotate k b then 1 else 0, of fun a b => if b = finRotate k a then 1 else 0,
      by ext a b; obtain ⟨a, rfl⟩ := (finRotate k).surjective a; obtain ⟨b, rfl⟩ := (finRotate k).surjective b; simp [mul_apply, one_apply, -finRotate_apply], by ext a b; simp [mul_apply, one_apply, eq_comm]⟩, fun _ _ => rfl⟩
  rw [cy, dif_pos e, e.choose_spec]
theorem cy_conj_apply_finRotate (h : GL (Fin (k + 2)) K) (a b) : (cy (k + 2) K * h * (cy (k + 2) K)⁻¹).val (finRotate _ a) (finRotate _ b) = h.val a b := by
  generalize e : cy (k + 2) K * h * (cy (k + 2) K)⁻¹ = M
  have : (M * cy (k + 2) K).val (finRotate _ a) b = (cy (k + 2) K * h).val (finRotate _ a) b := by rw [← e, inv_mul_cancel_right]
  simpa [mul_apply, cy_val_apply_eq_ite_finRotate, -finRotate_apply] using this
end ConverseTheoremMatrixIdentities
open ConverseTheoremMatrixIdentities in
theorem matrix_identities_hold : Mx := by
  intro K _ k
  refine ⟨fun h => ⟨(isUp _ _).2 (up_val h), fun h' => Units.ext (by simp [up_val, ex_mul])⟩,
    fun u => ⟨by rw [col_val, ex_col], fun u' => Units.ext (by simp [col_val, ex_mul, add_comm]), fun h => Units.ext (by simp [col_val, up_val, ex_mul])⟩,
    cy_val_apply_eq_ite_finRotate, fun n hn => ?_⟩
  have c := cy_conj_apply_finRotate (up n)
  have c1 := fun a b : Fin (k + 1) => c a.castSucc b.castSucc
  have c2 := fun a : Fin (k + 1) => c a.castSucc (Fin.last _)
  have c3 := fun a : Fin (k + 1) => c (Fin.last _) a.castSucc
  have c4 := c (Fin.last _) (Fin.last _)
  simp only [WhittakerUnfolding.rot_cs, finRotate_last, up_val, ex, of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at c1 c2 c3 c4
  refine ⟨fun a b h => ?_, ?_, fun a b h => ?_, ?_⟩
  · induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [up_val, ex, (Fin.castSucc_ne_last _).symm]
    exact hn _ _ (by simpa using h)
  · simp [Lo.sd, Fin.sum_univ_castSucc (n := k), up_val, ex, Fin.succ_castSucc, -Fin.castSucc_succ]
  · induction a using Fin.cases <;> induction b using Fin.cases
    · rw [c4, if_pos rfl]
    · rw [c3, if_neg (Fin.succ_ne_zero _).symm]
    · rw [c2, if_neg (Fin.succ_ne_zero _)]
    · rw [c1, hn _ _ (by simpa using h)]; simp
  · rw [Lo.sd, Fin.sum_univ_succ, Fin.castSucc_zero, c3, zero_add]
    simp only [← Fin.succ_castSucc, c1, Lo.sd]
end PadicSections.G.FunctionFieldLanglands.Cv
