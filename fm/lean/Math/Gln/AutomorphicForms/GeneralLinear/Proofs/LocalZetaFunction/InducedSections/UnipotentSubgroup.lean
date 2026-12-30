import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalSections.Induced
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.InvariantMeanUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSectionBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_add cont_uni)

section pure
variable {R : Type} [CommRing R] {i : ℕ}

theorem u0 {n j : ℕ} : (uni (0 : Blk n j → R) : GL (Fin n) R) = 1 := by
  apply Units.ext; ext a b
  show (1 + blk (0 : Blk n j → R) : Matrix _ _ R) a b = _
  simp [blk]

theorem u_neg {n j : ℕ} (x : Blk n j → R) : (uni x : GL (Fin n) R)⁻¹ = uni (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← uni_add, add_neg_cancel, u0]

theorem lowerEmbedding_mul_unipotent_val (y : GL (Fin i) R) (x : Blk (i + 1) 1 → R) : (io y * uni x).val = reindex (eC i 1) (eC i 1) (fromBlocks 1 (xm x) 0 y.val) := by
  rw [Units.val_mul, lowerEmbedding_val, unipotent_val_eq_reindex_swap_fromBlocks]
  simp [fromBlocks_multiply]

theorem lowerEmbedding_mul_unipotent_mul (y y' : GL (Fin i) R) (x x' : Blk (i + 1) 1 → R) : io y * uni x * (io y' * uni x') = io (y * y') * uni (sh y' x + x') := by
  rw [uni_add, lowerEmbedding_mul, mul_assoc, ← mul_assoc (uni x), unipotent_mul_lowerEmbedding]; group

theorem lowerEmbedding_mul_unipotent_inv (y : GL (Fin i) R) (x : Blk (i + 1) 1 → R) : (io y * uni x)⁻¹ = io y⁻¹ * uni (sh y⁻¹ (-x)) := by
  rw [_root_.mul_inv_rev, u_neg, ← lowerEmbedding_inv, unipotent_mul_lowerEmbedding]

theorem exists_eq_lowerEmbedding_mul_unipotent (y : GL (Fin (i + 1)) R) (hy : Uni y) : ∃ (y₂ : GL (Fin i) R) (x : Blk (i + 1) 1 → R), Uni y₂ ∧ y = io y₂ * uni x ∧
    (∀ r c, y₂.val r c = y.val r.succ c.succ) ∧ ∀ p, ∃ a b, a ≠ b ∧ x p = y.val a b := by
  set M : Matrix (Fin i) (Fin i) R := y.val.submatrix Fin.succ Fin.succ with hM
  have hMe : ∀ a b : Fin i, b ≤ a → M a b = if a = b then 1 else 0 := fun a b h => by
    rw [hM, submatrix_apply, hy _ _ (Fin.succ_le_succ_iff.2 h)]; simp
  have hd : M.det = 1 := by
    rw [det_of_isUpperTriangular (fun a b (h : b < a) => by rw [hMe a b h.le, if_neg h.ne'])]
    exact Finset.prod_eq_one fun a _ => by rw [hMe a a le_rfl, if_pos rfl]
  refine ⟨M.nonsingInvUnit (by rw [hd]; exact isUnit_one), mx (of fun (_ : Fin 1) s => y.val 0 s.succ), hMe, ?_, fun r c => rfl,
    fun p => ⟨0, Fin.succ _, (Fin.succ_ne_zero _).symm, rfl⟩⟩
  apply Units.ext
  rw [lowerEmbedding_mul_unipotent_val, xm_mx_cancel]
  show _ = reindex (eC i 1) (eC i 1) (fromBlocks 1 _ 0 M)
  ext r c
  obtain ⟨r, rfl⟩ := (eC i 1).surjective r
  obtain ⟨c, rfl⟩ := (eC i 1).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases r with r | r <;> rcases c with c | c
  · have := Fin.fin_one_eq_zero c; subst this
    have := Fin.fin_one_eq_zero r; subst this
    rw [e0, hy _ _ le_rfl]; simp
  · have := Fin.fin_one_eq_zero r; subst this
    rw [e0, eS]; simp
  · have := Fin.fin_one_eq_zero c; subst this
    rw [e0, eS, hy _ _ (Fin.zero_le _)]; simp [Fin.succ_ne_zero]
  · rw [eS, eS]; simp [hM]
end pure

section norm
variable {K : Type} [NormedField K] {i : ℕ}

theorem norm_sum_le_of_ultrametric₄ (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ∈ s, ‖f j‖ ≤ B) : ‖∑ j ∈ s, f j‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem sh_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (a : GL (Fin i) K) (ha : ∀ r c, ‖a.val r c‖ ≤ 1) (x : Blk (i + 1) 1 → K) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ p, ‖x p‖ ≤ B) (p : Blk (i + 1) 1) : ‖sh a x p‖ ≤ B := by
  show ‖(xm x * a.val) _ _‖ ≤ B
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_ultrametric₄ hu _ _ hB fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hx _) (ha _ _) (norm_nonneg _) hB).trans (by rw [mul_one])

def Up (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (U : Subgroup (GL (Fin i) K)) (hI : ∀ y ∈ U, ∀ r c, ‖y.val r c‖ ≤ 1) (t : K) : Subgroup (GL (Fin (i + 1)) K) where
  carrier := {g | ∃ y ∈ U, ∃ x : Blk (i + 1) 1 → K, (∀ p, ‖x p‖ ≤ ‖t‖) ∧ g = io y * uni x}
  one_mem' := ⟨1, U.one_mem, 0, by simp, by rw [lowerEmbedding_one, u0, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨y, hy, x, hx, rfl⟩ ⟨y', hy', x', hx', rfl⟩
    exact ⟨y * y', U.mul_mem hy hy', sh y' x + x', fun p => (hu _ _).trans (max_le (sh_le hu y' (hI y' hy') x (norm_nonneg _) hx p) (hx' p)), lowerEmbedding_mul_unipotent_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨y, hy, x, hx, rfl⟩
    exact ⟨y⁻¹, U.inv_mem hy, sh y⁻¹ (-x), sh_le hu y⁻¹ (hI _ (U.inv_mem hy)) (-x) (norm_nonneg _) (fun p => by simpa using hx p), lowerEmbedding_mul_unipotent_inv _ _⟩

theorem norm_lowerEmbedding_mul_unipotent_le_one (y : GL (Fin i) K) (hy : ∀ r c, ‖y.val r c‖ ≤ 1) (x : Blk (i + 1) 1 → K) (hx : ∀ p, ‖x p‖ ≤ 1) (r c : Fin (i + 1)) : ‖(io y * uni x).val r c‖ ≤ 1 := by
  rw [lowerEmbedding_mul_unipotent_val]
  obtain ⟨r, rfl⟩ := (eC i 1).surjective r
  obtain ⟨c, rfl⟩ := (eC i 1).surjective c
  rcases r with r | r <;> rcases c with c | c
  · simp [Subsingleton.elim r c]
  · simpa [xm] using hx ⟨(eC i 1 (Sum.inl r), eC i 1 (Sum.inr c)), by simp [val_eC_inl, val_eC_inr]⟩
  · simp
  · simpa using hy r c
end norm

end GeneralLinearForms.Proofs₂.LocalSectionBigCell
