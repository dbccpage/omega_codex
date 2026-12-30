import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.KernelTranslate
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.FiniteCosets
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ}
theorem mem_maximalCompact_of_valuation_det_eq_one {h : GL (Fin k) K} (a : Lo.Int O h) (b : O.valuation h.val.det = 1) : h ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  let M : Matrix (Fin k) (Fin k) O := of fun i j => ⟨_, a i j⟩
  have : (M.det : K) = h.val.det := O.subtype.map_det M
  exact ⟨((isUnit_iff_isUnit_det M).2 ((O.valuation_eq_one_iff _).2 (this ▸ b))).unit, Units.ext rfl⟩
theorem ite_mem (p : Prop) [Decidable p] : (if p then 1 else 0 : K) ∈ O := by split_ifs; exacts [O.one_mem, O.zero_mem]
def tv {p q : Fin k} (h : p ≠ q) (c : K) : GL (Fin k) K := ⟨transvection p q c, transvection p q (-c),
  by rw [transvection_mul_transvection_same _ _ h]; simp, by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem tv_inv_mul_pw_mul_tv_mem_Kg (hu : IsUniformizerOfValuationSubring O π) {p q : Fin k} (h : p ≠ q) {ε : K} (hε : ε = 1 ∨ ε = -1) :
    (tv h.symm (ε / π))⁻¹ * Lo.pw π (Pi.single p 1 - Pi.single q 1) * tv h (ε / π) ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  have e : ((tv h.symm (ε / π))⁻¹ * Lo.pw π (Pi.single p 1 - Pi.single q 1) * tv h (ε / π)).val =
      transvection q p (-(ε / π)) * (Lo.pw π (Pi.single p 1 - Pi.single q 1)).val * transvection p q (ε / π) := rfl
  have p1 : (π : K) ∈ O := by simpa using (hu.zpow 1).2 zero_le_one
  refine mem_maximalCompact_of_valuation_det_eq_one (fun a b => ?_) (by
    rw [e, det_mul, det_mul, det_pw_eq_zpow_sum, det_transvection_of_ne _ _ h, det_transvection_of_ne _ _ h.symm]; simp [Finset.sum_sub_distrib])
  rw [e, uniformizerDiagonal_val₃]
  have h' := h.symm
  by_cases hb : b = q
  · subst hb
    rw [mul_transvection_apply_same]
    by_cases ha : a = b
    · subst ha; rcases hε with rfl | rfl <;> simp [h, h', neg_div, -mul_diagonal]
    · simp only [transvection_mul_apply_of_ne _ _ _ _ ha]
      by_cases hp : a = p
      · subst hp; rcases hε with rfl | rfl <;> simp [h, h', neg_div]
      · simp [ha, hp]
  · rw [mul_transvection_apply_of_ne _ _ _ _ hb]
    by_cases ha : a = q
    · subst ha
      rw [transvection_mul_apply_same]
      by_cases hp : p = b
      · subst hp; rcases hε with rfl | rfl <;> simp [h, h', neg_div]
      · simp [Ne.symm hb, hp]
    · rw [transvection_mul_apply_of_ne _ _ _ _ ha, diagonal_apply]
      split_ifs
      · by_cases hp : a = p
        · subst hp; simp [h, p1]
        · simp [ha, hp]
      · exact O.zero_mem
variable (mx : Mx)
include mx
theorem up_hom (h h' : GL (Fin (k + 1)) K) : up (h * h') = up h * up h' := ((mx K k).1 h).2 h'
theorem up_1 : up (1 : GL (Fin (k + 1)) K) = 1 := by simpa using up_hom mx (1 : GL (Fin (k + 1)) K) 1
theorem upperBlockEmbedding_inv (h : GL (Fin (k + 1)) K) : up h⁻¹ = (up h)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← up_hom mx, inv_mul_cancel, up_1 mx]
theorem up_K {h : GL (Fin (k + 1)) K} (a : h ∈ Lo.IntegralGeneralLinearSubgroup O _) : up h ∈ Lo.IntegralGeneralLinearSubgroup O _ := by
  have : ∀ h : GL (Fin (k + 1)) K, Lo.Int O h → Lo.Int O (up h) := fun h e i j => by
    obtain ⟨u1, u2⟩ := ((mx K k).1 h).1
    induction i using Fin.lastCases with
    | last => rw [(u2 _).2]; exact ite_mem _
    | cast i => induction j using Fin.lastCases with
      | last => rw [(u2 _).1]; exact ite_mem _
      | cast j => rw [u1]; exact e _ _
  exact mem_Kg_iff_integral_and_inv_integral.2 ⟨this _ (mem_Kg_iff_integral_and_inv_integral.1 a).1, upperBlockEmbedding_inv mx h ▸ this _ (mem_Kg_iff_integral_and_inv_integral.1 a).2⟩
theorem upperBlockEmbedding_diagonalPow (a : Fin (k + 1) → ℤ) : up (Lo.pw π a) = Lo.pw π (Fin.snoc a 0) := Units.ext (by
  obtain ⟨u1, u2⟩ := ((mx K k).1 (Lo.pw π a)).1
  ext i j
  induction i using Fin.lastCases with
  | last => rw [(u2 _).2, uniformizerDiagonal_val₃, diagonal_apply]; simp [eq_comm]
  | cast i => induction j using Fin.lastCases with
    | last => rw [(u2 _).1, uniformizerDiagonal_val₃, diagonal_apply]; simp
    | cast j => rw [u1, uniformizerDiagonal_val₃, uniformizerDiagonal_val₃, diagonal_apply, diagonal_apply]; simp)
theorem cyclicPermMatrix_mem_maximalCompact : cy (k + 2) K ∈ Lo.IntegralGeneralLinearSubgroup O _ := by
  have c := (mx K k).2.2.1
  have : (cy (k + 2) K)⁻¹.val = (cy (k + 2) K).valᵀ := Units.inv_eq_of_mul_eq_one_left (by
    ext a b; simp [mul_apply, c, one_apply, -finRotate_apply, eq_comm])
  exact mem_Kg_iff_integral_and_inv_integral.2 ⟨fun a b => c a b ▸ ite_mem _, fun a b => by rw [this, transpose_apply, c]; exact ite_mem _⟩
theorem cyclicPermMatrix_conj_finRotate_apply (h : GL (Fin (k + 2)) K) (a b) : (cy (k + 2) K * h * (cy (k + 2) K)⁻¹).val (finRotate _ a) (finRotate _ b) = h.val a b := by
  have c := (mx K k).2.2.1
  generalize e : cy (k + 2) K * h * (cy (k + 2) K)⁻¹ = M
  have : (M * cy (k + 2) K).val (finRotate _ a) b = (cy (k + 2) K * h).val (finRotate _ a) b := by rw [← e, inv_mul_cancel_right]
  simpa [mul_apply, c, -finRotate_apply] using this
omit mx in
def dn (h : GL (Fin (k + 1)) K) : GL (Fin (k + 2)) K := cy (k + 2) K * up h * (cy (k + 2) K)⁻¹
theorem dn_hom (h h' : GL (Fin (k + 1)) K) : dn (h * h') = dn h * dn h' := by simp [dn, up_hom mx, mul_assoc]
theorem dn_1 : dn (1 : GL (Fin (k + 1)) K) = 1 := by simp [dn, up_1 mx]
theorem dn_K {h : GL (Fin (k + 1)) K} (a : h ∈ Lo.IntegralGeneralLinearSubgroup O _) : dn h ∈ Lo.IntegralGeneralLinearSubgroup O _ := mul_mem (mul_mem (cyclicPermMatrix_mem_maximalCompact mx) (up_K mx a)) (inv_mem (cyclicPermMatrix_mem_maximalCompact mx))
theorem lowerBlockEmbedding_diagonalPow (a : Fin (k + 1) → ℤ) : dn (Lo.pw π a) = Lo.pw π (Fin.cons 0 a) := Units.ext (by
  ext i j
  obtain ⟨i, rfl⟩ := (finRotate (k + 2)).surjective i
  obtain ⟨j, rfl⟩ := (finRotate (k + 2)).surjective j
  rw [dn, cyclicPermMatrix_conj_finRotate_apply mx, upperBlockEmbedding_diagonalPow mx, uniformizerDiagonal_val₃, uniformizerDiagonal_val₃, diagonal_apply, diagonal_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  induction i using Fin.lastCases with
  | last => rw [finRotate_last]; simp
  | cast i => rw [rot_cs]; simp)
theorem col_apply (u : Fin (k + 1) → K) (a b) : (col u).val a b = (if a = b then 1 else 0) + if b = Fin.last _ then (Fin.snoc u 0 : Fin (k + 2) → K) a else 0 := by
  rw [((mx K k).2.1 u).1, Matrix.add_apply, one_apply, Matrix.sum_apply]
  congr 1
  induction a using Fin.lastCases <;> simp [single_apply, ite_and, eq_comm, (Fin.castSucc_lt_last _).ne']
theorem col_up (u : Fin (k + 1) → K) : Lo.Up (col u) ∧ Lo.sd (col u) = u (Fin.last k) := by
  refine ⟨fun a b h => ?_, ?_⟩
  · rw [col_apply mx]
    by_cases e : b = Fin.last _
    · subst e; rw [Fin.last_le_iff.1 h]; simp
    · simp [e]
  · simp [Lo.sd, col_apply mx, (Fin.castSucc_lt_succ).ne]
theorem col_K {u : Fin (k + 1) → K} (h : ∀ i, u i ∈ O) : col u ∈ Lo.IntegralGeneralLinearSubgroup O _ := by
  refine mem_maximalCompact_of_valuation_det_eq_one (fun a b => ?_) (by rw [up_det (col_up mx u).1, map_one])
  rw [col_apply mx]
  refine add_mem (ite_mem _) ?_
  split_ifs
  · induction a using Fin.lastCases <;> simp [h]
  · exact O.zero_mem
theorem cell (hu : IsUniformizerOfValuationSubring O π) {ε : K} (hε : ε = 1 ∨ ε = -1) (h : GL (Fin (k + 1)) K) : ∃ n, ∃ u ∈ Lo.IntegralGeneralLinearSubgroup O (k + 2), Lo.Up n ∧ Lo.sd n = ε * h⁻¹.val (Fin.last k) 0 / π ∧
    cy (k + 2) K * up (h * Lo.pw π (Pi.single (Fin.last k) 1 + 1)) * col (Pi.single (Fin.last k) (ε / π)) = n * dn h * Lo.pw π 1 * u := by
  have pq := (Fin.castSucc_lt_last (Fin.last k)).ne
  have e1 : col (Pi.single (Fin.last k) (ε / π)) = tv pq (ε / π) := Units.ext (by
    rw [((mx K k).2.1 _).1, Finset.sum_eq_single (Fin.last k) (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]; rfl)
  have e2 : up (Lo.pw π (Pi.single (Fin.last k) 1 + 1)) = Lo.pw π (fun _ => 1) * Lo.pw π (Pi.single (Fin.last k).castSucc 1 - Pi.single (Fin.last (k + 1)) 1) := by
    rw [upperBlockEmbedding_diagonalPow mx, ← uniformizerDiagonal_add]; congr 1; funext i
    induction i using Fin.lastCases <;> simp [Pi.single_apply, pq.symm, add_comm]
  have e3 : ∀ a b, (up h * tv pq.symm (ε / π) * (up h)⁻¹).val a b = (if a = b then 1 else 0) + if a = Fin.last _ then ε / π * (up h⁻¹).val (Fin.last k).castSucc b else 0 := fun a b => by
    rw [Units.val_mul, Units.val_mul, show (tv pq.symm (ε / π)).val = 1 + single _ _ (ε / π) from rfl, mul_add, add_mul, mul_one, Units.mul_inv, Matrix.add_apply, one_apply, ← upperBlockEmbedding_inv mx]
    simp [mul_apply, single_apply, ite_and, (((mx K k).1 h).1.2 _).1]
  refine ⟨cy (k + 2) K * (up h * tv pq.symm (ε / π) * (up h)⁻¹) * (cy (k + 2) K)⁻¹, _, mul_mem (cyclicPermMatrix_mem_maximalCompact mx) (tv_inv_mul_pw_mul_tv_mem_Kg hu pq hε), fun a b hab => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (finRotate (k + 2)).surjective a
    obtain ⟨b, rfl⟩ := (finRotate (k + 2)).surjective b
    rw [cyclicPermMatrix_conj_finRotate_apply mx, e3]
    simp only [EmbeddingLike.apply_eq_iff_eq, add_eq_left]
    split_ifs with e
    · rw [e, finRotate_last, Fin.le_zero_iff, ← finRotate_last, EmbeddingLike.apply_eq_iff_eq] at hab
      rw [hab, (((mx K k).1 _).1.2 _).1, if_neg pq, mul_zero]
    · rfl
  · rw [Lo.sd, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, ← rot_cs, show Fin.castSucc (0 : Fin (k + 1)) = finRotate _ (Fin.last _) by rw [finRotate_last]; rfl,
      cyclicPermMatrix_conj_finRotate_apply mx, e3, finRotate_last, if_neg (Fin.last_pos).ne', if_pos rfl, ← Fin.castSucc_zero, ((mx K k).1 _).1.1]
    · ring
    · intro i _
      rw [← Fin.succ_castSucc, ← rot_cs i.castSucc, ← rot_cs i.succ, cyclicPermMatrix_conj_finRotate_apply mx, e3]
      simp [(Fin.castSucc_lt_succ).ne]
  · have := pw_const_mul_eq_mul_pw_const (π := π) 1 (cy (k + 2) K * (tv pq.symm (ε / π))⁻¹)
    rw [up_hom mx, e1, e2, dn]
    change _ = _ * Lo.pw π (fun _ => 1) * _
    calc _ = cy (k + 2) K * up h * tv pq.symm (ε / π) * (cy (k + 2) K)⁻¹ * (cy (k + 2) K * (tv pq.symm (ε / π))⁻¹ * Lo.pw π (fun _ => 1)) * Lo.pw π (Pi.single (Fin.last k).castSucc 1 - Pi.single (Fin.last (k + 1)) 1) * tv pq (ε / π) := by group
      _ = _ := by rw [← this]; group
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
