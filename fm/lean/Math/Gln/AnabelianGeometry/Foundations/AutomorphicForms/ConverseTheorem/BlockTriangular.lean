import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.FiniteCosets
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.WhittakerEigenvalues
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv Cv.WhittakerUnfolding
variable {K : Type} [Field K] {k : ℕ}

def bl (M : Matrix (Fin k) (Fin k) K) (u : Fin k → K) (e : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  of fun a b => Fin.lastCases (Fin.lastCases e (fun _ => 0) b) (fun a' => Fin.lastCases (u a') (M a') b) a
@[simp] theorem blockTriangular_castSucc_castSucc (M : Matrix (Fin k) (Fin k) K) (u e a b) : bl M u e (Fin.castSucc a) (Fin.castSucc b) = M a b := by simp [bl]
@[simp] theorem bl_castSucc_last (M : Matrix (Fin k) (Fin k) K) (u e a) : bl M u e (Fin.castSucc a) (Fin.last k) = u a := by simp [bl]
@[simp] theorem bl_last_castSucc (M : Matrix (Fin k) (Fin k) K) (u e b) : bl M u e (Fin.last k) (Fin.castSucc b) = 0 := by simp [bl]
@[simp] theorem bl_last_last (M : Matrix (Fin k) (Fin k) K) (u e) : bl M u e (Fin.last k) (Fin.last k) = e := by simp [bl]
theorem blockTriangular_mul₅ (M M' : Matrix (Fin k) (Fin k) K) (u u' e e') : bl M u e * bl M' u' e' = bl (M * M') (M *ᵥ u' + e' • u) (e * e') := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct, mul_comm e']
theorem diagonal_eq_blockTriangular (d : Fin (k + 1) → K) : diagonal d = bl (diagonal fun i => d i.castSucc) 0 (d (Fin.last k)) := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [diagonal_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
theorem blockTriangular_one₄ : bl (1 : Matrix (Fin k) (Fin k) K) 0 1 = 1 := (diagonal_eq_blockTriangular fun _ => 1).symm
theorem det_blockTriangular (M : Matrix (Fin k) (Fin k) K) (u e) : (bl M u e).det = e * M.det := by
  rw [det_succ_row _ (Fin.last k), Fin.sum_univ_castSucc]
  have : (bl M u e).submatrix Fin.castSucc Fin.castSucc = M := by ext; simp
  simp [this]
def bG (m : GL (Fin k) K) (u : Fin k → K) (e : Kˣ) : GL (Fin (k + 1)) K :=
  ⟨bl m.val u e, bl m⁻¹.val (-((e⁻¹ : Kˣ) : K) • (m⁻¹.val *ᵥ u)) (e⁻¹ : Kˣ), by
    rw [blockTriangular_mul₅, mulVec_smul, mulVec_mulVec, Units.mul_inv, Units.mul_inv]; simp [blockTriangular_one₄], by
    rw [blockTriangular_mul₅, Units.inv_mul, Units.inv_mul, smul_smul]; simp [blockTriangular_one₄]⟩
theorem bG_mul_bG (m m' : GL (Fin k) K) (u u' e e') : bG m u e * bG m' u' e' = bG (m * m') (m.val *ᵥ u' + (e' : K) • u) (e * e') :=
  Units.ext (blockTriangular_mul₅ _ _ _ _ _ _)
theorem bG_inv_eq (m : GL (Fin k) K) (u e) : (bG m u e)⁻¹ = bG m⁻¹ (-((e⁻¹ : Kˣ) : K) • (m⁻¹.val *ᵥ u)) e⁻¹ := Units.ext rfl
theorem pw_eq_bG (π : Kˣ) (a : Fin (k + 1) → ℤ) : Lo.pw π a = bG (Lo.pw π fun i => a i.castSucc) 0 (π ^ a (Fin.last k)) :=
  Units.ext (by rw [uniformizerDiagonal_val₃, diagonal_eq_blockTriangular]; simp [bG, uniformizerDiagonal_val₃])
theorem int_bG_iff {O : ValuationSubring K} {m : GL (Fin k) K} {u e} : Lo.Int O (bG m u e) ↔ Lo.Int O m ∧ (∀ i, u i ∈ O) ∧ (e : K) ∈ O :=
  ⟨fun h => ⟨fun a b => by simpa [bG] using h a.castSucc b.castSucc, fun a => by simpa [bG] using h a.castSucc (Fin.last k),
    by simpa [bG] using h (Fin.last k) (Fin.last k)⟩, fun h a b => by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [bG, h.2, h.1 _ _, O.zero_mem]⟩
theorem exists_eq_bG_of_last_row (g : GL (Fin (k + 1)) K) (e : Kˣ) (h : ∀ b : Fin k, g.val (Fin.last k) b.castSucc = 0) (h' : g.val (Fin.last k) (Fin.last k) = e) :
    ∃ m u, g = bG m u e := by
  have h1 : g.val = bl (g.val.submatrix Fin.castSucc Fin.castSucc) (fun a => g.val a.castSucc (Fin.last k)) e := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [h, h']
  have h2 := g.det_ne_zero
  rw [h1, det_blockTriangular] at h2
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ (right_ne_zero_of_mul h2), _, Units.ext h1⟩

theorem up_eq (h : GL (Fin (k + 1)) K) : up h = bG h 0 1 := by
  have e : ∃ g, IsUp h g := ⟨bG h 0 1, fun a b => by simp [bG], fun a => by
    induction a using Fin.lastCases <;> simp [bG, Fin.castSucc_ne_last]⟩
  rw [up, dif_pos e]
  obtain ⟨h1, h2⟩ := e.choose_spec
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [bG, h1, h2, Fin.castSucc_ne_last]
theorem col_eq (u : Fin (k + 1) → K) : Cv.col u = bG 1 u 1 := by
  have e1 : (bG 1 u 1).val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) := by
    rw [← blockTriangular_one₄]
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [bG, Matrix.sum_apply, single_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  have e : ∃ g : GL (Fin (k + 2)) K, g.val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) := ⟨_, e1⟩
  rw [Cv.col, dif_pos e]
  exact Units.ext (e.choose_spec.trans e1.symm)
theorem up_hom (h h' : GL (Fin (k + 1)) K) : up (h * h') = up h * up h' := by simp [up_eq, bG_mul_bG]
theorem up_id : up (1 : GL (Fin (k + 1)) K) = 1 := by rw [up_eq]; exact Units.ext blockTriangular_one₄
theorem cyclicPermMatrix_val_apply (a b) : (cy k K).val a b = if a = finRotate k b then 1 else 0 := by
  have e : ∃ g : GL (Fin k) K, ∀ a b, g.val a b = if a = finRotate k b then 1 else 0 :=
    ⟨⟨(1 : Matrix (Fin k) (Fin k) K).submatrix id (finRotate k), (1 : Matrix (Fin k) (Fin k) K).submatrix (finRotate k) id,
      by rw [submatrix_mul_equiv]; simp, by
        rw [show (id : Fin k → Fin k) = Equiv.refl _ from rfl, submatrix_mul_equiv]; simp⟩, fun a b => by simp [one_apply]⟩
  rw [cy, dif_pos e]; exact e.choose_spec a b
theorem cyclicPermMatrix_conj_val_finRotate (X : GL (Fin k) K) (a b) : (cy k K * X * (cy k K)⁻¹).val (finRotate k a) (finRotate k b) = X.val a b := by
  have : (cy k K * X * (cy k K)⁻¹ * cy k K).val (finRotate k a) b = (cy k K * X).val (finRotate k a) b := by rw [inv_mul_cancel_right]
  rw [Units.val_mul, mul_apply, Units.val_mul (cy k K) X, mul_apply] at this
  simp only [cyclicPermMatrix_val_apply, EmbeddingLike.apply_eq_iff_eq, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at this
  exact this
theorem up_conj_s {s : GL (Fin (k + 2)) K} (hs : s = 1 ∨ s = cy (k + 2) K) {n : GL (Fin (k + 1)) K} (hn : Lo.Up n) :
    Lo.Up (s * up n * s⁻¹) ∧ Lo.sd (s * up n * s⁻¹) = Lo.sd n := by
  rcases hs with rfl | rfl
  · rw [one_mul, inv_one, mul_one, up_eq]
    refine ⟨fun a b h => ?_, ?_⟩
    · induction a using Fin.lastCases with
      | last => induction b using Fin.lastCases <;> simp [bG, (Fin.castSucc_ne_last _).symm]
      | cast a =>
        induction b using Fin.lastCases with
        | last => simp [bG, Fin.castSucc_ne_last]
        | cast b => simpa [bG] using hn a b (by simpa using h)
    · rw [Lo.sd, Lo.sd, Fin.sum_univ_castSucc, Fin.succ_last]
      simp only [bG, bl_castSucc_last, Pi.zero_apply, add_zero]
      exact Finset.sum_congr rfl fun i _ => blockTriangular_castSucc_castSucc _ _ _ i.castSucc i.succ
  · have r1 : ∀ a : Fin (k + 1), finRotate (k + 2) a.castSucc = a.succ := fun a => by simp
    have r2 : finRotate (k + 2) (Fin.last (k + 1)) = 0 := finRotate_last
    have c := cyclicPermMatrix_conj_val_finRotate (up n)
    have c1 := fun a b : Fin (k + 1) => c a.castSucc b.castSucc
    have c2 := fun a : Fin (k + 1) => c a.castSucc (Fin.last _)
    have c3 := fun a : Fin (k + 1) => c (Fin.last _) a.castSucc
    have c4 := c (Fin.last _) (Fin.last _)
    generalize cy (k + 2) K * up n * (cy (k + 2) K)⁻¹ = Y at *
    simp only [r1, r2, up_eq, bG, blockTriangular_castSucc_castSucc, bl_castSucc_last, bl_last_castSucc, bl_last_last] at c1 c2 c3 c4
    refine ⟨fun a b h => ?_, ?_⟩
    · induction a using Fin.cases with
      | zero => induction b using Fin.cases <;> simp [c3, c4, (Fin.succ_ne_zero _).symm]
      | succ a =>
        induction b using Fin.cases with
        | zero => simp [c2]
        | succ b => simpa [c1] using hn a b (by simpa using h)
    · rw [Lo.sd, Lo.sd, Fin.sum_univ_succ, Fin.castSucc_zero, c3, zero_add]
      exact Finset.sum_congr rfl fun i _ => c1 i.castSucc i.succ

variable {O : ValuationSubring K} {π : Kˣ}
theorem mem_maximalCompact_of_integral_of_valuation_det {h : GL (Fin k) K} (h1 : Lo.Int O h) (h2 : O.valuation h.val.det = 1) : h ∈ Lo.IntegralGeneralLinearSubgroup O k := by
  let M : Matrix (Fin k) (Fin k) O := of fun a b => ⟨h.val a b, h1 a b⟩
  have e : O.subtype.mapMatrix M = h.val := rfl
  have hu : IsUnit M.det := by
    rw [O.valuation_eq_one_iff]
    have := O.subtype.map_det M
    rw [e] at this; rw [← h2, ← this]; rfl
  exact ⟨((isUnit_iff_isUnit_det M).2 hu).unit, Units.ext e⟩
theorem bG_one_mem_Kg {m : GL (Fin k) K} (hm : m ∈ Lo.IntegralGeneralLinearSubgroup O k) {u} (hu : ∀ i, u i ∈ O) : bG m u 1 ∈ Lo.IntegralGeneralLinearSubgroup O (k + 1) :=
  mem_maximalCompact_of_integral_of_valuation_det (int_bG_iff.2 ⟨(mem_Kg_iff_integral_and_inv_integral.1 hm).1, hu, O.one_mem⟩) (by simpa [bG, det_blockTriangular] using valuation_det_eq_one_of_mem_Kg hm)
theorem int_mulVec {m : GL (Fin k) K} (hm : Lo.Int O m) {u : Fin k → K} (hu : ∀ i, u i ∈ O) (i) : (m.val *ᵥ u) i ∈ O := by
  simp only [mulVec, dotProduct]; exact sum_mem fun j _ => mul_mem (hm i j) (hu j)
theorem anti_eq {a b : Fin k → ℤ} (ha : Antitone a) (hb : Antitone b) (h1 : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (h2 : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (h : ∑ i, a i = ∑ i, b i) : a = b := by
  have key : ∀ {a b : Fin k → ℤ}, Antitone a → Antitone b → (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ b i ∧ b i ≤ 1) → ∑ i, a i = ∑ i, b i → a ≤ b := by
    intro a b ha hb h1 h2 h i
    by_contra hi
    refine absurd h (Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ _, not_le.mp hi⟩).ne'
    have hi' : b i < a i := not_le.mp hi
    show b l ≤ a l
    have := h1 i; have := h2 i; have := h1 l; have := h2 l
    rcases le_total l i with e | e
    · have := ha e; omega
    · have := hb e; omega
  exact le_antisymm (key ha hb h1 h2 h) (key hb ha h2 h1 h.symm)
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
