import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k a : ℕ}

def UpperLeftEmbedding (b : ℕ) (x : GL (Fin a) K) : GL (Fin (a + b)) K :=
  gl (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 (1 : GL (Fin b) K).val))

theorem blockDiagonal_one_apply_eq_upperLeftEmbedding (b : ℕ) (x : Fam ka K a) (V : P ka K) : bd x (1 : Fam ka K b) V = UpperLeftEmbedding b (x V) := rfl

theorem upperLeftEmbedding_val (b : ℕ) (x : GL (Fin a) K) :
    (UpperLeftEmbedding b x).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 1) := by
  have : (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.val 0 0 (1 : GL (Fin b) K).val)).det ≠ 0 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    simpa using x.det_ne_zero
  unfold UpperLeftEmbedding gl
  rw [dif_pos this]; rfl

theorem det_upperLeftEmbedding (b : ℕ) (x : GL (Fin a) K) : (UpperLeftEmbedding b x).val.det = x.val.det := by
  rw [upperLeftEmbedding_val, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]; simp

theorem upperLeftEmbedding_mul (b : ℕ) (x y : GL (Fin a) K) : UpperLeftEmbedding b (x * y) = UpperLeftEmbedding b x * UpperLeftEmbedding b y := by
  ext1
  rw [Units.val_mul, upperLeftEmbedding_val, upperLeftEmbedding_val, upperLeftEmbedding_val]
  simp [Matrix.fromBlocks_multiply]

theorem upperLeftEmbedding_one (b : ℕ) : UpperLeftEmbedding b (1 : GL (Fin a) K) = 1 := by
  have := upperLeftEmbedding_mul b (1 : GL (Fin a) K) 1
  rw [mul_one] at this
  exact (mul_eq_left.mp this.symm)

theorem upperLeftEmbedding_inv (b : ℕ) (x : GL (Fin a) K) : UpperLeftEmbedding b x⁻¹ = (UpperLeftEmbedding b x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upperLeftEmbedding_mul, inv_mul_cancel, upperLeftEmbedding_one])

theorem upperLeftEmbedding_apply (b : ℕ) (x : GL (Fin a) K) (i j : Fin (a + b)) : (UpperLeftEmbedding b x).val i j =
    if h : (i : ℕ) < a ∧ (j : ℕ) < a then x.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if (i : ℕ) = j then 1 else 0 := by
  rw [upperLeftEmbedding_val]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp
    | right j => have := i.2; simp; omega
  | right i => induction j using Fin.addCases with
    | left j => have := j.2; simp; omega
    | right j => simp [Matrix.one_apply, Fin.ext_iff]

theorem cast_family_val_apply {b : ℕ} (e : a = b) (x : Fam ka K a) (V : P ka K) (i j : Fin b) :
    (cs e x V).val i j = (x V).val (i.cast e.symm) (j.cast e.symm) := by
  subst e; rfl

theorem cast_blockDiagonal_one_assoc {m : ℕ} (e : a + 1 + m = a + m + 1) (x : Fam ka K a) :
    cs e (bd (bd x (1 : Fam ka K 1)) (1 : Fam ka K m)) = bd x (1 : Fam ka K (m + 1)) := by
  funext V
  ext i j
  rw [cast_family_val_apply, blockDiagonal_one_apply_eq_upperLeftEmbedding, blockDiagonal_one_apply_eq_upperLeftEmbedding, upperLeftEmbedding_apply]
  refine Eq.trans ?_ (upperLeftEmbedding_apply (m + 1) (x V) i j).symm
  simp only [upperLeftEmbedding_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega

theorem blockDiagonal_mulSingle_one (b : ℕ) (z : P ka K) (x : GL (Fin a) K) :
    bd (Pi.mulSingle z x : Fam ka K a) (1 : Fam ka K b) = Pi.mulSingle z (UpperLeftEmbedding b x) := by
  funext V
  rw [blockDiagonal_one_apply_eq_upperLeftEmbedding]
  by_cases h : V = z
  · subst h; simp
  · simp [h, upperLeftEmbedding_one]

theorem unipotent_upperLeftEmbedding_iff (b : ℕ) {x : GL (Fin a) K} : Lo.Up (UpperLeftEmbedding b x) ↔ Lo.Up x := by
  constructor
  · intro h i j hij
    have := h (i.castAdd b) (j.castAdd b) hij
    rw [upperLeftEmbedding_apply] at this
    simpa [Fin.ext_iff] using this
  · intro h i j hij
    rw [upperLeftEmbedding_apply]
    split_ifs with h1 h2 h3 h4 h5
    · rw [h _ _ hij, if_pos (by simp [h2])]
    · rw [h _ _ hij, if_neg (by simpa [Fin.ext_iff] using h2)]
    · rfl
    · exact absurd (Fin.ext h3) h4
    · exact absurd (congrArg _ h5) h3
    · rfl

theorem hm_upperLeftEmbedding (b : ℕ) {O : ValuationSubring K} {π : Kˣ} {m : ℕ} {x : GL (Fin a) K} (h : Lo.InHoweSubgroup O π m x) :
    Lo.InHoweSubgroup O π m (UpperLeftEmbedding b x) := by
  intro i j
  rw [Matrix.sub_apply, upperLeftEmbedding_apply]
  split_ifs with h1 h2
  · have := h ⟨i, h1.1⟩ ⟨j, h1.2⟩
    simpa [Matrix.one_apply, Fin.ext_iff] using this
  · simp [Lo.IsDivisibleByUniformizerPow, Matrix.one_apply, Fin.ext_iff, h2]
  · simp [Lo.IsDivisibleByUniformizerPow, Matrix.one_apply, Fin.ext_iff, h2]

theorem superdiagonal_sum_upperLeftEmbedding (m : ℕ) (x : GL (Fin (a + 1)) K) : Lo.sd (k := a + 1 + m) (UpperLeftEmbedding (m + 1) x) = Lo.sd x := by
  unfold Lo.sd
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  have e := upperLeftEmbedding_apply (m + 1) x
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))), add_zero, (e _ _).trans (dif_neg (by simp)), if_neg (by simp), add_zero]
  · refine Finset.sum_congr rfl fun i _ => (e _ _).trans ((dif_pos (by have := i.2; simp)).trans rfl)
  · intro i _
    exact (e _ _).trans ((dif_neg (by simp; omega)).trans (if_neg (by simp)))

theorem mir_blockEmbedding (m : ℕ) (x : GL (Fin a) K) : IsMirabolicMatrix (k := a + m) (UpperLeftEmbedding (m + 1) x) := by
  intro j
  refine (upperLeftEmbedding_apply (m + 1) x _ _).trans ?_
  rw [dif_neg (by simp)]
  simp [Fin.ext_iff, eq_comm]

def IsBlockUpperTriangular₂ {b : ℕ} (p : GL (Fin (a + b)) K) : Prop := p.val.BlockTriangular fun i => min (a + 1) (max a (i + 1))

theorem isBlockUpperTriangular_iff {b : ℕ} {p : GL (Fin (a + b)) K} : IsBlockUpperTriangular₂ p ↔ ∀ i j : Fin (a + b), a ≤ i → (j : ℕ) < a → p.val i j = 0 :=
  ⟨fun h i j h1 h2 => h (by simp only; omega), fun h i j h1 => h i j (by simp only at h1; omega) (by simp only at h1; omega)⟩

theorem isBlockUpperTriangular_inv {b : ℕ} {p : GL (Fin (a + b)) K} (h : IsBlockUpperTriangular₂ p) : IsBlockUpperTriangular₂ p⁻¹ := by
  unfold IsBlockUpperTriangular₂
  rw [Matrix.coe_units_inv]
  let _ := p.invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular h

theorem isBlockUpperTriangular_upperLeftEmbedding (b : ℕ) (x : GL (Fin a) K) : IsBlockUpperTriangular₂ (UpperLeftEmbedding b x) :=
  isBlockUpperTriangular_iff.mpr fun i j h1 h2 => by rw [upperLeftEmbedding_apply, dif_neg (by omega), if_neg (by omega)]

theorem upperLeft_submatrix_mul {b : ℕ} (p : GL (Fin (a + b)) K) {q : GL (Fin (a + b)) K} (h : IsBlockUpperTriangular₂ q) :
    (p * q).val.submatrix (Fin.castAdd b) (Fin.castAdd b) =
      p.val.submatrix (Fin.castAdd b) (Fin.castAdd b) * q.val.submatrix (Fin.castAdd b) (Fin.castAdd b) := by
  ext i j
  simp only [Matrix.submatrix_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_add]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin b))), add_zero]
  intro l _
  rw [isBlockUpperTriangular_iff.mp h _ _ (by simp) (by simp), mul_zero]

theorem exists_upperLeft_block_of_blockUpperTriangular {b : ℕ} {p : GL (Fin (a + b)) K} (h : IsBlockUpperTriangular₂ p) :
    ∃ x : GL (Fin a) K, x.val = p.val.submatrix (Fin.castAdd b) (Fin.castAdd b) :=
  ⟨⟨p.val.submatrix (Fin.castAdd b) (Fin.castAdd b), p⁻¹.val.submatrix (Fin.castAdd b) (Fin.castAdd b),
    by rw [← upperLeft_submatrix_mul p (isBlockUpperTriangular_inv h), mul_inv_cancel]; exact Matrix.submatrix_one _ (Fin.castAdd_injective _ _),
    by rw [← upperLeft_submatrix_mul p⁻¹ h, inv_mul_cancel]; exact Matrix.submatrix_one _ (Fin.castAdd_injective _ _)⟩, rfl⟩

theorem upperLeftEmbedding_submatrix (b : ℕ) (x : GL (Fin a) K) : (UpperLeftEmbedding b x).val.submatrix (Fin.castAdd b) (Fin.castAdd b) = x.val := by
  ext i j; simp [upperLeftEmbedding_apply]

theorem unipotent_mul_howe_of_upperLeftEmbedding {b : ℕ} {O : ValuationSubring K} {π : Kˣ} {m : ℕ} {x : GL (Fin a) K} {n h : GL (Fin (a + b)) K}
    (hn : Lo.Up n) (hh : Lo.InHoweSubgroup O π m h) (e : UpperLeftEmbedding b x = n * h) : ∃ n h, Lo.Up n ∧ Lo.InHoweSubgroup O π m h ∧ x = n * h := by
  have h1 : IsBlockUpperTriangular₂ n := isBlockUpperTriangular_iff.mpr fun i j h1 h2 => by
    rw [hn i j (Fin.le_def.mpr (by omega)), if_neg (fun e => by subst e; omega)]
  have h2 : IsBlockUpperTriangular₂ h := by
    have : h = n⁻¹ * UpperLeftEmbedding b x := by rw [e]; group
    rw [this]
    exact Matrix.BlockTriangular.mul (isBlockUpperTriangular_inv h1) (isBlockUpperTriangular_upperLeftEmbedding b x)
  obtain ⟨n', en⟩ := exists_upperLeft_block_of_blockUpperTriangular h1
  obtain ⟨h', eh⟩ := exists_upperLeft_block_of_blockUpperTriangular h2
  refine ⟨n', h', fun i j hij => ?_, fun i j => ?_, ?_⟩
  · rw [en, Matrix.submatrix_apply, hn _ _ hij]; simp [Fin.ext_iff]
  · have := hh (i.castAdd b) (j.castAdd b)
    simpa [eh, Matrix.one_apply, Fin.ext_iff] using this
  · ext1
    rw [Units.val_mul, en, eh, ← upperLeft_submatrix_mul n h2, ← e, upperLeftEmbedding_submatrix]

theorem exists_unipotent_upperLeftEmbedding_inv_mul {p : GL (Fin (a + 1)) K} (h : IsMirabolicMatrix p) : ∃ x : GL (Fin a) K, Lo.Up ((UpperLeftEmbedding 1 x)⁻¹ * p) := by
  have h1 : IsBlockUpperTriangular₂ p := isBlockUpperTriangular_iff.mpr fun i j h1 h2 => by
    have : i = Fin.last a := Fin.ext (by have := i.2; simp; omega)
    rw [this, h, if_neg (fun e => by subst e; simp at h2)]
  obtain ⟨x, ex⟩ := exists_upperLeft_block_of_blockUpperTriangular h1
  refine ⟨x, fun i j hij => ?_⟩
  have hm : IsMirabolicMatrix ((UpperLeftEmbedding 1 x)⁻¹ * p) := (mir_iff_vecMul_lastRowVector _).mpr (mul_mem (inv_mem
    (show UpperLeftEmbedding 1 x ∈ MirabolicSubgroup a K from (mir_iff_vecMul_lastRowVector _).mp (mir_blockEmbedding 0 x))) (show p ∈ MirabolicSubgroup a K from (mir_iff_vecMul_lastRowVector _).mp h))
  have ht := upperLeft_submatrix_mul (UpperLeftEmbedding 1 x)⁻¹ h1
  rw [← ex, ← upperLeftEmbedding_inv, upperLeftEmbedding_submatrix, x.inv_mul, upperLeftEmbedding_inv] at ht
  induction i using Fin.lastCases with
  | last => rw [hm]; simp [eq_comm]
  | cast i => induction j using Fin.lastCases with
    | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last i))
    | cast j =>
      refine (congrFun (congrFun ht i) j).trans ?_
      simp [Matrix.one_apply]

theorem torus_power_add (π : Kˣ) (x y : Fin a → ℤ) : Lo.pw π (x + y) = Lo.pw π x * Lo.pw π y := by
  ext1
  simp [Lo.pw, Matrix.diagonal_mul_diagonal, zpow_add₀]

theorem torusPow_zero (π : Kˣ) : Lo.pw π (0 : Fin a → ℤ) = 1 := by
  ext1
  simp [Lo.pw]

theorem upperLeftEmbedding_torus_power (b : ℕ) (π : Kˣ) (x : Fin a → ℤ) : UpperLeftEmbedding b (Lo.pw π x) = Lo.pw π (Fin.append x 0) := by
  ext i j
  rw [upperLeftEmbedding_apply]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [Lo.pw, Matrix.diagonal_apply]
    | right j => have := i.2; simp [Lo.pw, Matrix.diagonal_apply, Fin.ext_iff, show (i : ℕ) ≠ a + j by omega]
  | right i => simp [Lo.pw, Matrix.diagonal_apply, Fin.ext_iff]

theorem upperLeftEmbedding_comm_torusPow (b : ℕ) (π : Kˣ) (x : GL (Fin a) K) (T : Fin (a + b) → ℤ) (c : ℤ) (hT : ∀ i : Fin (a + b), (i : ℕ) < a → T i = c) :
    UpperLeftEmbedding b x * Lo.pw π T = Lo.pw π T * UpperLeftEmbedding b x := by
  ext i j
  simp only [Units.val_mul, Lo.pw, Matrix.mul_diagonal, Matrix.diagonal_mul, upperLeftEmbedding_apply]
  split_ifs with h1 h2
  · rw [hT i h1.1, hT j h1.2, mul_comm]
  · rw [Fin.ext h2, mul_comm]
  · simp
end PadicSections.G.FunctionFieldLanglands.B2
