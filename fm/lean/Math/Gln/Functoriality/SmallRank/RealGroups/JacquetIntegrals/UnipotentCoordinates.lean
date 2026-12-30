import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
section
open Matrix MeasureTheory Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (UniT)
section lin
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem unip_det (L : V →ₗ[ℝ] V) (h : IsNilpotent (L - 1)) : LinearMap.det L = 1 := by
  have hc := IsNilpotent.charpoly_eq_X_pow_finrank h
  have e := LinearMap.eval_charpoly (L - 1) (-1)
  rw [hc] at e
  have e2 : (algebraMap ℝ (Module.End ℝ V) (-1)) - (L - 1) = (-1 : ℝ) • L := by
    ext x; simp; abel
  rw [e2, LinearMap.det_smul] at e
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at e
  have : ((-1 : ℝ) ^ Module.finrank ℝ V) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ this (by rw [← e, mul_one])).symm
theorem unip_mp [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (L : V →ₗ[ℝ] V)
    (h : IsNilpotent (L - 1)) : MeasurePreserving L μ μ := by
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (by rw [unip_det L h]; exact one_ne_zero), unip_det L h]
  simp
end lin
section mat
variable {R : Type} [Ring R] {m : ℕ}
def IsStrictlyUpperTriangular (Z : Matrix (Fin m) (Fin m) R) : Prop := ∀ a b, b ≤ a → Z a b = 0
theorem st_pow {Z : Matrix (Fin m) (Fin m) R} (h : IsStrictlyUpperTriangular Z) (k : ℕ) : ∀ a b : Fin m, b.val < a.val + k → (Z ^ k) a b = 0 := by
  induction k with
  | zero =>
    intro a b hb
    rw [pow_zero]; exact Matrix.one_apply_ne (fun e => by subst e; omega)
  | succ k ih =>
    intro a b hb
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c.val < a.val + k
    · rw [ih a c hc, zero_mul]
    · rw [h c b (Fin.le_def.2 (by omega)), mul_zero]
theorem st_nil {Z : Matrix (Fin m) (Fin m) R} (h : IsStrictlyUpperTriangular Z) : Z ^ m = 0 := by
  ext a b; exact st_pow h m a b (by have := b.2; omega)
end mat
variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
abbrev AboveDiagonalIndex₃ (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
def sU (y : AboveDiagonalIndex₃ m → 𝕜) : Matrix (Fin m) (Fin m) 𝕜 := fun a b => if h : a < b then y ⟨(a, b), h⟩ else 0
theorem St_sU (y : AboveDiagonalIndex₃ m → 𝕜) : IsStrictlyUpperTriangular (sU y) := fun a b h => by simp [sU, not_lt.2 h]
theorem strictUpper_apply (y : AboveDiagonalIndex₃ m → 𝕜) (p : AboveDiagonalIndex₃ m) : sU y p.1.1 p.1.2 = y p := by simp [sU, p.2]
theorem det_one_add_strictUpper (y : AboveDiagonalIndex₃ m → 𝕜) : (1 + sU y).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp [St_sU y a a le_rfl]
  · intro a b h
    have : b < a := h
    simp [St_sU y a b this.le, Matrix.one_apply_ne this.ne']
def uG (y : AboveDiagonalIndex₃ m → 𝕜) : GL (Fin m) 𝕜 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + sU y) (by rw [det_one_add_strictUpper]; exact one_ne_zero)
theorem unitriangularOf_val (y : AboveDiagonalIndex₃ m → 𝕜) : (uG y).val = 1 + sU y := rfl
theorem unitriangularOf_unipotent (y : AboveDiagonalIndex₃ m → 𝕜) : UniT (uG y) := fun a b h => by
  rw [unitriangularOf_val, Matrix.add_apply, St_sU y a b h, add_zero]
def cU (u : GL (Fin m) 𝕜) : AboveDiagonalIndex₃ m → 𝕜 := fun p => u.val p.1.1 p.1.2
theorem cU_uG_eq_self (y : AboveDiagonalIndex₃ m → 𝕜) : cU (uG y) = y := funext fun p => by
  simp only [cU, unitriangularOf_val, Matrix.add_apply, strictUpper_apply, Matrix.one_apply_ne p.2.ne, zero_add]
theorem sU_cU_eq_sub_one {u : GL (Fin m) 𝕜} (h : UniT u) : sU (cU u) = u.val - 1 := by
  ext a b
  by_cases hab : a < b
  · simp [sU, hab, cU, Matrix.one_apply_ne hab.ne]
  · simp [sU, hab, h a b (not_lt.1 hab)]
theorem uG_cU_of_uniT {u : GL (Fin m) 𝕜} (h : UniT u) : uG (cU u) = u := Units.ext (by rw [unitriangularOf_val, sU_cU_eq_sub_one h]; simp)
theorem continuous_sU : Continuous (sU : (AboveDiagonalIndex₃ m → 𝕜) → Matrix (Fin m) (Fin m) 𝕜) :=
  continuous_matrix fun a b => by
    unfold sU
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
theorem continuous_unitriangularOf : Continuous (uG : (AboveDiagonalIndex₃ m → 𝕜) → GL (Fin m) 𝕜) :=
  LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 (continuous_const.add continuous_sU)
theorem continuous_aboveDiagonalEntries : Continuous (cU : GL (Fin m) 𝕜 → AboveDiagonalIndex₃ m → 𝕜) :=
  continuous_pi fun p => Continuous.matrix_elem Units.continuous_val _ _
def lT (A : Matrix (Fin m) (Fin m) 𝕜) : (AboveDiagonalIndex₃ m → 𝕜) →ₗ[ℝ] (AboveDiagonalIndex₃ m → 𝕜) where
  toFun y p := (A * sU y) p.1.1 p.1.2
  map_add' x y := by
    have : sU (x + y) = sU x + sU y := by
      ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
    ext p; simp [this, Matrix.mul_add]
  map_smul' c y := by
    have : sU (c • y) = c • sU y := by
      ext a b; simp only [sU, Matrix.smul_apply]; split_ifs <;> simp
    ext p; simp [this]
theorem leftMulStrictUpper_apply (A : Matrix (Fin m) (Fin m) 𝕜) (y p) : lT A y p = (A * sU y) p.1.1 p.1.2 := rfl
theorem sU_lT_eq_mul {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → 𝕜) : sU (lT A y) = A * sU y := by
  ext a b
  by_cases hab : a < b
  · simp only [sU, hab, dif_pos, leftMulStrictUpper_apply]
  · rw [St_sU _ a b (not_lt.1 hab), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c < a
    · rw [hA hc, zero_mul]
    · rw [St_sU y c b ((not_lt.1 hab).trans (not_lt.1 hc)), mul_zero]
theorem leftMulStrictUpper_mul (A : Matrix (Fin m) (Fin m) 𝕜) {B : Matrix (Fin m) (Fin m) 𝕜} (hB : B.BlockTriangular id) (y : AboveDiagonalIndex₃ m → 𝕜) :
    lT (A * B) y = lT A (lT B y) := by
  ext p; simp only [leftMulStrictUpper_apply, sU_lT_eq_mul hB, Matrix.mul_assoc]
theorem leftMulStrictUpper_pow {Z : Matrix (Fin m) (Fin m) 𝕜} (hZ : Z.BlockTriangular id) (k : ℕ) : lT Z ^ k = lT (Z ^ k) := by
  induction k with
  | zero => ext y p; simp [leftMulStrictUpper_apply, strictUpper_apply]
  | succ k ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ, pow_succ, Module.End.mul_apply, ih, leftMulStrictUpper_mul _ hZ]
theorem uni_st {u : GL (Fin m) 𝕜} (h : UniT u) : IsStrictlyUpperTriangular (u.val - 1) := fun a b hb => by
  rw [Matrix.sub_apply, h a b hb, sub_self]
theorem blockTriangular_of_strictUpper {Z : Matrix (Fin m) (Fin m) 𝕜} (h : IsStrictlyUpperTriangular Z) : Z.BlockTriangular id := fun a b hb => h a b (le_of_lt hb)
theorem isNilpotent_leftMulStrictUpper_sub_one {u : GL (Fin m) 𝕜} (h : UniT u) : IsNilpotent (lT u.val - 1) := by
  have e : lT u.val - 1 = lT (u.val - 1) := by
    ext y p
    simp [leftMulStrictUpper_apply, Matrix.sub_mul, strictUpper_apply]
  rw [e]
  exact ⟨m, by rw [leftMulStrictUpper_pow (blockTriangular_of_strictUpper (uni_st h)), st_nil (uni_st h)]; ext y p; simp [leftMulStrictUpper_apply]⟩
theorem mul_uG_eq_uG_lT_add_cU {u : GL (Fin m) 𝕜} (h : UniT u) (y : AboveDiagonalIndex₃ m → 𝕜) : u * uG y = uG (lT u.val y + cU u) := by
  apply Units.ext
  have e : sU (lT u.val y + cU u) = sU (lT u.val y) + sU (cU u) := by
    ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
  have hb : u.val.BlockTriangular id := fun a b hb => by
    rw [h a b (le_of_lt hb)]; exact Matrix.one_apply_ne (ne_of_gt hb)
  rw [Units.val_mul, unitriangularOf_val, unitriangularOf_val, e, sU_lT_eq_mul hb, sU_cU_eq_sub_one h, Matrix.mul_add, Matrix.mul_one]
  abel
theorem measurePreserving_unipotent_left_translation [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure (AboveDiagonalIndex₃ m → 𝕜)) [μ.IsAddHaarMeasure] {u : GL (Fin m) 𝕜} (h : UniT u) :
    MeasurePreserving (fun y => lT u.val y + cU u) μ μ :=
  (measurePreserving_add_right μ (cU u)).comp (unip_mp μ _ (isNilpotent_leftMulStrictUpper_sub_one h))
section col
variable {h : n ≤ n + 1}
def cat (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) : AboveDiagonalIndex₃ (n + 1) → 𝕜 := fun p =>
  if h : p.1.2.val < n then y ⟨(⟨p.1.1.val, (Fin.lt_def.1 p.2).trans h⟩, ⟨p.1.2.val, h⟩), Fin.lt_def.2 (Fin.lt_def.1 p.2)⟩
  else z ⟨p.1.1.val, by have := Fin.lt_def.1 p.2; have := p.1.2.2; omega⟩
def ct1 (y : AboveDiagonalIndex₃ (n + 1) → 𝕜) : AboveDiagonalIndex₃ n → 𝕜 := fun p => y ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 p.2⟩
def ct2 (y : AboveDiagonalIndex₃ (n + 1) → 𝕜) : Fin n → 𝕜 := fun a => y ⟨(a.castSucc, Fin.last n), Fin.castSucc_lt_last a⟩
theorem topBlock_appendColumn (y : AboveDiagonalIndex₃ n → 𝕜) (z) : ct1 (cat y z) = y := funext fun p => by simp [ct1, cat]
theorem lastColumn_appendColumn (y : AboveDiagonalIndex₃ n → 𝕜) (z) : ct2 (cat y z) = z := funext fun a => by simp [ct2, cat]
theorem appendColumn_topBlock_lastColumn (y : AboveDiagonalIndex₃ (n + 1) → 𝕜) : cat (ct1 y) (ct2 y) = y := funext fun p => by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  by_cases hb : b.val < n
  · simp only [cat, hb, dif_pos, ct1]; rfl
  · have : b = Fin.last n := Fin.ext (by have := b.2; simp; omega)
    subst this
    simp only [cat, ct2]; simp
theorem e11 (y : AboveDiagonalIndex₃ n → 𝕜) (z) (a b : Fin n) : (uG (cat y z)).val a.castSucc b.castSucc = (uG y).val a b := by
  by_cases hab : a < b
  · simp [unitriangularOf_val, Matrix.add_apply, sU, hab, Matrix.one_apply, hab.ne, cat]
  · simp [unitriangularOf_val, Matrix.add_apply, sU, hab, Matrix.one_apply]
theorem e12 (y : AboveDiagonalIndex₃ n → 𝕜) (z) (a : Fin n) : (uG (cat y z)).val a.castSucc (Fin.last n) = z a := by
  have := Fin.castSucc_lt_last a
  simp [unitriangularOf_val, Matrix.add_apply, sU, this, Matrix.one_apply_ne this.ne, cat]
theorem e21 (y : AboveDiagonalIndex₃ n → 𝕜) (z) (b : Fin n) : (uG (cat y z)).val (Fin.last n) b.castSucc = 0 := by
  have := Fin.castSucc_lt_last b
  rw [unitriangularOf_unipotent _ _ _ this.le]; exact Matrix.one_apply_ne this.ne'
theorem e22 (y : AboveDiagonalIndex₃ n → 𝕜) (z) : (uG (cat y z)).val (Fin.last n) (Fin.last n) = 1 := by
  rw [unitriangularOf_unipotent _ _ _ le_rfl]; exact Matrix.one_apply_eq _
theorem uG0 : (uG (0 : AboveDiagonalIndex₃ n → 𝕜)).val = 1 := by
  rw [unitriangularOf_val]
  ext a b
  simp [sU]
theorem blockEmbedding_castSucc_castSucc (hn : n ≤ n + 1) (x : GL (Fin n) 𝕜) (a b : Fin n) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x).val a.castSucc b.castSucc = x.val a b := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; simp
theorem blockEmbedding_castSucc_last (hn : n ≤ n + 1) (x : GL (Fin n) 𝕜) (a : Fin n) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x).val a.castSucc (Fin.last n) = 0 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; simp [Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne]
theorem blockEmbedding_last_castSucc (hn : n ≤ n + 1) (x : GL (Fin n) 𝕜) (a : Fin n) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x).val (Fin.last n) a.castSucc = 0 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; simp [Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne']
theorem blockEmbedding_last_last (hn : n ≤ n + 1) (x : GL (Fin n) 𝕜) : (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x).val (Fin.last n) (Fin.last n) = 1 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; simp
theorem matrix_ext_castSucc_last {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (h1 : ∀ a b : Fin n, A a.castSucc b.castSucc = B a.castSucc b.castSucc)
    (h2 : ∀ a : Fin n, A a.castSucc (Fin.last n) = B a.castSucc (Fin.last n))
    (h3 : ∀ b : Fin n, A (Fin.last n) b.castSucc = B (Fin.last n) b.castSucc)
    (h4 : A (Fin.last n) (Fin.last n) = B (Fin.last n) (Fin.last n)) : A = B := by
  ext a b
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => exact h4
    | cast b => exact h3 b
  | cast a => induction b using Fin.lastCases with
    | last => exact h2 a
    | cast b => exact h1 a b
theorem emb_conj (hn : n ≤ n + 1) (x : GL (Fin n) 𝕜) (z : Fin n → 𝕜) :
    LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x * uG (cat 0 z) = uG (cat 0 (x.val *ᵥ z)) * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn x := by
  apply Units.ext
  apply matrix_ext_castSucc_last <;> intros <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, e11, e12, e21, e22, blockEmbedding_castSucc_castSucc, blockEmbedding_castSucc_last, blockEmbedding_last_castSucc, blockEmbedding_last_last, uG0, Matrix.one_apply, Matrix.mulVec, dotProduct]
theorem embed_unitriangularOf (hn : n ≤ n + 1) (y : AboveDiagonalIndex₃ n → 𝕜) : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn (uG y) = uG (cat y 0) := by
  apply Units.ext
  apply matrix_ext_castSucc_last <;> intros <;> simp [e11, e12, e21, e22, blockEmbedding_castSucc_castSucc, blockEmbedding_castSucc_last, blockEmbedding_last_castSucc, blockEmbedding_last_last]
theorem uG_cat_zero_mul_uG_cat_zero (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) : uG (cat 0 z) * uG (cat y 0) = uG (cat y z) := by
  apply Units.ext
  apply matrix_ext_castSucc_last <;> intros <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, e11, e12, e21, e22, uG0, Matrix.one_apply]
theorem embed_unitriangularOf_mul_column (hn : n ≤ n + 1) (y : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜) :
    LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hn (uG y) * uG (cat 0 z) = uG (cat y ((uG y).val *ᵥ z)) := by
  rw [emb_conj, embed_unitriangularOf, uG_cat_zero_mul_uG_cat_zero]
def realMulVecLin (A : Matrix (Fin n) (Fin n) 𝕜) : (Fin n → 𝕜) →ₗ[ℝ] (Fin n → 𝕜) := (Matrix.mulVecLin A).restrictScalars ℝ
theorem lV_apply_eq_mulVec (A : Matrix (Fin n) (Fin n) 𝕜) (z) : realMulVecLin A z = A *ᵥ z := rfl
theorem lV_pow_eq_lV_pow (Z : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) : realMulVecLin Z ^ k = realMulVecLin (Z ^ k) := by
  induction k with
  | zero => refine LinearMap.ext fun y => ?_; simp [lV_apply_eq_mulVec]
  | succ k ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ, pow_succ, Module.End.mul_apply, ih, lV_apply_eq_mulVec, lV_apply_eq_mulVec, lV_apply_eq_mulVec, Matrix.mulVec_mulVec]
theorem isNilpotent_lV_sub_one {u : GL (Fin n) 𝕜} (h : UniT u) : IsNilpotent (realMulVecLin u.val - 1) := by
  have e : realMulVecLin u.val - 1 = realMulVecLin (u.val - 1) := by
    refine LinearMap.ext fun y => ?_
    simp [lV_apply_eq_mulVec, Matrix.sub_mulVec]
  rw [e]
  exact ⟨n, by rw [lV_pow_eq_lV_pow, st_nil (uni_st h)]; refine LinearMap.ext fun y => ?_; simp [lV_apply_eq_mulVec]⟩
theorem mv_mp [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure (Fin n → 𝕜)) [μ.IsAddHaarMeasure] {u : GL (Fin n) 𝕜} (h : UniT u) :
    MeasurePreserving (fun z => u.val *ᵥ z) μ μ :=
  unip_mp μ _ (isNilpotent_lV_sub_one h)
end col
end ArchimedeanWhittakerTheory.Jac
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open SymplecticTransfer (Jn Jn_val Jn_inv_eq_self)
open ArchimedeanWhittakerTheory.Jac (blockEmbedding_castSucc_castSucc blockEmbedding_castSucc_last blockEmbedding_last_castSucc blockEmbedding_last_last)
variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

def sg (N : ℕ) : Fin (N + 1) → Fin (N + 1) := Fin.cases (Fin.last N) Fin.castSucc
@[simp] theorem cyclicShift_zero : sg N 0 = Fin.last N := rfl
@[simp] theorem succ_relation (k : Fin N) : sg N k.succ = k.castSucc := rfl
theorem cyclicShift_injective₂ : Function.Injective (sg N) := by
  intro a b h
  induction a using Fin.cases <;> induction b using Fin.cases
  · rfl
  · exact absurd h.symm (Fin.castSucc_ne_last _)
  · exact absurd h (Fin.castSucc_ne_last _)
  · simp_all

def wP (N : ℕ) (𝕜 : Type) [RCLike 𝕜] : GL (Fin (N + 1)) 𝕜 := Jn (N + 1) 𝕜 * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) (Jn N 𝕜)⁻¹
theorem cyclicPermutationMatrix_val (i j : Fin (N + 1)) : (wP N 𝕜).val i j = if j = sg N i then 1 else 0 := by
  rw [wP, Jn_inv_eq_self, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · rw [Jn_val, if_pos rfl, one_mul]
    induction i using Fin.cases with
    | zero =>
      rw [Fin.rev_zero]
      induction j using Fin.lastCases with
      | last => rw [blockEmbedding_last_last]; simp
      | cast j => rw [blockEmbedding_last_castSucc]; simp [Fin.castSucc_ne_last]
    | succ k =>
      rw [Fin.rev_succ]
      induction j using Fin.lastCases with
      | last => rw [blockEmbedding_castSucc_last]; simp [(Fin.castSucc_ne_last k).symm]
      | cast j => rw [blockEmbedding_castSucc_castSucc, Jn_val]; simp [Fin.rev_rev]
  · intro b _ hb; rw [Jn_val, if_neg hb, zero_mul]
  · simp

theorem wPi_val (i j : Fin (N + 1)) : (wP N 𝕜)⁻¹.val i j = if i = sg N j then 1 else 0 := by
  have h : (wP N 𝕜).val * (Matrix.of fun i j : Fin (N + 1) => if i = sg N j then (1 : 𝕜) else 0) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (sg N i)]
    · simp [cyclicPermutationMatrix_val, Matrix.one_apply, cyclicShift_injective₂.eq_iff]
    · intro b _ hb; rw [cyclicPermutationMatrix_val, if_neg hb, zero_mul]
    · simp
  rw [Matrix.coe_units_inv, Matrix.inv_eq_right_inv h]; rfl

theorem conj_val (M : GL (Fin (N + 1)) 𝕜) (i j : Fin (N + 1)) :
    (wP N 𝕜 * M * (wP N 𝕜)⁻¹).val i j = M.val (sg N i) (sg N j) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (sg N j)]
  · rw [wPi_val, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (sg N i)]
    · rw [cyclicPermutationMatrix_val, if_pos rfl, one_mul]
    · intro b _ hb; rw [cyclicPermutationMatrix_val, if_neg hb, zero_mul]
    · simp
  · intro b _ hb; rw [wPi_val, if_neg hb, mul_zero]
  · simp

def dP (b : GL (Fin N) 𝕜) : GL (Fin (N + 1)) 𝕜 := wP N 𝕜 * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) b * (wP N 𝕜)⁻¹
theorem dP_tri {b : GL (Fin N) 𝕜} (hb : b.val.BlockTriangular id) : (dP b).val.BlockTriangular id := by
  intro i j hji
  rw [dP, conj_val]
  induction i using Fin.cases with
  | zero => exact absurd hji (Fin.not_lt_zero _)
  | succ k =>
    induction j using Fin.cases with
    | zero => rw [succ_relation, cyclicShift_zero, blockEmbedding_castSucc_last]
    | succ l =>
      rw [succ_relation, succ_relation, blockEmbedding_castSucc_castSucc]
      exact hb (Fin.succ_lt_succ_iff.1 hji)
theorem dP_00 (b : GL (Fin N) 𝕜) : (dP b).val 0 0 = 1 := by rw [dP, conj_val, cyclicShift_zero, blockEmbedding_last_last]
theorem lowerBlockEmbed_val_succ_succ (b : GL (Fin N) 𝕜) (k : Fin N) : (dP b).val k.succ k.succ = b.val k k := by
  rw [dP, conj_val, succ_relation, blockEmbedding_castSucc_castSucc]

theorem tri_diag {b : GL (Fin N) 𝕜} (hb : b.val.BlockTriangular id) (k : Fin N) : b.val k k ≠ 0 := by
  have h := (Matrix.isUnits_det_units b).ne_zero
  rw [Matrix.det_of_isUpperTriangular hb] at h
  exact Finset.prod_ne_zero_iff.1 h k (Finset.mem_univ _)

theorem rho_succ (k : Fin N) : AutomorphicRepresentationsGL.rhoB (N + 1) k.succ = AutomorphicRepresentationsGL.rhoB N k - 1 / 2 := by
  simp only [AutomorphicRepresentationsGL.rhoB, Fin.val_succ]; push_cast; ring

theorem cB_dP_eq_cB (χ : Fin (N + 1) → 𝕜 → ℂ) (χ' : Fin N → 𝕜 → ℂ) (h0 : χ 0 1 = 1)
    (h : ∀ k x, x ≠ 0 → χ' k x = χ k.succ x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ 𝕜 : ℂ) / 2))
    {b : GL (Fin N) 𝕜} (hb : b.val.BlockTriangular id) : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ (dP b) = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ' b := by
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, Fin.prod_univ_succ, dP_00, h0]
  simp only [norm_one, Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk := tri_diag hb k
  have hn : (‖b.val k k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hk)
  rw [lowerBlockEmbed_val_succ_succ, h k _ hk, mul_assoc, ← Complex.cpow_add _ _ hn, rho_succ]
  congr 2; ring

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
