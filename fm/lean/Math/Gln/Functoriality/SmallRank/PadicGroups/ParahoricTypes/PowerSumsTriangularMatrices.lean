import Mathlib
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.StableSubspace
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K]

theorem regroup {ι : Type} [Fintype ι] (f : ι → K) (a : ι → K) (S : Finset K) (hS : ∀ i, f i ∈ S)
    (F : K → K) : ∑ s ∈ S, (∑ i ∈ univ.filter (f · = s), a i) * F s = ∑ i, a i * F (f i) := by
  have : ∀ s ∈ S, (∑ i ∈ univ.filter (f · = s), a i) * F s = ∑ i ∈ univ.filter (f · = s), a i * F (f i) :=
    fun s _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => hS i) _

theorem dk {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : ι → K) (g : ι' → K) (a : ι → K) (b : ι' → K)
    (h : ∀ n : ℕ, ∑ i, a i * f i ^ n = ∑ j, b j * g j ^ n) (t : K) :
    ∑ i ∈ univ.filter (f · = t), a i = ∑ j ∈ univ.filter (g · = t), b j := by
  set S : Finset K := univ.image f ∪ univ.image g
  have hf : ∀ i, f i ∈ S := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hg : ∀ j, g j ∈ S := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ j))
  let w : K → K := fun s => ∑ i ∈ univ.filter (f · = s), a i - ∑ j ∈ univ.filter (g · = s), b j
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp
    (fun s : K => powersHom K s) (fun s s' e => by
      simpa using DFunLike.congr_fun e (Multiplicative.ofAdd 1))
  have key : ∑ s ∈ S, w s • ((fun φ : Multiplicative ℕ →* K => (φ : Multiplicative ℕ → K)) ∘ fun s : K => powersHom K s) s = 0 := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, powersHom_apply, smul_eq_mul,
      Pi.zero_apply, w, sub_mul, Finset.sum_sub_distrib]
    generalize Multiplicative.toAdd m = n
    rw [sub_eq_zero, regroup f a S hf (· ^ n), regroup g b S hg (· ^ n)]
    exact h n
  by_cases ht : t ∈ S
  · exact sub_eq_zero.1 (linearIndependent_iff'.1 li S w key t ht)
  · have e1 : univ.filter (f · = t) = ∅ := Finset.filter_false_of_mem fun i _ (e : f i = t) => ht (e ▸ hf i)
    have e2 : univ.filter (g · = t) = ∅ := Finset.filter_false_of_mem fun j _ (e : g j = t) => ht (e ▸ hg j)
    rw [e1, e2, Finset.sum_empty, Finset.sum_empty]

variable {d : ℕ}
abbrev IsUpperTriangularMatrix (M : Matrix (Fin d) (Fin d) K) : Prop := M.BlockTriangular id

theorem upperTriangular_mul_diag₂ {M N : Matrix (Fin d) (Fin d) K} (hM : IsUpperTriangularMatrix M) (hN : IsUpperTriangularMatrix N) (i : Fin d) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

theorem upperTriangular_pow_diag {M : Matrix (Fin d) (Fin d) K} (hM : IsUpperTriangularMatrix M) (n : ℕ) (i : Fin d) :
    (M ^ n) i i = M i i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, upperTriangular_mul_diag₂ (hM.pow n) hM, ih, pow_succ]

theorem upperTriangular_trace_pow {M : Matrix (Fin d) (Fin d) K} (hM : IsUpperTriangularMatrix M) (n : ℕ) :
    (M ^ n).trace = ∑ i, M i i ^ n := by
  simp only [Matrix.trace, Matrix.diag, upperTriangular_pow_diag hM]

theorem upperTriangular_aeval {M : Matrix (Fin d) (Fin d) K} (hM : IsUpperTriangularMatrix M) (p : K[X]) :
    IsUpperTriangularMatrix (aeval M p) ∧ ∀ i, aeval M p i i = p.eval (M i i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact hp.1.add hq.1, fun i => ?_⟩
    rw [map_add, Matrix.add_apply, hp.2, hq.2, Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    refine ⟨?_, fun i => ?_⟩
    · intro i j h; simp [(hM.pow n) h]
    · simp [upperTriangular_pow_diag hM]

theorem pow_eq_zero_of_strictUpperTriangular {N : Matrix (Fin d) (Fin d) K} (hN : ∀ i j, j ≤ i → N i j = 0) : N ^ d = 0 := by
  have : ∀ k : ℕ, ∀ i j : Fin d, j.val < i.val + k → (N ^ k) i j = 0 := by
    intro k
    induction k with
    | zero => intro i j h; simp only [pow_zero]; exact Matrix.one_apply_ne (by rintro rfl; omega)
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < i.val + k
      · rw [ih i l hl, zero_mul]
      · rw [hN l j (Fin.le_def.2 (by omega)), mul_zero]
  funext i j; exact this d i j (by omega)

abbrev conjugation₂ (X : GL (Fin d) K) (M : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  (X : Matrix (Fin d) (Fin d) K) * M * ((X⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K)

theorem coe_inv_mul_coe_GL (X : GL (Fin d) K) : ((X⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) * X = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem coe_mul_coe_inv_GL (X : GL (Fin d) K) : (X : Matrix (Fin d) (Fin d) K) * ((X⁻¹ : GL (Fin d) K) : Matrix _ _ K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem gl_inv_mul_cancel_left (X : GL (Fin d) K) (N : Matrix (Fin d) (Fin d) K) :
    ((X⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) * ((X : Matrix _ _ K) * N) = N := by
  rw [← Matrix.mul_assoc, coe_inv_mul_coe_GL, Matrix.one_mul]
theorem gl_mul_inv_cancel_left (X : GL (Fin d) K) (N : Matrix (Fin d) (Fin d) K) :
    (X : Matrix (Fin d) (Fin d) K) * (((X⁻¹ : GL (Fin d) K) : Matrix _ _ K) * N) = N := by
  rw [← Matrix.mul_assoc, coe_mul_coe_inv_GL, Matrix.one_mul]

theorem matrixConj_mul₂ (X : GL (Fin d) K) (A B : Matrix (Fin d) (Fin d) K) : conjugation₂ X A * conjugation₂ X B = conjugation₂ X (A * B) := by
  simp only [conjugation₂, Matrix.mul_assoc, gl_inv_mul_cancel_left]

theorem matrixConj_pow (X : GL (Fin d) K) (A : Matrix (Fin d) (Fin d) K) (n : ℕ) : conjugation₂ X A ^ n = conjugation₂ X (A ^ n) := by
  induction n with
  | zero => simp [conjugation₂, coe_mul_coe_inv_GL]
  | succ n ih => rw [pow_succ, ih, matrixConj_mul₂, pow_succ]

theorem matrixConj_aeval (X : GL (Fin d) K) (A : Matrix (Fin d) (Fin d) K) (p : K[X]) :
    aeval (conjugation₂ X A) p = conjugation₂ X (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; simp [conjugation₂, Matrix.mul_add, Matrix.add_mul]
  | monomial n a => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, matrixConj_pow]; simp [conjugation₂]

theorem trace_matrixConj (X : GL (Fin d) K) (A : Matrix (Fin d) (Fin d) K) : (conjugation₂ X A).trace = A.trace := by
  rw [conjugation₂, Matrix.trace_mul_comm, ← Matrix.mul_assoc, coe_inv_mul_coe_GL, Matrix.one_mul]

theorem eq_of_matrixConj_eq (X : GL (Fin d) K) {A B : Matrix (Fin d) (Fin d) K} (h : conjugation₂ X A = conjugation₂ X B) : A = B := by
  have := congrArg (fun M => conjugation₂ X⁻¹ M) h
  simp only [conjugation₂, inv_inv, Matrix.mul_assoc] at this
  simpa only [gl_inv_mul_cancel_left, coe_inv_mul_coe_GL, Matrix.mul_one] using this

theorem aeval_eq_zero_of_isNilpotent_of_pow_eq_one [CharZero K] {M : Matrix (Fin d) (Fin d) K} {e : ℕ} (he : 0 < e) (hM : M ^ e = 1)
    (p : K[X]) (hn : IsNilpotent (aeval M p)) : aeval M p = 0 := by
  let φ := Matrix.toLinAlgEquiv' (R := K) (n := Fin d)
  have hs : Module.End.IsSemisimple (φ M) := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := X ^ e - C 1) (Polynomial.separable_X_pow_sub_C (1 : K) (by exact_mod_cast he.ne') one_ne_zero).squarefree ?_
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← map_pow, hM, map_one, sub_self]
  have h2 := Module.End.eq_zero_of_isNilpotent_isSemisimple (hn.map φ.toAlgHom) (by
    have := hs.aeval p; rwa [Polynomial.aeval_algEquiv, AlgHom.comp_apply] at this)
  exact φ.injective (h2.trans (map_zero φ).symm)
end TameTaylorWilesSystems.PowerSumTriangular
end
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K] {d : ℕ}

def bP (u v : Fin (d + 1) → K) (k : Fin (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) K := fun i j =>
  Fin.cases (v i) (fun j' => (if i = k.succAbove j' then 1 else 0) - u (k.succAbove j') / (u ⬝ᵥ v) * v i) j

theorem div_dotProduct_vecMul_bP (u v : Fin (d + 1) → K) (k : Fin (d + 1)) (hs : u ⬝ᵥ v ≠ 0) :
    (fun j => u j / (u ⬝ᵥ v)) ᵥ* bP u v k = Pi.single 0 1 := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp only [Matrix.vecMul, dotProduct, bP, Fin.cases_zero, Pi.single_eq_same]
    simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div]; exact div_self hs
  · simp only [Matrix.vecMul, dotProduct, bP, Fin.cases_succ, Pi.single_apply, Fin.succ_ne_zero, if_false,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sub_eq_zero]
    generalize hS : (∑ i, u i * v i) = S
    have hS0 : S ≠ 0 := hS ▸ hs
    simp_rw [show ∀ x, u x / S * (u (k.succAbove j') / S * v x) = u (k.succAbove j') / S / S * (u x * v x)
      from fun x => by ring]
    rw [← Finset.mul_sum, hS, div_mul_cancel₀ _ hS0]

theorem det_bP_ne_zero (u v : Fin (d + 1) → K) (k : Fin (d + 1)) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0) :
    (bP u v k).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e1 := congrArg (fun y => (fun j => u j / (u ⬝ᵥ v)) ⬝ᵥ y) e
  simp only [Matrix.dotProduct_mulVec, div_dotProduct_vecMul_bP u v k hs, dotProduct_zero] at e1
  have x0 : x 0 = 0 := by simpa [dotProduct, Pi.single_apply] using e1
  have col : ∀ i, (bP u v k *ᵥ x) i = ∑ j' : Fin d, x j'.succ * ((if i = k.succAbove j' then 1 else 0) -
      u (k.succAbove j') / (u ⬝ᵥ v) * v i) := fun i => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, bP, x0, mul_comm]
  set α := ∑ j' : Fin d, x j'.succ * (u (k.succAbove j') / (u ⬝ᵥ v))
  have col' : ∀ i, (bP u v k *ᵥ x) i = (∑ j' : Fin d, if i = k.succAbove j' then x j'.succ else 0) - α * v i :=
    fun i => by
      rw [col]; simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hα : α = 0 := by
    have := col' k; rw [e, Finset.sum_eq_zero (fun j _ => if_neg (Fin.succAbove_ne k j).symm)] at this
    have h2 : α * v k = 0 := by simpa using this.symm
    exact (mul_eq_zero.1 h2).resolve_right hk
  apply hx; funext j
  refine Fin.cases x0 (fun j' => ?_) j
  have := col' (k.succAbove j'); rw [e, hα, zero_mul, sub_zero] at this
  rw [Finset.sum_eq_single j' (fun b _ hb => if_neg fun h => hb (Fin.succAbove_right_injective h).symm)
    (by simp)] at this
  simpa using this.symm

abbrev e0 (K : Type) [Field K] (d : ℕ) : Fin (d + 1) → K := Pi.single 0 1

def bG (u v : Fin (d + 1) → K) (k : Fin (d + 1)) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0) : GL (Fin (d + 1)) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (bP u v k) (det_bP_ne_zero u v k hs hk)

theorem bG_mulVec_e0 (u v : Fin (d + 1) → K) (k) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0) :
    (bG u v k hs hk : Matrix _ _ K) *ᵥ e0 K d = v := by
  funext i; simp [bG, Matrix.mulVec_single, bP]

theorem e0_vecMul_bG_inv (u v : Fin (d + 1) → K) (k) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0) :
    e0 K d ᵥ* (((bG u v k hs hk)⁻¹ : GL _ K) : Matrix _ _ K) = fun j => u j / (u ⬝ᵥ v) := by
  have e := div_dotProduct_vecMul_bP u v k hs
  rw [show e0 K d = Pi.single 0 1 from rfl, ← e, Matrix.vecMul_vecMul]
  have : (bP u v k : Matrix _ _ K) = (bG u v k hs hk : Matrix _ _ K) := rfl
  rw [this, coe_mul_coe_inv_GL, Matrix.vecMul_one]

theorem step (u v : Fin (d + 1) → K) (k) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {c : K} (hM : M *ᵥ v = c • v) (i : Fin (d + 1)) :
    conjugation₂ (bG u v k hs hk)⁻¹ M i 0 = if i = 0 then c else 0 := by
  set P := bG u v k hs hk
  have hv : ((P⁻¹ : GL _ K) : Matrix _ _ K) *ᵥ v = e0 K d := by
    rw [← bG_mulVec_e0 u v k hs hk, Matrix.mulVec_mulVec, coe_inv_mul_coe_GL, Matrix.one_mulVec]
  have : conjugation₂ P⁻¹ M *ᵥ e0 K d = c • e0 K d := by
    simp only [conjugation₂, inv_inv, ← Matrix.mulVec_mulVec]
    rw [bG_mulVec_e0 u v k hs hk, hM, Matrix.mulVec_smul, hv]
  have := congrFun this i
  rw [Matrix.mulVec_single] at this
  simpa [Pi.single_apply] using this

theorem step_row (u v : Fin (d + 1) → K) (k) (hs : u ⬝ᵥ v ≠ 0) (hk : v k ≠ 0)
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {z : K} (hM : u ᵥ* M = z • u) (j : Fin (d + 1)) :
    conjugation₂ (bG u v k hs hk)⁻¹ M 0 j = if j = 0 then z else 0 := by
  set P := bG u v k hs hk
  have hu : (fun j => u j / (u ⬝ᵥ v)) ᵥ* M = z • fun j => u j / (u ⬝ᵥ v) := by
    have : (fun j => u j / (u ⬝ᵥ v)) = (u ⬝ᵥ v)⁻¹ • u := by funext j; simp [div_eq_inv_mul]
    rw [this, Matrix.smul_vecMul, hM, smul_comm]
  have : e0 K d ᵥ* conjugation₂ P⁻¹ M = z • e0 K d := by
    simp only [conjugation₂, inv_inv, ← Matrix.vecMul_vecMul]
    rw [e0_vecMul_bG_inv u v k hs hk, hu, Matrix.smul_vecMul]
    exact congrArg (z • ·) (div_dotProduct_vecMul_bP u v k hs)
  have := congrFun this j
  rw [Matrix.single_vecMul] at this
  simpa [Pi.single_apply] using this
end TameTaylorWilesSystems.PowerSumTriangular
end
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K] {d : ℕ}

def ext1 (Y : Matrix (Fin d) (Fin d) K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K := fun i j =>
  Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Y i' j') j) i

@[simp] theorem ext1_00 (Y : Matrix (Fin d) (Fin d) K) : ext1 Y 0 0 = 1 := rfl
@[simp] theorem ext1_0s (Y : Matrix (Fin d) (Fin d) K) (j : Fin d) : ext1 Y 0 j.succ = 0 := rfl
@[simp] theorem ext1_s0 (Y : Matrix (Fin d) (Fin d) K) (i : Fin d) : ext1 Y i.succ 0 = 0 := rfl
@[simp] theorem extendByOne_succ_succ (Y : Matrix (Fin d) (Fin d) K) (i j : Fin d) : ext1 Y i.succ j.succ = Y i j := rfl

theorem ext1_mul (A B : Matrix (Fin d) (Fin d) K) : ext1 A * ext1 B = ext1 (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem ext1_one : ext1 (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

def extendByOneGL (Y : GL (Fin d) K) : GL (Fin (d + 1)) K :=
  ⟨ext1 Y, ext1 (Y⁻¹ : GL _ K), by rw [ext1_mul, coe_mul_coe_inv_GL, ext1_one], by rw [ext1_mul, coe_inv_mul_coe_GL, ext1_one]⟩

theorem extendByOneGL_inv (Y : GL (Fin d) K) : (((extendByOneGL Y)⁻¹ : GL _ K) : Matrix _ _ K) = ext1 ((Y⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := rfl

def Sh (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K) : Prop := ∀ i : Fin d, Q i.succ 0 = 0
abbrev lr (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K) : Matrix (Fin d) (Fin d) K := Q.submatrix Fin.succ Fin.succ

theorem sh_mul {Q R : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ : Sh Q) (hR : Sh R) :
    Sh (Q * R) ∧ (Q * R) 0 0 = Q 0 0 * R 0 0 ∧ lr (Q * R) = lr Q * lr R := by
  have hR' : ∀ i : Fin d, R i.succ 0 = 0 := hR
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hQ i, hR']
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hR']
  · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_succ, hQ i]

theorem sh_one : Sh (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) := fun i => Matrix.one_apply_ne (Fin.succ_ne_zero i)

theorem sh_pow {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ : Sh Q) (n : ℕ) :
    Sh (Q ^ n) ∧ (Q ^ n) 0 0 = Q 0 0 ^ n ∧ lr (Q ^ n) = lr Q ^ n := by
  induction n with
  | zero => refine ⟨sh_one, by simp, ?_⟩; ext i j; simp [Matrix.one_apply]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := sh_mul ih.1 hQ
    rw [pow_succ, pow_succ, pow_succ]; exact ⟨a, by rw [b, ih.2.1], by rw [c, ih.2.2]⟩

theorem trace_succ (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K) : Q.trace = Q 0 0 + (lr Q).trace := by
  simp [Matrix.trace, Fin.sum_univ_succ]

theorem matrixConj_mul₅ (X Y : GL (Fin d) K) (M : Matrix (Fin d) (Fin d) K) : conjugation₂ (X * Y) M = conjugation₂ X (conjugation₂ Y M) := by
  simp [conjugation₂, Matrix.mul_assoc]

theorem matrixConj_extendByOneGL {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ : Sh Q) (Y : GL (Fin d) K) :
    Sh (conjugation₂ (extendByOneGL Y) Q) ∧ conjugation₂ (extendByOneGL Y) Q 0 0 = Q 0 0 ∧ lr (conjugation₂ (extendByOneGL Y) Q) = conjugation₂ Y (lr Q) ∧
    ∀ j : Fin d, conjugation₂ (extendByOneGL Y) Q 0 j.succ = ∑ l : Fin d, Q 0 l.succ * ((Y⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) l j := by
  have hQ' : ∀ i : Fin d, Q i.succ 0 = 0 := hQ
  have e : conjugation₂ (extendByOneGL Y) Q = ext1 (Y : Matrix (Fin d) (Fin d) K) * Q * ext1 ((Y⁻¹ : GL (Fin d) K) : Matrix (Fin d) (Fin d) K) := rfl
  rw [e]
  refine ⟨fun i => ?_, ?_, ?_, fun j => ?_⟩
  · simp [ Matrix.mul_apply, Fin.sum_univ_succ, hQ', Finset.sum_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hQ', Finset.sum_mul]
  · ext i j; simp [Matrix.mul_apply, Fin.sum_univ_succ, hQ', Finset.sum_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hQ', Finset.sum_mul]

theorem exists_ev [IsAlgClosed K] (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    ∃ (c : K) (v : Fin (d + 1) → K), v ≠ 0 ∧ M *ᵥ v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  exact ⟨c, v, hv.2, by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul⟩

theorem isUpperTriangular_of_lowerRightBlock {R : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hR : Sh R) (h : IsUpperTriangularMatrix (lr R)) : IsUpperTriangularMatrix R := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact hR i
    | succ j => exact h (Fin.succ_lt_succ_iff.1 hij)

theorem tri [IsAlgClosed K] : ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) K), ∃ X : GL (Fin d) K, IsUpperTriangularMatrix (conjugation₂ X M)
  | 0, M => ⟨1, fun i => Fin.elim0 i⟩
  | d + 1, M => by
    obtain ⟨c, v, hv, hM⟩ := exists_ev M
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    have hs : Pi.single k (1 : K) ⬝ᵥ v ≠ 0 := by rwa [single_dotProduct, one_mul]
    set P := bG (Pi.single k 1) v k hs hk
    have hQ : Sh (conjugation₂ P⁻¹ M) := fun i => by rw [step _ v k hs hk hM]; simp [Fin.succ_ne_zero]
    obtain ⟨Y, hY⟩ := tri d (lr (conjugation₂ P⁻¹ M))
    refine ⟨extendByOneGL Y * P⁻¹, ?_⟩
    rw [matrixConj_mul₅]
    obtain ⟨a, -, b, -⟩ := matrixConj_extendByOneGL hQ Y
    exact isUpperTriangular_of_lowerRightBlock a (b ▸ hY)
end TameTaylorWilesSystems.PowerSumTriangular
end
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K] {d : ℕ}

theorem trace_pow_eq_sum_of_conj_upperTriangular (X : GL (Fin d) K) (M : Matrix (Fin d) (Fin d) K) (hT : IsUpperTriangularMatrix (conjugation₂ X M)) (n : ℕ) :
    (M ^ n).trace = ∑ i, conjugation₂ X M i i ^ n := by
  rw [← trace_matrixConj X, ← matrixConj_pow, upperTriangular_trace_pow hT]

theorem count_eq [CharZero K] {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : ι → K) (g : ι' → K)
    (h : ∀ n : ℕ, ∑ i, f i ^ n = ∑ j, g j ^ n) (t : K) :
    (univ.filter (f · = t)).card = (univ.filter (g · = t)).card := by
  have := dk f g 1 1 (by simpa using h) t
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

theorem mem_of_traces [CharZero K] {ι : Type} [Fintype ι] (z : ι → K) {M : Matrix (Fin d) (Fin d) K}
    (h : ∀ n : ℕ, (M ^ n).trace = ∑ i, z i ^ n) (X : GL (Fin d) K) (hT : IsUpperTriangularMatrix (conjugation₂ X M)) (k : Fin d) :
    ∃ i, z i = conjugation₂ X M k k := by
  have := count_eq (fun j => conjugation₂ X M j j) z (fun n => (trace_pow_eq_sum_of_conj_upperTriangular X M hT n).symm.trans (h n)) (conjugation₂ X M k k)
  have h1 : 0 < (univ.filter ((fun j => conjugation₂ X M j j) · = conjugation₂ X M k k)).card :=
    Finset.card_pos.2 ⟨k, by simp⟩
  rw [this] at h1
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h1
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

theorem det_matrixConj (X : GL (Fin d) K) (M : Matrix (Fin d) (Fin d) K) : (conjugation₂ X M).det = M.det := by
  rw [conjugation₂, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, coe_inv_mul_coe_GL, Matrix.det_one, one_mul]

theorem matrixConj_sub_scalar (X : GL (Fin d) K) (M : Matrix (Fin d) (Fin d) K) (c : K) :
    conjugation₂ X (M - c • 1) = conjugation₂ X M - c • 1 := by
  simp [conjugation₂, Matrix.mul_sub, Matrix.sub_mul, coe_mul_coe_inv_GL]

theorem eig_of_traces [CharZero K] [IsAlgClosed K] {ι : Type} [Fintype ι] (c : ι → K) (i0 : ι) (hc : c i0 ≠ 0)
    (M : Matrix (Fin d) (Fin d) K) (h : ∀ n : ℕ, (M ^ (n + 1)).trace = ∑ i, c i ^ (n + 1)) :
    ∃ v, v ≠ 0 ∧ M *ᵥ v = c i0 • v := by
  obtain ⟨X, hT⟩ := tri d M
  set T := conjugation₂ X M
  have e := dk (fun j => T j j) c (fun j => T j j) c (fun n => by
    have := (trace_pow_eq_sum_of_conj_upperTriangular X M hT (n + 1)).symm.trans (h n)
    simpa only [pow_succ'] using this) (c i0)
  have s1 : ∑ j ∈ univ.filter ((fun j => T j j) · = c i0), T j j =
      ((univ.filter ((fun j => T j j) · = c i0)).card : K) * c i0 := by
    rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2, Finset.sum_const, nsmul_eq_mul]
  have s2 : ∑ i ∈ univ.filter (c · = c i0), c i = ((univ.filter (c · = c i0)).card : K) * c i0 := by
    rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.1 hj).2, Finset.sum_const, nsmul_eq_mul]
  rw [s1, s2] at e
  have e2 := mul_right_cancel₀ hc e
  have h1 : 0 < (univ.filter (c · = c i0)).card := Finset.card_pos.2 ⟨i0, by simp⟩
  have h2 : 0 < (univ.filter ((fun j => T j j) · = c i0)).card := Nat.cast_inj.1 e2 ▸ h1
  obtain ⟨k, hk⟩ := Finset.card_pos.1 h2
  have hk' : T k k = c i0 := (Finset.mem_filter.1 hk).2
  have hU : IsUpperTriangularMatrix (T - c i0 • 1) := hT.sub (by rw [Matrix.smul_one_eq_diagonal]; exact blockTriangular_diagonal _)
  have hd : (M - c i0 • 1).det = 0 := by
    rw [← det_matrixConj X, matrixConj_sub_scalar, Matrix.det_of_isUpperTriangular hU]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk'])
  obtain ⟨v, hv, e3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at e3
  exact e3

theorem matrixConj_zero (X : GL (Fin d) K) : conjugation₂ X 0 = 0 := by simp [conjugation₂]

theorem kill [CharZero K] [IsAlgClosed K] {ι : Type} [Fintype ι] (z : ι → K) {A : Matrix (Fin d) (Fin d) K}
    {e : ℕ} (he : 0 < e) (hA : A ^ e = 1) (h : ∀ n : ℕ, (A ^ n).trace = ∑ i, z i ^ n) (Z : Finset K)
    (hZ : ∀ i, z i ∈ Z) : aeval A (∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)) = 0 := by
  obtain ⟨X, hT⟩ := tri d A
  set g := ∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)
  obtain ⟨hu, hd⟩ := upperTriangular_aeval hT g
  rw [matrixConj_aeval] at hu hd
  have hs : ∀ i j, j ≤ i → conjugation₂ X (aeval A g) i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · exact hu hlt
    · rw [hd]
      obtain ⟨k, hk⟩ := mem_of_traces z h X hT j
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (hk ▸ hZ k) (by simp [hk])
  refine aeval_eq_zero_of_isNilpotent_of_pow_eq_one he hA g ⟨d, eq_of_matrixConj_eq X ?_⟩
  rw [← matrixConj_pow, pow_eq_zero_of_strictUpperTriangular hs, matrixConj_zero]

theorem one_of [CharZero K] [IsAlgClosed K] {A : Matrix (Fin d) (Fin d) K} {e : ℕ} (he : 0 < e)
    (hA : A ^ e = 1) (h : ∀ n : ℕ, (A ^ n).trace = d) : A = 1 := by
  have := kill (fun _ : Fin d => (1 : K)) he hA (fun n => by simp [h n]) {1} (fun _ => Finset.mem_singleton_self _)
  simpa [sub_eq_zero] using this
end TameTaylorWilesSystems.PowerSumTriangular
end
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K] {d : ℕ}

theorem comm_aeval {A B : Matrix (Fin d) (Fin d) K} (h : A * B = B * A) (p : K[X]) :
    aeval A p * B = B * aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg _ ((Commute.pow_left h n).eq)

theorem lr_aeval {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ : Sh Q) (p : K[X]) :
    lr (aeval Q p) = aeval (lr Q) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      ← (sh_pow hQ n).2.2]; rfl

theorem tr_aeval {A B : Matrix (Fin d) (Fin d) K} {z c : Fin d → K}
    (h : ∀ n m : ℕ, (B ^ n * A ^ m).trace = ∑ i, c i ^ n * z i ^ m) (n : ℕ) (p : K[X]) :
    (B ^ n * aeval A p).trace = ∑ i, c i ^ n * p.eval (z i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.trace_add, hp, hq, ← Finset.sum_add_distrib]; simp [mul_add]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, Matrix.trace_smul, h, Finset.smul_sum]
    simp only [smul_eq_mul, Polynomial.eval_monomial]
    exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def lag (Z : Finset K) (z0 : K) : K[X] :=
  (∏ ζ ∈ Z.erase z0, (Polynomial.X - Polynomial.C ζ)) * Polynomial.C (∏ ζ ∈ Z.erase z0, (z0 - ζ))⁻¹

theorem eval_lagrangeBasisPoly₂ (Z : Finset K) (z0 : K) {t : K} (ht : t ∈ Z) : (lag Z z0).eval t = if t = z0 then 1 else 0 := by
  unfold lag
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  split_ifs with h
  · subst h; simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun ζ hζ => sub_ne_zero.2 (Finset.ne_of_mem_erase hζ).symm)
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, ht⟩) (by simp), zero_mul]

theorem X_sub_C_mul_lag_eq_C_mul_prod (Z : Finset K) {z0 : K} (h0 : z0 ∈ Z) :
    ∃ a : K, (Polynomial.X - Polynomial.C z0) * lag Z z0 = Polynomial.C a * ∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ) := by
  refine ⟨(∏ ζ ∈ Z.erase z0, (z0 - ζ))⁻¹, ?_⟩
  rw [lag, ← Finset.mul_prod_erase Z _ h0]; ring

theorem aeval_lin (A : Matrix (Fin d) (Fin d) K) (z0 : K) :
    aeval A (Polynomial.X - Polynomial.C z0) = A - z0 • 1 := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem proj {A B : Matrix (Fin d) (Fin d) K} (hAB : A * B = B * A) {Z : Finset K}
    (hg : aeval A (∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)) = 0) {z0 : K} (h0 : z0 ∈ Z) :
    A * aeval A (lag Z z0) = z0 • aeval A (lag Z z0) ∧ aeval A (lag Z z0) * aeval A (lag Z z0) = aeval A (lag Z z0) ∧
    aeval A (lag Z z0) * B = B * aeval A (lag Z z0) := by
  obtain ⟨a, ha⟩ := X_sub_C_mul_lag_eq_C_mul_prod Z h0
  have k0 : (A - z0 • 1) * aeval A (lag Z z0) = 0 := by
    rw [← aeval_lin, ← map_mul, ha, map_mul, hg, mul_zero]
  have k1 : A * aeval A (lag Z z0) = z0 • aeval A (lag Z z0) := by
    rw [Matrix.sub_mul, sub_eq_zero, Matrix.smul_mul, Matrix.one_mul] at k0; exact k0
  refine ⟨k1, ?_, comm_aeval hAB _⟩
  have hr : (lag Z z0 - 1).IsRoot z0 := by simp [Polynomial.IsRoot, eval_lagrangeBasisPoly₂ Z z0 h0]
  obtain ⟨q, hq⟩ : ∃ q, lag Z z0 - 1 = (Polynomial.X - Polynomial.C z0) * q :=
    ⟨_, ((Polynomial.mul_divByMonic_eq_iff_isRoot).2 hr).symm⟩
  have : aeval A (lag Z z0) * (aeval A (lag Z z0) - 1) = 0 := by
    rw [← map_one (aeval (R := K) A), ← map_sub, ← map_mul, hq, mul_left_comm, ← mul_assoc, map_mul,
      map_mul, aeval_lin, k0, zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this

theorem pow_proj {B E : Matrix (Fin d) (Fin d) K} (hEE : E * E = E) (hEB : E * B = B * E) (n : ℕ) :
    (B * E) ^ (n + 1) = B ^ (n + 1) * E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ B (n + 1), Matrix.mul_assoc, ← Matrix.mul_assoc E, hEB, Matrix.mul_assoc B,
      hEE, Matrix.mul_assoc]
end TameTaylorWilesSystems.PowerSumTriangular
end
section
open Matrix Finset Polynomial
open scoped Classical

namespace TameTaylorWilesSystems.PowerSumTriangular
variable {K : Type} [Field K]

theorem ind [CharZero K] [IsAlgClosed K] (Z : Finset K) : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) K)
    (z c : Fin d → K), A * B = B * A → aeval A (∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)) = 0 →
    (∀ i, z i ∈ Z) → (∀ i, c i ≠ 0) → (∀ n m : ℕ, (B ^ n * A ^ m).trace = ∑ i, c i ^ n * z i ^ m) →
    ∃ X : GL (Fin d) K, conjugation₂ X A = diagonal z ∧ IsUpperTriangularMatrix (conjugation₂ X B) ∧ ∀ i, conjugation₂ X B i i = c i
  | 0, A, B, z, c, _, _, _, _, _ => ⟨1, by ext i; exact Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | d + 1, A, B, z, c, hAB, hg, hz, hc, htr => by
    obtain ⟨hAE, hEE, hEB⟩ := proj hAB hg (hz 0)
    have htrE : ∀ n : ℕ, ((B * aeval A (lag Z (z 0))) ^ (n + 1)).trace = ∑ i : {i // z i = z 0}, c i ^ (n + 1) :=
      fun n => by
      rw [pow_proj hEE hEB, tr_aeval htr, ← Finset.sum_subtype (univ.filter (fun i => z i = z 0)) (by simp)
        (fun i => c i ^ (n + 1)), Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by rw [eval_lagrangeBasisPoly₂ Z (z 0) (hz i)]; split_ifs <;> simp
    generalize hE : aeval A (lag Z (z 0)) = E at hAE hEE hEB htrE
    set z0 := z 0
    obtain ⟨w, hw, hBw⟩ := eig_of_traces (fun i : {i // z i = z0} => c i) ⟨0, rfl⟩ (hc 0) (B * E) htrE
    set v := E *ᵥ w
    have hBv : B *ᵥ v = c 0 • v := by
      have : B * E = E * (B * E) := (by rw [← Matrix.mul_assoc, hEB, Matrix.mul_assoc, hEE] : E * (B * E) = B * E).symm
      rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_smul]
    have hv : v ≠ 0 := fun h0 => by
      rw [← Matrix.mulVec_mulVec] at hBw
      rw [show E *ᵥ w = 0 from h0, Matrix.mulVec_zero] at hBw
      exact hw (smul_eq_zero.1 hBw.symm |>.resolve_left (hc 0))
    have hAv : A *ᵥ v = z0 • v := by rw [Matrix.mulVec_mulVec, hAE, Matrix.smul_mulVec]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    set u := Pi.single k (1 : K) ᵥ* E
    have hs : u ⬝ᵥ v ≠ 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hEE, ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
      exact hk
    have huA : u ᵥ* A = z0 • u := by
      rw [Matrix.vecMul_vecMul, (hE ▸ comm_aeval (rfl : A * A = A * A) (lag Z z0) : E * A = A * E), hAE, Matrix.vecMul_smul]
    set P := bG u v k hs hk
    have hQA : ∀ i, conjugation₂ P⁻¹ A i 0 = if i = 0 then z0 else 0 := step u v k hs hk hAv
    have hQA' : ∀ j, conjugation₂ P⁻¹ A 0 j = if j = 0 then z0 else 0 := step_row u v k hs hk huA
    have hQB : ∀ i, conjugation₂ P⁻¹ B i 0 = if i = 0 then c 0 else 0 := step u v k hs hk hBv
    have shA : Sh (conjugation₂ P⁻¹ A) := fun i => by rw [hQA]; simp [Fin.succ_ne_zero]
    have shB : Sh (conjugation₂ P⁻¹ B) := fun i => by rw [hQB]; simp [Fin.succ_ne_zero]
    have hcm : lr (conjugation₂ P⁻¹ A) * lr (conjugation₂ P⁻¹ B) = lr (conjugation₂ P⁻¹ B) * lr (conjugation₂ P⁻¹ A) := by
      rw [← (sh_mul shA shB).2.2, ← (sh_mul shB shA).2.2, matrixConj_mul₂, matrixConj_mul₂, hAB]
    have hkill : aeval (lr (conjugation₂ P⁻¹ A)) (∏ ζ ∈ Z, (Polynomial.X - Polynomial.C ζ)) = 0 := by
      rw [← lr_aeval shA, matrixConj_aeval, hg, matrixConj_zero]; rfl
    have q0 : conjugation₂ P⁻¹ B 0 0 = c 0 := by rw [hQB]; simp
    have q0' : conjugation₂ P⁻¹ A 0 0 = z 0 := by rw [hQA, if_pos rfl]
    have htr' : ∀ n m : ℕ, (lr (conjugation₂ P⁻¹ B) ^ n * lr (conjugation₂ P⁻¹ A) ^ m).trace =
        ∑ i : Fin d, c i.succ ^ n * z i.succ ^ m := by
      intro n m
      obtain ⟨sb, b0, bl⟩ := sh_pow shB n
      obtain ⟨sa, a0, al⟩ := sh_pow shA m
      obtain ⟨-, m0, ml⟩ := sh_mul sb sa
      have e1 : (conjugation₂ P⁻¹ B ^ n * conjugation₂ P⁻¹ A ^ m).trace = ∑ i, c i ^ n * z i ^ m := by
        rw [matrixConj_pow, matrixConj_pow, matrixConj_mul₂, trace_matrixConj, htr]
      have e2 := trace_succ (conjugation₂ P⁻¹ B ^ n * conjugation₂ P⁻¹ A ^ m)
      rw [m0, b0, a0, ml, bl, al, e1, Fin.sum_univ_succ, q0, q0'] at e2
      exact (add_left_cancel e2).symm
    obtain ⟨Y, h1, h2, h3⟩ := ind Z d _ _ (fun i => z i.succ) (fun i => c i.succ) hcm hkill
      (fun i => hz _) (fun i => hc _) htr'
    refine ⟨extendByOneGL Y * P⁻¹, ?_, ?_, ?_⟩ <;> rw [matrixConj_mul₅]
    · obtain ⟨a, b, cc, dd⟩ := matrixConj_extendByOneGL shA Y
      ext i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rw [b, q0']; simp
        | succ j =>
          rw [dd]; simp only [hQA', Fin.succ_ne_zero, if_false, zero_mul, Finset.sum_const_zero]
          exact (Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => rw [a i]; simp [Fin.succ_ne_zero]
        | succ j =>
          have := congrFun (congrFun cc i) j
          simp only [lr, Matrix.submatrix_apply] at this
          rw [this, h1]; simp [Matrix.diagonal_apply]
    · obtain ⟨a, -, cc, -⟩ := matrixConj_extendByOneGL shB Y
      exact isUpperTriangular_of_lowerRightBlock a (cc ▸ h2)
    · obtain ⟨-, b, cc, -⟩ := matrixConj_extendByOneGL shB Y
      intro i
      induction i using Fin.cases with
      | zero => rw [b, q0]
      | succ i =>
        have := congrFun (congrFun cc i) i
        simp only [lr, Matrix.submatrix_apply] at this
        rw [this, h3]

theorem la [CharZero K] [IsAlgClosed K] {d : ℕ} (A B : Matrix (Fin d) (Fin d) K) (z c : Fin d → K) {e : ℕ}
    (he : 0 < e) (hA : A ^ e = 1) (hAB : A * B = B * A) (hc : ∀ i, c i ≠ 0)
    (htr : ∀ n m : ℕ, (B ^ n * A ^ m).trace = ∑ i, c i ^ n * z i ^ m) :
    ∃ X : GL (Fin d) K, conjugation₂ X A = diagonal z ∧ IsUpperTriangularMatrix (conjugation₂ X B) ∧ (∀ i, conjugation₂ X B i i = c i) ∧
      ∀ i j, z i ≠ z j → conjugation₂ X B i j = 0 := by
  have hk := kill z he hA (fun m => by simpa using htr 0 m) (univ.image z) (fun i => Finset.mem_image_of_mem z (Finset.mem_univ i))
  obtain ⟨X, h1, h2, h3⟩ := ind (univ.image z) d A B z c hAB hk (fun i => Finset.mem_image_of_mem z (Finset.mem_univ i)) hc htr
  refine ⟨X, h1, h2, h3, fun i j hij => ?_⟩
  have e1 : conjugation₂ X A * conjugation₂ X B = conjugation₂ X B * conjugation₂ X A := by rw [matrixConj_mul₂, matrixConj_mul₂, hAB]
  rw [h1] at e1
  have e2 := congrFun (congrFun e1 i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, ← sub_eq_zero] at e2
  have e3 : (z i - z j) * conjugation₂ X B i j = 0 := by rw [← e2]; ring
  exact (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hij)
end TameTaylorWilesSystems.PowerSumTriangular
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems
namespace T
def Jac : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (χ : Fin a → Fv x.v → ℂ) (ϖ : (Fv x.v)ˣ)
  (u : ℕ → ℂ), ρ.Good → (∀ j, IsTameChar x.v (χ j)) → Unif ϖ →
  ∀ y ∈ Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ), y ≠ 0 →
  (∀ j ≤ a, u j ≠ 0 ∧ hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ)
    (diagonalPowerOnSet ϖ (firstS a j)) y = u j • y) →
  ∃ ξ : Fin a → BaseChangeAndInduction.Chr x, (∀ i, Continuous (ξ i)) ∧
    supp (cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧
    (∀ i (t : x.Kˣ), Valued.v (t : x.K) = 1 → (ξ i t : ℂ) = χ i t) ∧
    ∀ i, (ξ i ϖ : ℂ) * (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ i.val * u (i + 1) / u i
def Psi : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) ψ (b : Fin a → ℕ) (hb : ∀ i, b i < a)
  (χ : Fin a → Fv x.v → ℂ) (ξ : Fin a → BaseChangeAndInduction.Chr x), GoodPsi x ψ → ρ.Good → Generic ρ ψ → Monotone b →
  (∀ j, IsTameChar x.v (χ j)) →
  (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
  Iso ρ.π (Par x.v b) (chB x.v b χ) ≠ ⊥ → (∀ i, Continuous (ξ i)) →
  supp (cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) →
  ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1
def SphericalHeckeEigenvalueSupport : Prop := ∀ (x : Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (ϖ : (Fv x.v)ˣ), ρ.Good → Unif ϖ → 0 < a →
  Iso ρ.π (Kx x.v a) 1 ≠ ⊥ → ∃ z : Fin a → ℂ,
    supp (cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x (z i))) ∧
    ∀ y ∈ Iso ρ.π (Kx x.v a) 1, hkR ρ.π (Kx x.v a) (Kx x.v a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) y =
      ((Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) * ∑ i, (BaseChangeAndInduction.nu x (z i) ϖ : ℂ)) • y
def PrincipalSeriesOfTraces : Prop := ∀ (l a : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (w : Pl L) (P : Ideal Zb)
  (r : Rep a (Ol l)) (ϖ : (Fv w)ˣ) (ξ : Fin a → (Fv w)ˣ →* (Ql l)ˣ) (χ : Fin a → Fv w → Ql l),
  Ov w P → IsRep (loc L P) r → Unif ϖ → (∀ i, IsTameChar w (χ i)) →
  (∀ i (t : (Fv w)ˣ), Valued.v (t : Fv w) = 1 → (ξ i t : Ql l) = χ i t) →
  (∃ e : ℕ, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal L, r g ^ e = 1) →
  (∀ g ∈ loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → (gen r g).val.trace = ∑ i, (ξ i t : Ql l)) →
  PSg w P r ϖ χ fun i => ξ i ϖ
def LocalReciprocityProperties : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L) (P : Ideal Zb), Ov w P →
  (∀ g ∈ Ine P ⊓ Gal L, Valued.v (rc w P g) = 1) ∧
  (∀ t : (Fv w)ˣ, ∃ g ∈ loc L P, rc w P g = t ∧ (Valued.v (t : Fv w) = 1 → g ∈ Ine P) ∧
    (Unif t → IsFrob L P g⁻¹)) ∧
  (∀ g h, rc w P g ≠ 0 → rc w P h ≠ 0 → rc w P (g * h) = rc w P g * rc w P h ∧
    rc w P g⁻¹ = (rc w P g)⁻¹) ∧
  ∀ φ, IsFrob L P φ → Valued.v (rc w P φ⁻¹) = WithZero.exp (-1 : ℤ)
end T
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def CommonEig : Prop := ∀ (K V : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ι : Type) [Finite ι] (f : ι → Module.End K V),
  (∀ i j, Commute (f i) (f j)) → Nontrivial V → ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : K, f i v = c • v

def NilRed : Prop := ∀ (l n : ℕ) [Fact l.Prime] (Y : Matrix (Fin n) (Fin n) (Ol l)),
  (∀ c : Ql l, (Y.map (algebraMap (Ol l) (Ql l))).charpoly.IsRoot c → ‖c‖ < 1) →
  IsNilpotent (Y.map (residue (Ol l)))

def Hyp : Prop := ∀ (K : Type) [Field K] (K0 : Subring K) (a n : ℕ) (β : Multiset K) (α : K),
  Finite K0 → (∀ b ∈ β, b ∈ K0) → α ∈ K0 → β.card = a → β.count α = n → 2 ^ a < Nat.card K0 →
  ∃ c : ℕ → K, (∀ j, c j ∈ K0) ∧ ∀ γ ≤ β, γ.card = n →
    ∑ j ∈ Finset.range (n + 1), c j * γ.esymm j =
      ∑ j ∈ Finset.range (n + 1), c j * (Multiset.replicate n α).esymm j → γ = Multiset.replicate n α

def TameLog : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (M : ℕ),
  0 < M → M ∣ Ideal.absNorm v.asIdeal - 1 → ∃ ℓ : Fv v → ZMod M,
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → ℓ (x * y) = ℓ x + ℓ y) ∧
    (∀ x, Valued.v (x - 1) < 1 → ℓ x = 0) ∧ ∀ m, ∃ y, Valued.v y = 1 ∧ ℓ y = m

def TaylorWilesUnramified : Prop := ∀ (l a : ℕ) [Fact l.Prime] (L : Fld) (P : Ideal Zb) (φ τ : G) (α : Ql l)
  (σ : Rep a (Ol l)), P.IsMaximal → IsRep (Gal L) σ → IsFrob L P φ → Unram L P σ → τ ∈ Ine P ⊓ Gal L →
  PolarisedDeformation.IsTaylorWilesConditionIntegral L P φ α σ τ 1

def TaylorWilesRamified : Prop := ∀ (l a : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (w : Pl L) (P : Ideal Zb)
  (σ : Rep a (Ol l)) (ϖ : (Fv w)ˣ) (n : ℕ) (ψ₁ : Fv w → Ql l) (c : Fin a → Ql l) (φ τ : G) (α : Ql l),
  T.LocalReciprocityProperties → Ov w P → IsRep (Gal L) σ → Unif ϖ → IsTameChar w ψ₁ → (∃ y, Valued.v y = 1 ∧ ψ₁ y ≠ 1) →
  PSg w P σ ϖ (fun i => if i.val + n < a then 1 else ψ₁) c → IsFrob L P φ → rc w P φ⁻¹ = ϖ → α ≠ 0 →
  (∀ i : Fin a, a ≤ i.val + n → ‖c i - α⁻¹‖ < 1) → (∀ i : Fin a, i.val + n < a → ¬ ‖c i - α⁻¹‖ < 1) →
  τ ∈ Ine P ⊓ Gal L → PolarisedDeformation.IsTaylorWilesConditionIntegral L P φ α σ τ (ψ₁ (rc w P τ))

def IrrGen : Prop := ∀ (l a : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep a (kl l)) (σ : Rep a (Ol l)),
  σ ∈ Lifts H ρb → Irr H ρb → Irr H (gen σ)

def GalConj : Prop := ∀ (L : Fld) [NumberField L],
  (∀ (w : Pl L) (P P' : Ideal Zb), Ov w P → Ov w P' → ∃ s ∈ Gal L, P' = s • P) ∧
  ∀ (P : Ideal Zb) (φ φ' : G), P.IsMaximal → IsFrob L P φ → IsFrob L P φ' → φ ∈ Dec P ∧ φ⁻¹ * φ' ∈ Ine P

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

structure Ctx : Type 1 where
  l : ℕ
  [fct : Fact l.Prime]
  a : ℕ
  E : Cf l
  F : Fld
  L : Fld
  [nf : NumberField L]
  T : Finset (Ideal Zb)
  ρb : Rep a (kl l)
  Γ : Type
  [grp : Group Γ]
  U : Subgroup Γ
  Δ : Subgroup Γ
  D : Fac F L T a Γ U
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  κ : Type
  [finiteIndexType : Finite κ]
  τ : κ → Γ → Matrix ι ι (OE E)
  𝒜 : ∀ k, Aut D Δ E (τ k)
  S : κ → Ideal Zb → Rep a (Ol l) → Prop
  res : PolarisedDeformation.Res F L T E ρb
  eig : ∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range
  card : 2 ^ a < Nat.card (rs E).range
  cong : ∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)
  hS : ∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel₂ Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ
  ex : ∃ k x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)
  formsFreeBaseChange₂ : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange
  locBC : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange
  finIdx : TameTaylorWilesSystems.T.FinIdx
  h1 : TameTaylorWilesSystems.T.H1
  h2 : TameTaylorWilesSystems.T.H2
  tw : TameTaylorWilesSystems.T.TaylorWilesLevelResidual
  rc : TameTaylorWilesSystems.T.LocalReciprocityProperties
  hmext : PolarisedDeformation.D.HeckeOperatorsExtend
  splitDense : SplitDense
  lift : Lift
  jointTri : JointTri
  hkS : HkS
  hkC : HkC
  gRloc : GroupRingCompleteLocal
  commonEig : CommonEig
  nilRed : NilRed
  hyp : Hyp
  tameLog : TameLog
  tw0unr : TaylorWilesUnramified
  tw0ram : TaylorWilesRamified
  irrGen : IrrGen
  galConj : GalConj

attribute [instance] Ctx.fct Ctx.nf Ctx.grp Ctx.fin Ctx.deq Ctx.finiteIndexType

namespace Ctx
variable (c : Ctx)

def unif (w : Pl c.L) : (Fv w)ˣ :=
  Units.mk0 (Classical.choose (exists_unif (E := c.L) w)) (by
    intro h; have := Classical.choose_spec (exists_unif (E := c.L) w); rw [h] at this; simp at this; exact WithZero.zero_ne_coe this)

lemma unif_spec (w : Pl c.L) : Unif (c.unif w) := Classical.choose_spec (exists_unif (E := c.L) w)

def J0 : Type := {j : Pl c.L × Ideal Zb × G // Gd c.F c.T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob c.L j.2.1 j.2.2}

def Tw (A : Type) [CommRing A] (w : Pl c.L) : Module.End A (c.Γ → c.ι → A) :=
  hkR (c.D.tr w A c.ι) (Kx w c.a) (Kx w c.a) 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1))

end Ctx
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

lemma S_empty {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
    (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A] (Δ : Subgroup Γ)
    (τ : Γ → Matrix ι ι A) (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → A) :
    D.S Δ τ ∅ b χ = AlgebraicForms₃ Δ U τ := by
  have h1 : D.lev ∅ b = U := by
    ext x; simp [Fac.lev, Subgroup.mem_inf, Subgroup.mem_iInf]
  unfold Fac.S
  rw [h1]
  congr 1
  funext g; simp

lemma forms_map₂ {Γ A A' ι : Type} [Group Γ] [CommRing A] [CommRing A'] [Fintype ι] [DecidableEq ι] (Δ U : Subgroup Γ)
    (τ : Γ → Matrix ι ι A) (φ : A →+* A') (f : Γ → ι → A) (hf : f ∈ AlgebraicForms₃ Δ U τ) :
    pf φ f ∈ AlgebraicForms₃ Δ U fun g => (τ g).map φ := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · ext i; show φ (f (δ * x) i) = φ (f x i); rw [hf.1 δ hδ x]
  · ext i
    have := congr_arg (fun v => φ (v i)) (hf.2 u hu x)
    show _ = φ (f x i)
    rw [← this]
    exact ((RingHom.map_mulVec φ _ _ i).trans rfl).symm

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricReciprocityLemmas
variable {L : Fld} [NumberField L] {w : Pl L} {P : Ideal Zb}

abbrev pt (h : Ov w P) : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2

theorem rc_mem (h : Ov w P) {g : G} (hg : g ∈ (pt h).W) :
    rc w P g = ((weilReciprocityMap (pt h) ⟨g, hg⟩ : (pt h).Kˣ) : Fv w) := by
  simp [rc, h, subgroupExtendByZero₃, hg]

theorem rc_not (h : Ov w P) {g : G} (hg : g ∉ (pt h).W) : rc w P g = 0 := by
  simp [rc, h, subgroupExtendByZero₃, hg]

theorem mem_of_ne (h : Ov w P) {g : G} (hg : rc w P g ≠ 0) : g ∈ (pt h).W := by
  by_contra h'; exact hg (rc_not h h')

theorem val_rc (h : Ov w P) {g : G} (hg : g ∈ (pt h).W) :
    Valued.v (rc w P g) = WithZero.exp (deg L P g) := by
  rw [rc_mem h hg]; exact (WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1.val (pt h) ⟨g, hg⟩

theorem deg_one (h : Ov w P) : deg L P 1 = 0 :=
  ((WeilDeligneTheory.weil.ker (pt h) 1 (one_mem _)).1).2 (one_mem _)

theorem deg_inv (h : Ov w P) {g : G} (hg : g ∈ (pt h).W) : deg L P g⁻¹ = -deg L P g := by
  have e : deg L P (g * g⁻¹) = deg L P g + deg L P g⁻¹ := WeilDeligneTheory.weil.mul (pt h) g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, deg_one h] at e; omega

theorem frob_mem (h : Ov w P) {φ : G} (hφ : IsFrob L P φ) : φ ∈ (pt h).W :=
  Subgroup.subset_closure hφ

theorem rc' : T.LocalReciprocityProperties := by
  intro L _ w P h
  refine ⟨fun g hg => ?_, fun t => ?_, fun g g' hg hg' => ?_, fun φ hφ => ?_⟩
  · have hW : g ∈ (pt h).W := (WeilDeligneTheory.weil.le (pt h)).1 hg
    rw [val_rc h hW, ((WeilDeligneTheory.weil.ker (pt h) g hW).1).2 hg]; rfl
  · obtain ⟨y, hy⟩ := (WeilDeligneTheory.mainCFT ClassFieldsTheory.classFieldTheory_of_reciprocity).1.surj (pt h) t
    have hW : (y : G) ∈ (pt h).W := y.2
    have hr : rc w P y = t := by rw [rc_mem h hW]; simp [hy]
    have hv : Valued.v (t : Fv w) = WithZero.exp (deg L P y) := by rw [← hr]; exact val_rc h hW
    refine ⟨y, (WeilDeligneTheory.weil.le (pt h)).2 hW, hr, fun h1 => ?_, fun hu => ?_⟩
    · have h0 : deg L P y = 0 := by
        rw [h1] at hv; exact (WithZero.exp_eq_one.1 hv.symm)
      exact (((WeilDeligneTheory.weil.ker (pt h) y hW).1).1 h0).1
    · have h0 : deg L P y = -1 := by
        rw [Unif] at hu; rw [hu] at hv; exact (WithZero.exp_injective hv).symm
      refine ((WeilDeligneTheory.weil.ker (pt h) _ (inv_mem hW)).2).1 ?_
      rw [deg_inv h hW, h0]; rfl
  · have hW := mem_of_ne h hg; have hW' := mem_of_ne h hg'
    rw [rc_mem h (mul_mem hW hW'), rc_mem h hW, rc_mem h hW', rc_mem h (inv_mem hW)]
    refine ⟨?_, ?_⟩
    · have := map_mul (weilReciprocityMap (pt h)) ⟨g, hW⟩ ⟨g', hW'⟩; rw [← Units.val_mul, ← this]; rfl
    · have := map_inv (weilReciprocityMap (pt h)) ⟨g, hW⟩; rw [← Units.val_inv_eq_inv_val, ← this]; rfl
  · have hW := frob_mem h hφ
    rw [val_rc h (inv_mem hW), deg_inv h hW, ((WeilDeligneTheory.weil.ker (pt h) φ hW).2).2 hφ]

end ParahoricReciprocityLemmas
theorem T.rc : T.LocalReciprocityProperties := ParahoricReciprocityLemmas.rc'
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open Polynomial IsLocalRing AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace ProductCoeffNorm
variable {l : ℕ} [Fact l.Prime]

theorem norm_sub_le_max_padic (x y : Ql l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem prod_coeff (s : Multiset (Ql l)) (hs : ∀ c ∈ s, ‖c‖ < 1) :
    (∀ k, ‖((s.map fun a => X - C a).prod).coeff k‖ ≤ 1) ∧
    ∀ k < Multiset.card s, ‖((s.map fun a => X - C a).prod).coeff k‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun k => ?_, fun k hk => by simp at hk⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    have ha : ‖a‖ < 1 := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    set q := (t.map fun a => X - C a).prod
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rcases k with _ | k
      · rw [mul_coeff_zero]; simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
          norm_neg, norm_mul]
        exact mul_le_one₀ (h1 0) (norm_nonneg _) ha.le
      · rw [coeff_mul_X_sub_C]
        refine (norm_sub_le_max_padic _ _).trans (max_le (h1 k) ?_)
        rw [norm_mul]; exact mul_le_one₀ (h1 _) (norm_nonneg _) ha.le
    · rcases k with _ | k
      · rw [mul_coeff_zero]; simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg,
          norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h1 0)).trans_lt ha
      · rw [coeff_mul_X_sub_C]
        rw [Multiset.card_cons] at hk
        refine (norm_sub_le_max_padic _ _).trans_lt (max_lt (h2 k (by omega)) ?_)
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans_lt ha
end ProductCoeffNorm

theorem nilRed : NilRed := by
  intro l n _ Y hY
  set p := Y.charpoly
  have hpm : p.Monic := Matrix.charpoly_monic Y
  set pQ := p.map (algebraMap (Ol l) (Ql l))
  have hpQ : (Y.map (algebraMap (Ol l) (Ql l))).charpoly = pQ := Matrix.charpoly_map _ _
  have hQm : pQ.Monic := hpm.map _
  have hdeg : p.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hQdeg : pQ.natDegree = n := by rw [hpm.natDegree_map, hdeg]
  have hprod : (pQ.roots.map fun a => X - C a).prod = pQ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm IsAlgClosed.card_roots_eq_natDegree
  have hr : ∀ c ∈ pQ.roots, ‖c‖ < 1 := fun c hc =>
    hY c (hpQ ▸ (mem_roots hQm.ne_zero).1 hc)
  obtain ⟨-, h2⟩ := ProductCoeffNorm.prod_coeff pQ.roots hr
  rw [hprod, IsAlgClosed.card_roots_eq_natDegree, hQdeg] at h2
  have hres : ∀ k < n, residue (Ol l) (p.coeff k) = 0 := fun k hk =>
    res_zero (by have := h2 k hk; rwa [coeff_map] at this)
  set Yb := Y.map (residue (Ol l))
  have hb : Yb.charpoly = X ^ n := by
    rw [Matrix.charpoly_map]
    have hc : p.coeff n = 1 := by have := hpm.coeff_natDegree; rwa [hdeg] at this
    ext j
    rw [coeff_map, coeff_X_pow]
    rcases lt_trichotomy j n with h | h | h
    · rw [hres j h, if_neg h.ne]
    · rw [if_pos h, h, hc, map_one]
    · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h), map_zero]
  refine ⟨n, ?_⟩
  have := Matrix.aeval_self_charpoly Yb
  rwa [hb, map_pow, aeval_X] at this

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Classical
open Polynomial Finset

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace ElementarySymmetricSeparation
variable {K : Type} [Field K]

theorem esymm_ne {n : ℕ} {γ δ : Multiset K} (hγ : Multiset.card γ = n) (hδ : Multiset.card δ = n)
    (hne : γ ≠ δ) : ∃ i : Fin (n + 1), γ.esymm i ≠ δ.esymm i := by
  by_contra h
  push Not at h
  apply hne
  have hp : (γ.map fun t => X - C t).prod = (δ.map fun t => X - C t).prod := by
    ext k
    by_cases hk : k ≤ n
    · rw [Multiset.prod_X_sub_C_coeff γ (hγ ▸ hk), Multiset.prod_X_sub_C_coeff δ (hδ ▸ hk), hγ, hδ,
        h ⟨n - k, by omega⟩]
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hδ]; omega
      · rw [natDegree_multiset_prod_X_sub_C_eq_card, hγ]; omega
  have := congrArg Polynomial.roots hp
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem card_bad (K0 : Subring K) [Fintype K0] {n : ℕ} (D : Fin (n + 1) → K) (i0 : Fin (n + 1))
    (h : D i0 ≠ 0) :
    (univ.filter fun d : Fin (n + 1) → K0 => ∑ i, (d i : K) * D i = 0).card ≤ Fintype.card K0 ^ n := by
  have hc : (univ : Finset ({i // i ≠ i0} → K0)).card = Fintype.card K0 ^ n := by
    simp [Fintype.card_subtype_compl]
  rw [← hc]
  refine card_le_card_of_injOn (fun d j => d j) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro d hd d' hd' heq
  have hd := (mem_filter.1 hd).2
  have hd' := (mem_filter.1 hd').2
  have hoff : ∀ i, i ≠ i0 → d i = d' i := fun i hi => congrFun heq ⟨i, hi⟩
  funext i
  by_cases hi : i = i0
  · subst hi
    rw [← add_sum_erase _ _ (mem_univ i)] at hd hd'
    have hs : ∑ x ∈ univ.erase i, (d x : K) * D x = ∑ x ∈ univ.erase i, (d' x : K) * D x :=
      sum_congr rfl fun x hx => by rw [hoff x (ne_of_mem_erase hx)]
    rw [hs] at hd
    have : (d i : K) * D i = (d' i : K) * D i := by
      have := hd.trans hd'.symm; exact add_right_cancel this
    exact Subtype.ext (mul_right_cancel₀ h this)
  · exact hoff i hi
end ElementarySymmetricSeparation

theorem hyp : Hyp := by
  intro K _ K0 a n β α hfin hβ hα hca hcnt hq
  letI := Fintype.ofFinite K0
  set rep := Multiset.replicate n α
  set q := Fintype.card K0
  have hqc : Nat.card K0 = q := Nat.card_eq_fintype_card
  let Γ : Finset (Multiset K) := β.powerset.toFinset.filter fun γ => Multiset.card γ = n ∧ γ ≠ rep
  let D : Multiset K → Fin (n + 1) → K := fun γ i => γ.esymm i - rep.esymm i
  have hD : ∀ γ ∈ Γ, ∃ i0, D γ i0 ≠ 0 := fun γ hγ => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hγ
    obtain ⟨i, hi⟩ := ElementarySymmetricSeparation.esymm_ne h1 (Multiset.card_replicate _ _) h2
    exact ⟨i, sub_ne_zero.2 hi⟩
  have hgood : ∃ d : Fin (n + 1) → K0, ∀ γ ∈ Γ, ∑ i, (d i : K) * D γ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (Fin (n + 1) → K0)) ⊆
        Γ.biUnion fun γ => univ.filter fun d : Fin (n + 1) → K0 => ∑ i, (d i : K) * D γ i = 0 :=
      fun d _ => by
        obtain ⟨γ, hγ, h⟩ := hcon d
        exact mem_biUnion.2 ⟨γ, hγ, mem_filter.2 ⟨mem_univ _, h⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ γ ∈ Γ, (univ.filter fun d : Fin (n + 1) → K0 => ∑ i, (d i : K) * D γ i = 0).card ≤
        Γ.card * q ^ n := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun γ hγ => ?_
      obtain ⟨i0, hi0⟩ := hD γ hγ
      exact ElementarySymmetricSeparation.card_bad K0 (D γ) i0 hi0
    have h3 : Γ.card ≤ 2 ^ a := by
      refine (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans ?_)
      rw [Multiset.card_powerset, hca]
    have h4 : (univ : Finset (Fin (n + 1) → K0)).card = q ^ (n + 1) := by
      simp [q]
    have hqpos : 0 < q ^ n := pow_pos (Fintype.card_pos) n
    have : q ^ (n + 1) < q ^ (n + 1) := by
      calc q ^ (n + 1) ≤ Γ.card * q ^ n := h4 ▸ h1.trans h2
        _ ≤ 2 ^ a * q ^ n := Nat.mul_le_mul_right _ h3
        _ < q * q ^ n := Nat.mul_lt_mul_of_pos_right (hqc ▸ hq) hqpos
        _ = q ^ (n + 1) := by ring
    exact lt_irrefl _ this
  obtain ⟨d, hd⟩ := hgood
  refine ⟨fun j => if h : j < n + 1 then (d ⟨j, h⟩ : K) else 0, fun j => ?_, fun γ hγ hcard heq => ?_⟩
  · dsimp only
    split_ifs
    · exact (d _).2
    · exact K0.zero_mem
  · by_contra hne
    have hmem : γ ∈ Γ := mem_filter.2 ⟨Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hγ), hcard, hne⟩
    apply hd γ hmem
    rw [sum_range, sum_range] at heq
    simp only [Fin.is_lt, dif_pos] at heq
    simp only [D, mul_sub, sum_sub_distrib, heq, sub_self]

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open Polynomial IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace EigenspaceProjector

theorem aeval_mulVec {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) {β : K}
    {v : Fin m → K} (hv : A *ᵥ v = β • v) (hv0 : v ≠ 0) (p : K[X]) :
    aeval A p *ᵥ v = p.eval β • v := by
  have hev : Module.End.HasEigenvector (Matrix.toLin' A) β v :=
    ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hv]), hv0⟩
  have h := Module.End.aeval_apply_of_hasEigenvector (p := p) hev
  have h2 : Matrix.toLin' (aeval A p) = aeval (Matrix.toLin' A) p :=
    (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin m) (Fin m) K ≃ₐ[K] _).toAlgHom A p).symm
  rw [← Matrix.toLin'_apply, h2, h]

theorem aeval_comm {K : Type} [Field K] {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) (h : Commute A B)
    (p : K[X]) : Commute (aeval A p) B := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact Algebra.commutes c B
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact ih.mul_left h

theorem eig_root {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) {β : K}
    {v : Fin m → K} (hv : A *ᵥ v = β • v) (hv0 : v ≠ 0) : A.charpoly.IsRoot β := by
  rw [IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
  ext i
  simp [Matrix.sub_mulVec, hv, Matrix.scalar_apply]

theorem proj {K : Type} [Field K] [IsAlgClosed K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (S : K → Prop) : ∃ e : Matrix (Fin m) (Fin m) K, e * e = e ∧ (∀ B, Commute A B → Commute e B) ∧
      ∀ β v, A *ᵥ v = β • v → v ≠ 0 → (S β → e *ᵥ v = v) ∧ (¬ S β → e *ᵥ v = 0) := by
  set χ := A.charpoly
  have hχ0 : χ ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  set R := χ.roots
  set f := ((R.filter S).map fun a => X - C a).prod
  have hfd : f ∣ χ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hχ0 _).2 (Multiset.filter_le _ _)
  obtain ⟨g, hfg⟩ := hfd
  have hfr : f.roots = R.filter S := roots_multiset_prod_X_sub_C _
  have hR : R = f.roots + g.roots := by rw [← roots_mul (hfg ▸ hχ0), ← hfg]
  have hcop : IsCoprime f g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro x
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [coe_aeval_eq_eval] at h1 h2
    have hf0 : f ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
    have hg0 : g ≠ 0 := fun h => hχ0 (by rw [hfg, h, mul_zero])
    have hxf : x ∈ f.roots := (mem_roots hf0).2 h1
    have hxg : x ∈ g.roots := (mem_roots hg0).2 h2
    have hS : S x := (Multiset.mem_filter.1 (hfr ▸ hxf)).2
    have hc := congrArg (Multiset.count x) hR
    rw [Multiset.count_add, hfr, Multiset.count_filter_of_pos hS] at hc
    have := Multiset.count_pos.2 hxg
    omega
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨aeval A (w * g), ?_, fun B hB => aeval_comm A B hB _, fun β v hv hv0 => ?_⟩
  · have : w * g * (w * g) = w * g - (w * u) * χ := by rw [hfg]; linear_combination (w * g) * huw
    have h0 : aeval A (w * u * χ) = 0 := by rw [map_mul, Matrix.aeval_self_charpoly, mul_zero]
    rw [← map_mul, this, map_sub, h0, sub_zero]
  · have hroot : β ∈ R := (mem_roots hχ0).2 (eig_root A hv hv0)
    have he := aeval_mulVec A hv hv0 (w * g)
    have hev := congrArg (eval β) huw
    simp only [eval_add, eval_mul, eval_one] at hev
    refine ⟨fun hS => ?_, fun hS => ?_⟩
    · have hf : f.eval β = 0 := by
        have hf0 : f ≠ 0 := (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
        exact (mem_roots hf0).1 (hfr ▸ Multiset.mem_filter.2 ⟨hroot, hS⟩)
      have h1 : eval β w * eval β g = 1 := by rw [← hev, hf, mul_zero, zero_add]
      rw [he, eval_mul, h1, one_smul]
    · have hg : g.eval β = 0 := by
        have hg0 : g ≠ 0 := fun h => hχ0 (by rw [hfg, h, mul_zero])
        rw [hR] at hroot
        rcases Multiset.mem_add.1 hroot with h | h
        · exact absurd (Multiset.mem_filter.1 (hfr ▸ h)).2 hS
        · exact (mem_roots hg0).1 h
      rw [he, eval_mul, hg, mul_zero, zero_smul]
end EigenspaceProjector

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace FrobeniusCommutatorInInertia

theorem commutator_frobenius_mem_inertia {L : Fld} {P : Ideal Zb} {φ g : G} (hφ : IsFrob L P φ) (hg : g ∈ Dec P) :
    g * φ * g⁻¹ * φ⁻¹ ∈ Ine P := by
  set N := Nat.card (𝓞 L ⧸ P.under (𝓞 L))
  have h1 : ∀ y, (g * φ * g⁻¹) • y - y ^ N ∈ P := fun y => by
    have := (smul_mem_iff_of_Dec hg _).2 (hφ.2 (g⁻¹ • y))
    rwa [smul_sub, smul_pow', smul_inv_smul, ← mul_smul, ← mul_smul] at this
  refine mem_Ine.2 fun x => ?_
  have := P.sub_mem (h1 (φ⁻¹ • x)) (hφ.2 (φ⁻¹ • x))
  rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this

theorem frob_comm {l a : ℕ} [Fact l.Prime] {L : Fld} {P : Ideal Zb} {φ g : G} {σ : Rep a (Ol l)}
    (hσ : IsRep (Gal L) σ) (hφ : IsFrob L P φ) (hU : Unram L P σ) (hg : g ∈ loc L P) :
    Commute (σ φ) (σ g) := by
  have hgD : g ∈ Dec P := (Subgroup.mem_inf.1 hg).1
  have hgL : g ∈ Gal L := (Subgroup.mem_inf.1 hg).2
  have hφL : φ ∈ Gal L := hφ.1
  set k := g * φ * g⁻¹ * φ⁻¹
  have hkL : k ∈ Gal L := mul_mem (mul_mem (mul_mem hgL hφL) (inv_mem hgL)) (inv_mem hφL)
  have hk1 : σ k = 1 := hU k (Subgroup.mem_inf.2 ⟨commutator_frobenius_mem_inertia hφ hgD, hkL⟩)
  have e1 : g * φ = k * φ * g := by simp [k, mul_assoc]
  have h := hσ.1
  have : σ g * σ φ = σ φ * σ g := by
    rw [← h _ hgL _ hφL, e1, h _ (mul_mem hkL hφL) _ hgL, h _ hkL _ hφL, hk1, one_mul]
  exact this.symm
end FrobeniusCommutatorInInertia

theorem tW0unr : TaylorWilesUnramified := by
  intro l a _ L P φ τ α σ _ hσ hφ hU _
  obtain ⟨e, he2, hec, hev⟩ := EigenspaceProjector.proj (gen σ φ).val (fun β => ‖β - α‖ < 1)
  refine ⟨e, fun _ => 1, he2, fun g hg => ?_, fun g hg => ?_, rfl, fun β v hv0 hv => ?_⟩
  · have hc := ((FrobeniusCommutatorInInertia.frob_comm hσ hφ hU hg).map
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)))).units_val
    exact (hec _ hc).eq.symm
  · simp [gen, hU g hg]
  · obtain ⟨h1, h2⟩ := hev β v hv hv0
    refine ⟨fun he => ?_, fun he hS => ?_⟩
    · by_contra hS
      exact hv0 (he.symm.trans (h2 hS))
    · exact hv0 ((h1 hS).symm.trans he)

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical
open AutomorphyLiftingStatement Finset

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace TriangularEigenvalueNorm
variable {l : ℕ} [Fact l.Prime]

theorem tri_eig {K : Type} [Field K] {a : ℕ} {M : Matrix (Fin a) (Fin a) K} (hM : M.BlockTriangular id)
    {w : Fin a → K} (hw : w ≠ 0) {μ : K} (h : M *ᵥ w = μ • w) : ∃ j, w j ≠ 0 ∧ M j j = μ := by
  have hS : (univ.filter fun i => w i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  set j := (univ.filter fun i => w i ≠ 0).max' hS
  have hj : w j ≠ 0 := (mem_filter.1 (max'_mem _ hS)).2
  refine ⟨j, hj, ?_⟩
  have h1 := congrFun h j
  rw [Matrix.mulVec, dotProduct, sum_eq_single j] at h1
  · simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ hj h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have h0 : M j k = 0 := hM hk
      rw [h0, zero_mul]
    · by_contra hc
      have : k ≤ j := le_max' _ k (mem_filter.2 ⟨mem_univ _, right_ne_zero_of_mul hc⟩)
      exact absurd hk (not_lt.2 this)
  · simp

theorem norm_sum_le_of_forall_le_padic {ι : Type} (s : Finset ι) (f : ι → Ql l) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk)))

theorem norm_eig {a : ℕ} (A : Matrix (Fin a) (Fin a) (Ol l)) {μ : Ql l} {v : Fin a → Ql l}
    (hv0 : v ≠ 0) (h : A.map (algebraMap (Ol l) (Ql l)) *ᵥ v = μ • v) : ‖μ‖ ≤ 1 := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv0
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => ‖v j‖) ⟨i0, mem_univ _⟩
  have hp : 0 < ‖v i‖ := (norm_pos_iff.2 hi0).trans_le (hi i0 (mem_univ _))
  have h1 := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h1
  have h2 : ‖μ * v i‖ ≤ ‖v i‖ := by
    rw [← h1]
    refine norm_sum_le_of_forall_le_padic _ _ (norm_nonneg _) fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (mem_padicClosureIntegers_iff_norm_le_one₂.1 (A i k).2) (hi k (mem_univ _)) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le
  rw [norm_mul] at h2
  exact (mul_le_iff_le_one_left hp).1 h2

theorem norm_one_of {x y : Ql l} (hx : ‖x‖ = 1) (h : ‖x - y‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x (-(x - y))
    rw [norm_neg, hx] at this; simpa using this.trans (max_le le_rfl h.le)
  have h2 : 1 ≤ ‖y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y)
    rw [add_sub_cancel, hx] at this
    rcases le_max_iff.1 this with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)
  exact le_antisymm h1 h2

theorem inv_close {x y : Ql l} (hx : ‖x‖ = 1) (hy : y ≠ 0) : ‖x - y‖ < 1 ↔ ‖x⁻¹ - y⁻¹‖ < 1 := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have key : ∀ {x y : Ql l}, ‖x‖ = 1 → y ≠ 0 → ‖x - y‖ < 1 → ‖x⁻¹ - y⁻¹‖ < 1 := by
    intro x y hx hy h
    have hy1 := norm_one_of hx h
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    rw [inv_sub_inv hx0 hy, norm_div, norm_mul, hx, hy1, mul_one, div_one, norm_sub_rev]
    exact h
  refine ⟨key hx hy, fun h => ?_⟩
  have := key (x := x⁻¹) (y := y⁻¹) (by rw [norm_inv, hx, inv_one]) (inv_ne_zero hy) h
  rwa [inv_inv, inv_inv] at this
end TriangularEigenvalueNorm

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
namespace DiagonalIdempotentConj
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

noncomputable def LastBlockProjector (a n : ℕ) : Matrix (Fin a) (Fin a) (Ql l) :=
  Matrix.diagonal fun i => if i.val + n < a then 0 else 1

theorem Ed_square (n : ℕ) : LastBlockProjector (l := l) a n * LastBlockProjector a n = LastBlockProjector a n := by
  rw [LastBlockProjector, Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

theorem conj_eq (X : GL (Fin a) (Ql l)) {M N : Matrix (Fin a) (Fin a) (Ql l)}
    (h : X.val * M * X⁻¹.val = N) : M = X⁻¹.val * N * X.val := by
  rw [← h]; simp [mul_assoc]

theorem conj_lin (X : GL (Fin a) (Ql l)) (E : Matrix (Fin a) (Fin a) (Ql l)) (s : Ql l) :
    X⁻¹.val * (1 - E + s • E) * X.val = 1 - X⁻¹.val * E * X.val + s • (X⁻¹.val * E * X.val) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Units.inv_mul]
end DiagonalIdempotentConj

theorem tW0ram : TaylorWilesRamified := by
  intro l a _ L _ w P σ ϖ n ψ₁ c φ τ α hRc hOv hσ _ _ hy hPS hφ hφϖ hα hlast hfirst _
  obtain ⟨X, hI, hL⟩ := hPS
  have := hOv.1
  set E := DiagonalIdempotentConj.LastBlockProjector (l := l) a n
  set e := X⁻¹.val * E * X.val
  have hgenmul : ∀ x ∈ Gal L, ∀ y ∈ Gal L, gen σ (x * y) = gen σ x * gen σ y := fun x hx y hy => by
    simp [gen, hσ.1 x hx y hy]
  have hcj : ∀ g, (cj X (gen σ) g).val = X.val * (gen σ g).val * X⁻¹.val := fun g => rfl
  have hine : ∀ g ∈ Ine P ⊓ Gal L, (gen σ g).val = 1 - e + ψ₁ (rc w P g) • e := fun g hg => by
    have h2 : X.val * (gen σ g).val * X⁻¹.val = 1 - E + ψ₁ (rc w P g) • E := by
      rw [← hcj, hI g hg]
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i.val + n < a <;> simp [E, DiagonalIdempotentConj.LastBlockProjector, hi]
      · simp [E, DiagonalIdempotentConj.LastBlockProjector, hij]
    rw [DiagonalIdempotentConj.conj_eq X h2, DiagonalIdempotentConj.conj_lin]
  obtain ⟨y, hy1, hy2⟩ := hy
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy1
  obtain ⟨h0, h0loc, h0rc, h0I, -⟩ := (hRc L w P hOv).2.1 (Units.mk0 y hy0)
  have h0I' : h0 ∈ Ine P := h0I (by simpa using hy1)
  have h0L : h0 ∈ Gal L := (Subgroup.mem_inf.1 h0loc).2
  have hc0 : ψ₁ (rc w P h0) ≠ 1 := by rw [h0rc]; simpa using hy2
  have hcomm : ∀ g ∈ loc L P, (gen σ g).val * e = e * (gen σ g).val := fun g hg => by
    by_cases hE : ∀ i : Fin a, i.val + n < a
    · have hE0 : E = 0 := by
        ext i j; simp [E, DiagonalIdempotentConj.LastBlockProjector, Matrix.diagonal_apply, hE i]
      simp [e, hE0]
    push Not at hE
    obtain ⟨i0, hi0⟩ := hE
    have hgD := (Subgroup.mem_inf.1 hg).1
    have hgL := (Subgroup.mem_inf.1 hg).2
    set k := g * h0 * g⁻¹
    have hkI : k ∈ Ine P := mem_Ine.2 fun x => by
      have := (smul_mem_iff_of_Dec hgD _).2 (mem_Ine.1 h0I' (g⁻¹ • x))
      rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at this
    have hkL : k ∈ Gal L := mul_mem (mul_mem hgL h0L) (inv_mem hgL)
    have hk := hine k (Subgroup.mem_inf.2 ⟨hkI, hkL⟩)
    have hh := hine h0 (Subgroup.mem_inf.2 ⟨h0I', h0L⟩)
    have hgk : gen σ k * gen σ g = gen σ g * gen σ h0 := by
      rw [← hgenmul _ hkL _ hgL, ← hgenmul _ hgL _ h0L]; congr 1; simp [k, mul_assoc]
    have hk' : gen σ k = gen σ g * gen σ h0 * (gen σ g)⁻¹ := eq_mul_inv_of_mul_eq hgk
    have htr : Matrix.trace (gen σ k).val = Matrix.trace (gen σ h0).val := by
      rw [hk', Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    have hte : Matrix.trace e = Matrix.trace E := by
      rw [show e = X⁻¹.val * (E * X.val) from mul_assoc _ _ _, Matrix.trace_mul_comm, mul_assoc,
        Units.mul_inv, mul_one]
    have hE0 : Matrix.trace E ≠ 0 := by
      simp only [E, DiagonalIdempotentConj.LastBlockProjector, Matrix.trace_diagonal, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ i0, by omega⟩))
    have htr2 : ∀ s : Ql l, Matrix.trace (1 - e + s • e) =
        Matrix.trace (1 : Matrix (Fin a) (Fin a) (Ql l)) - Matrix.trace e + s * Matrix.trace e :=
      fun s => by rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [hk, hh, htr2, htr2, hte] at htr
    have hcc : ψ₁ (rc w P k) = ψ₁ (rc w P h0) := mul_right_cancel₀ hE0 (by linear_combination htr)
    have hv := congrArg Units.val hgk
    rw [Units.val_mul, Units.val_mul, hk, hh, hcc] at hv
    set c0 := ψ₁ (rc w P h0)
    set Mg := (gen σ g).val
    have h3 : (c0 - 1) • (e * Mg) = (c0 - 1) • (Mg * e) := by
      have h4 : (1 - e + c0 • e) * Mg - Mg = Mg * (1 - e + c0 • e) - Mg := by rw [hv]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at h4
      rw [sub_smul, sub_smul, one_smul, one_smul]
      calc c0 • (e * Mg) - e * Mg = Mg - e * Mg + c0 • (e * Mg) - Mg := by abel
        _ = Mg - Mg * e + c0 • (Mg * e) - Mg := h4
        _ = c0 • (Mg * e) - Mg * e := by abel
    exact (smul_right_injective _ (sub_ne_zero.2 hc0) h3).symm
  have hφD : φ ∈ Dec P := frob_Dec hφ
  have hφloc : φ⁻¹ ∈ loc L P := Subgroup.mem_inf.2 ⟨inv_mem hφD, inv_mem hφ.1⟩
  obtain ⟨htri, hdiag, -⟩ := hL φ⁻¹ hφloc hφϖ
  have hone : σ 1 = 1 := by
    have h := hσ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    exact mul_left_cancel (a := σ 1) (by rw [← h, mul_one])
  have hinvσ : σ φ⁻¹ = (σ φ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hσ.1 _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel, hone])
  have hgeninv : gen σ φ⁻¹ = (gen σ φ)⁻¹ := by simp [gen, hinvσ]
  have he2 : e * e = e := by
    have : X⁻¹.val * E * X.val * (X⁻¹.val * E * X.val) = X⁻¹.val * (E * E) * X.val := by
      simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [this, DiagonalIdempotentConj.Ed_square]
  refine ⟨e, fun g => ψ₁ (rc w P g), he2, hcomm, hine, rfl, fun β v hv0 hv => ?_⟩
  have hβ0 : β ≠ 0 := by
    intro h; apply hv0
    have := congrArg ((gen σ φ)⁻¹.val *ᵥ ·) hv
    simpa [h, Matrix.mulVec_mulVec] using this
  have hv' : (gen σ φ⁻¹).val *ᵥ v = β⁻¹ • v := by
    rw [hgeninv]
    have := congrArg (fun u => β⁻¹ • ((gen σ φ)⁻¹.val *ᵥ u)) hv
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hβ0, one_smul] at this
    exact this.symm
  set wv := X.val *ᵥ v
  have hw0 : wv ≠ 0 := fun h => hv0 (by
    have := congrArg (X⁻¹.val *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, wv] using this)
  have hYw : (cj X (gen σ) φ⁻¹).val *ᵥ wv = β⁻¹ • wv := by
    rw [hcj, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← Matrix.mulVec_mulVec, hv',
      Matrix.mulVec_smul]
  obtain ⟨j, hwj, hYj⟩ := TriangularEigenvalueNorm.tri_eig htri hw0 hYw
  have hcj' : c j = β⁻¹ := (hdiag j).symm.trans hYj
  have hβ1 : ‖β‖ ≤ 1 := TriangularEigenvalueNorm.norm_eig (σ φ).val hv0 hv
  have hβ1' : ‖β⁻¹‖ ≤ 1 := TriangularEigenvalueNorm.norm_eig (σ φ⁻¹).val hv0 hv'
  have hbn : ‖β‖ = 1 := by
    rw [norm_inv] at hβ1'
    exact le_antisymm hβ1 ((inv_le_one₀ (norm_pos_iff.2 hβ0)).1 hβ1')
  have hXe : X.val *ᵥ (e *ᵥ v) = E *ᵥ wv := by
    simp only [e, wv, Matrix.mulVec_mulVec, ← mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hEj : (E *ᵥ wv) j = (if j.val + n < a then 0 else 1) * wv j := by
    simp [E, DiagonalIdempotentConj.LastBlockProjector, Matrix.mulVec_diagonal]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have h1 : E *ᵥ wv = wv := by rw [← hXe, he]
    have hj : a ≤ j.val + n := by
      by_contra hc
      have := congrFun h1 j
      rw [hEj, if_pos (by omega), zero_mul] at this
      exact hwj this.symm
    have := hlast j hj
    rw [hcj'] at this
    exact (TriangularEigenvalueNorm.inv_close hbn hα).2 this
  · have h1 : E *ᵥ wv = 0 := by rw [← hXe, he, Matrix.mulVec_zero]
    have hj : j.val + n < a := by
      by_contra hc
      have := congrFun h1 j
      rw [hEj, if_neg hc, one_mul] at this
      exact hwj this
    have := hfirst j hj
    rw [hcj'] at this
    exact fun h => this ((TriangularEigenvalueNorm.inv_close hbn hα).1 h)

end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

def TaylorWilesStep : Prop := ∀ (a : ℕ) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (Γ : Type) [Group Γ]
  (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
  (τ : Γ → Matrix ι ι K) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (w : Pl L) (n : ℕ) (ϖ : (Fv w)ˣ)
  (β : Multiset K) (α : K) (cc : ℕ → K) (x : K) (J : Type) (O : J → Module.End K (Γ → ι → K)) (t : J → K),
  TameTaylorWilesSystems.T.FinIdx → TameTaylorWilesSystems.T.TaylorWilesLevelResidual → RepOn U τ → (∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g) →
  Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → K) → w ∉ Q → Gd F T w → (∀ w' ∈ Q, Apart F w w') →
  (Ideal.absNorm w.asIdeal : K) = 1 → Unif ϖ → β.card = a → β.count α = n →
  FiniteDimensional K (D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1) →
  (∀ j i, Commute (O j) (O i)) → (∀ j h, Commute (O j) (D.tr w K ι h)) →
  (∀ j, ∀ f ∈ AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ, O j f ∈ AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ) →
  (∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1 ⊓
      ⨅ j', (O j').maxGenEigenspace (t j'),
    ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
      β.esymm j • 1 : Module.End K (Γ → ι → K)) ^ N) m = 0) →
  x = ∑ j ∈ Finset.range (n + 1), cc j * (Multiset.replicate n α).esymm j →
  (∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), cc j * γ.esymm j = x → γ = Multiset.replicate n α) →
  ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    let V : Module.End K (Γ → ι → K) := ∑ j ∈ Finset.range (n + 1),
      cc j • hkR (D.tr w K ι) (Par w (b2 a n)) (Par w (b2 a n)) 1 (diagonalPowerOnSet ϖ (lastIndices a j))
    let L0 := D.S Δ τ Q b 1 ⊓ ⨅ j, (O j).maxGenEigenspace (t j)
    let L1 := D.S Δ τ (insert w Q) (Function.update b w (b2 a n)) 1 ⊓ ⨅ j, (O j).maxGenEigenspace (t j)
    (∀ f ∈ L0, ∀ y ∈ L1, f = ((V - x • 1) ^ N) y → f = 0) ∧
    (∀ y ∈ L1, ((V - x • 1) ^ N) y = 0 → ∀ i ∈ lastIndices a n,
      ((hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {i}) - α • 1) ^ N) y = 0) ∧
    Module.finrank K L0 = Module.finrank K ↥(L1 ⊓ LinearMap.ker ((V - x • 1) ^ N) : Submodule K (Γ → ι → K))

def EigHyp : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)) (𝒜 : Aut D Δ E τ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
  (w : Pl L) (P : Ideal Zb) (φ : G) (ϖ : (Fv w)ˣ) (ϖ' : ∀ w' : Pl L, (Fv w')ˣ) (N : ℕ),
  PolarisedDeformation.Res F L T E ρb → Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) → w ∉ Q → Gd F T w →
  (∀ w' ∈ Q, Apart F w w') → Ov w P → IsFrob L P φ → rc w P φ⁻¹ = ϖ → Unif ϖ → (∀ w', Unif (ϖ' w')) →
  a ≤ l ^ N → l ^ N ∣ Ideal.absNorm w.asIdeal - 1 →
  (∃ x, 𝒜.OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb (𝒜.r x)) →
  let J := {j : Pl L × Ideal Zb × G // Gd F T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob L j.2.1 j.2.2 ∧
    ∀ w' ∈ insert w Q, Apart F j.1 w'}
  let O : J → Module.End (kl l) (Γ → ι → kl l) := fun j =>
    hkR (D.tr j.1.1 (kl l) ι) (Kx j.1.1 a) (Kx j.1.1 a) 1 (diagonalPowerOnSet (ϖ' j.1.1) (firstS a 1))
  let t : J → kl l := fun j => (ρb j.1.2.2⁻¹).val.trace
  ∀ j ≤ a, ∃ M : ℕ, ∀ m ∈ D.S Δ (fun g => (τ g).map (rs E)) (insert w Q) (Function.update b w fun i => i.val) 1 ⊓
      ⨅ j', (O j').maxGenEigenspace (t j'),
    ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
      ((ρb φ⁻¹).val.charpoly.roots).esymm j • 1 : Module.End (kl l) (Γ → ι → kl l)) ^ M) m = 0

end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem forms_trivialCharacter_eq_algebraicForms₂ {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (τ : Γ → Matrix ι ι K) (Δ : Subgroup Γ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) :
    D.S Δ τ Q b 1 = AlgebraicForms₃ Δ (D.lev Q b) τ := by
  have : (fun g => (∏ w ∈ Q, chB w (b w) ((1 : ∀ w : Pl L, Fin a → Fv w → K) w) (D.p w g⁻¹)) • τ g) = τ := by
    funext g; simp [chB]
  rw [Fac.S, this]

theorem s_insert {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {τ : Γ → Matrix ι ι K} (Δ : Subgroup Γ) {Q : Finset (Pl L)} (b : Pl L → Fin a → ℕ) {w : Pl L}
    (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hQ : ∀ w' ∈ Q, Gd F T w') (hwQ : w ∉ Q)
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') (c : Fin a → ℕ) :
    D.S Δ τ (insert w Q) (Function.update b w c) 1 =
      AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ ⊓ Iso (D.tr w K ι) (Par w c) 1 := by
  have ne : ∀ w' ∈ Q, w' ≠ w := fun w' h e => hwQ (e ▸ h)
  have lv : D.lev (insert w Q) (Function.update b w c) ⊓ (D.p w).ker = D.lev Q b ⊓ (D.p w).ker := by
    ext u
    simp only [Subgroup.mem_inf, mem_lev, Finset.forall_mem_insert, Function.update_self,
      MonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨hU, -, h2⟩, h3⟩
      exact ⟨⟨hU, fun w' h => by simpa [Function.update_of_ne (ne w' h)] using h2 w' h⟩, h3⟩
    · rintro ⟨⟨hU, h2⟩, h3⟩
      exact ⟨⟨hU, h3 ▸ one_mem _, fun w' h => by simpa [Function.update_of_ne (ne w' h)] using h2 w' h⟩, h3⟩
  rw [forms_trivialCharacter_eq_algebraicForms₂, algebraicForms_eq_inf_invariants D Δ hw h1 hinv (P := Par w c), lv]
  · intro v hv
    refine (mem_lev D _ _ _).2 ⟨D.iU w hw v (parahoric_le_maximalCompact₂ c hv), ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by simpa [D.pi w hw] using hv, fun w' h => ?_⟩
    rw [D.po w w' hw (hQ w' h) (hap w' h)]; exact one_mem _
  · intro u hu
    simpa using ((mem_lev D _ _ _).1 hu).2 w (Finset.mem_insert_self _ _)

theorem s_base {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {τ : Γ → Matrix ι ι K} (Δ : Subgroup Γ) {Q : Finset (Pl L)} (b : Pl L → Fin a → ℕ) {w : Pl L}
    (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hQ : ∀ w' ∈ Q, Gd F T w')
    (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w') :
    D.S Δ τ Q b 1 = AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ ⊓ Iso (D.tr w K ι) (Kx w a) 1 := by
  rw [forms_trivialCharacter_eq_algebraicForms₂, algebraicForms_eq_inf_invariants D Δ hw h1 hinv (P := Kx w a)]
  · intro v hv
    refine (mem_lev D _ _ _).2 ⟨D.iU w hw v hv, fun w' h => ?_⟩
    rw [D.po w w' hw (hQ w' h) (hap w' h)]; exact one_mem _
  · intro u hu
    exact D.pU w hw u ((mem_lev D _ _ _).1 hu).1

theorem tWstep : TaylorWilesStep := by
  intro a F L _ T Γ _ U Δ D ι _ _ K _ τ Q b w n ϖ β α cc x J O t hF hTW hτ hinv hAdm hwQ hw hap hq hU hcard
    hcount hfd _ hOt _ hEig hx hsep
  have hQ : ∀ w' ∈ Q, Gd F T w' := fun w' h => (hAdm.1 w' h).1
  have sI := fun c => s_insert D Δ b hτ.1 (hinv w hw) hQ hwQ hw hap c
  have sB := s_base D Δ b hτ.1 (hinv w hw) hQ hw hap
  obtain ⟨W, hW⟩ : ∃ W, W = AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ⨅ j, (O j).maxGenEigenspace (t j) := ⟨_, rfl⟩
  simp only [← hW] at sI sB
  simp only [← hG] at hEig hfd
  have hS : ∀ h, ∀ m ∈ W ⊓ G, D.tr w K ι h m ∈ W ⊓ G := by
    rintro h m ⟨h1, h2⟩
    refine ⟨hW ▸ translate_mem_algebraicForms D Δ hw inf_le_right h (hW ▸ h1), ?_⟩
    subst hG
    rw [SetLike.mem_coe, Submodule.mem_iInf] at h2 ⊢
    intro j
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (h2 j)
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
    have cm : Commute (O j - t j • 1) (D.tr w K ι h) :=
      (hOt j h).sub_left ((Commute.one_left _).smul_left _)
    have := LinearMap.congr_fun (cm.pow_left k).eq m
    simp only [Module.End.mul_apply, hk, map_zero] at this
    exact this
  have eI : ∀ c, D.S Δ τ (insert w Q) (Function.update b w c) 1 ⊓ G = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w c) 1 :=
    fun c => by rw [sI c, inf_right_comm]
  have eB : D.S Δ τ Q b 1 ⊓ G = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Kx w a) 1 := by rw [sB, inf_right_comm]
  have hfd' : FiniteDimensional K ↥((W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1 : Submodule K (Γ → ι → K)) :=
    Submodule.finiteDimensional_of_le (S₂ := D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1)
      (by rw [sI]; exact fun m hm => ⟨hm.1.1, hm.2⟩)
  obtain ⟨N₀, h⟩ := tw_sub hTW (D.tr w K ι) (W ⊓ G) hS (fun c c' g => (hF L w a c c' g).1) ϖ β α cc x hq hU
    hcard hcount hfd' (fun j hj => by
      obtain ⟨N, hN⟩ := hEig j hj
      exact ⟨N, fun m hm => hN m (by rw [eI]; exact hm)⟩) hx hsep
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨r1, r2, r3⟩ := h N hN
  subst hG
  intro V L0 L1
  have e0 : L0 = _ := eB
  have e1 : L1 = _ := eI (b2 a n)
  rw [e0, e1]
  exact ⟨r1, r2, r3⟩
end
end TameTaylorWilesSystems.TaylorWilesLevels

end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem tw_inj {K₀ : Type} [Field K₀] [NumberField K₀] {v : HeightOneSpectrum (𝓞 K₀)} {a n : ℕ}
    {k X : Type} [Field k] [AddCommGroup X] [Module k X] (hTW : TameTaylorWilesSystems.T.TaylorWilesLevelResidual)
    (ρ : Representation k (Gv v a) X) (S : Submodule k X) (hS : ∀ h, ∀ m ∈ S, ρ h m ∈ S)
    (fin : ∀ (c c' : Fin a → ℕ) g, Finite (Par v c ⧸ cap (Par v c) (Par v c') g))
    (ϖ : (Fv v)ˣ) (β : Multiset k) (α : k) (c : ℕ → k) (x : k)
    (hq : (Ideal.absNorm v.asIdeal : k) = 1) (hU : Unif ϖ) (hcard : β.card = a) (hcount : β.count α = n)
    (hfd : FiniteDimensional k ↥(S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1 : Submodule k X))
    (hEig : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1, ((∑ s ∈ Finset.univ.powersetCard j,
      hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ s) - β.esymm j • 1 : Module.End k X) ^ N) m = 0)
    (hx : x = ∑ j ∈ Finset.range (n + 1), c j * (Multiset.replicate n α).esymm j)
    (hsep : ∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), c j * γ.esymm j = x →
      γ = Multiset.replicate n α) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ y ∈ S ⊓ Iso ρ (Par v (b2 a n)) 1,
      ((Vop ρ n c ϖ - x • 1) ^ N) y = 0 → hkR ρ (Kx v a) (Par v (b2 a n)) 1 1 y = 0 → y = 0 := by
  have hc : ∀ (c c' : Fin a → ℕ) g (m : S), ((hkR (subRep ρ S hS) (Par v c) (Par v c') 1 g m : S) : X) =
      hkR ρ (Par v c) (Par v c') 1 g m := fun c c' g m => subRep_doubleCoset_hecke hS _ _ _ _ (fin c c' g) m
  have hVc : ∀ m : S, ((Vop (subRep ρ S hS) n c ϖ - x • 1) m : S).1 = (Vop ρ n c ϖ - x • 1) m.1 := by
    intro m
    simp only [Vop, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply,
      Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hc]
  have hfI : FiniteDimensional k (Iso (subRep ρ S hS) (IwahoriSubgroup₃ v a) 1) := by
    refine FiniteDimensional.of_injective (V₂ := ↥(S ⊓ Iso ρ (IwahoriSubgroup₃ v a) 1 : Submodule k X))
      (LinearMap.codRestrict _ (S.subtype ∘ₗ Submodule.subtype _) fun m =>
        ⟨m.1.2, (mem_Iso_sub hS _).1 m.2⟩) ?_
    intro m m' e
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')
  have hfB : FiniteDimensional k (Iso (subRep ρ S hS) (Par v (b2 a n)) 1) :=
    Submodule.finiteDimensional_of_le (iso_mono (iwahori_le_parahoric₅ n))
  obtain ⟨D₀, hD⟩ := hTW K₀ v a n k S (subRep ρ S hS) ϖ β α c
    (fun i => hkR (subRep ρ S hS) (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i})) (Vop (subRep ρ S hS) n c ϖ) x
    hq hU hcard hcount hfI (fun _ => rfl) (fun j hj => by
      obtain ⟨N, hN⟩ := hEig j hj
      refine ⟨N, fun m hm => Subtype.ext ?_⟩
      rw [pow_coe _ (∑ s ∈ Finset.univ.powersetCard j, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ s) -
        β.esymm j • 1 : Module.End k X) (fun m => by
          simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            Module.End.one_apply, Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum,
            Submodule.coe_smul, hc]) N m]
      exact hN _ ⟨m.2, (mem_Iso_sub hS _).1 hm⟩) rfl hx hsep
  have hVB : ∀ y ∈ Iso (subRep ρ S hS) (Par v (b2 a n)) 1,
      (Vop (subRep ρ S hS) n c ϖ - x • 1) y ∈ Iso (subRep ρ S hS) (Par v (b2 a n)) 1 := by
    intro y hy
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hy)
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have := fin (b2 a n) (b2 a n) (diagonalPowerOnSet ϖ (lastIndices a j))
    exact doubleCoset_hecke_mem_isotypic _ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hy
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (LinearMap.eventually_isCompl_ker_pow_range_pow ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB))
  refine ⟨max D₀ N₁, fun N hN y₀ hy₀ e eT => ?_⟩
  have h0 := hD N (le_trans (le_max_left _ _) hN)
  have hC := hN₁ N (le_trans (le_max_right _ _) hN)
  obtain ⟨hy1, hy2⟩ := hy₀
  have hy : (⟨y₀, hy1⟩ : S) ∈ Iso (subRep ρ S hS) (Par v (b2 a n)) 1 := (mem_Iso_sub hS _).2 hy2
  have e' : ((Vop (subRep ρ S hS) n c ϖ - x • 1) ^ N) (⟨y₀, hy1⟩ : S) = 0 :=
    Subtype.ext ((pow_coe _ _ hVc N _).trans e)
  obtain ⟨⟨y', hy', e1⟩, -⟩ := h0.2 _ hy e'
  have eT' : hkR (subRep ρ S hS) (Kx v a) (Par v (b2 a n)) 1 1 (⟨y₀, hy1⟩ : S) = 0 :=
    Subtype.ext ((subRep_doubleCoset_hecke hS _ _ _ _ (fin _ _ 1) _).trans eT)
  rw [eT', zero_sub] at e1
  have e2 : ((Vop (subRep ρ S hS) n c ϖ - x • 1) ^ N)
      (((Vop (subRep ρ S hS) n c ϖ - x • 1) ^ N) y') = 0 := by
    rw [← e1, map_neg, e', neg_zero]
  have ez := pow_coe ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB)
    (Vop (subRep ρ S hS) n c ϖ - x • 1) (fun _ => rfl) N ⟨y', hy'⟩
  have ez2 := pow_coe ((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB)
    (Vop (subRep ρ S hS) n c ϖ - x • 1) (fun _ => rfl) N
    ((((Vop (subRep ρ S hS) n c ϖ - x • 1).restrict hVB) ^ N) ⟨y', hy'⟩)
  have hz := Submodule.disjoint_def.1 hC.disjoint _ (LinearMap.mem_ker.2 (Subtype.ext (by
    rw [ez2, ez]; exact e2))) ⟨⟨y', hy'⟩, rfl⟩
  rw [← ez, hz] at e1
  have := congrArg Subtype.val e1
  simpa using this
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem gen_pow {K X : Type} [Field K] [AddCommGroup X] [Module K X] (B : Submodule K X)
    [FiniteDimensional K B] (V : Module.End K X) (x : K) (hV : ∀ y ∈ B, (V - x • 1) y ∈ B)
    (N : ℕ) (hN : Module.finrank K B ≤ N) {y : X} (hy : y ∈ B) (hg : y ∈ V.maxGenEigenspace x) :
    ((V - x • 1) ^ N) y = 0 := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hg
  have e : ∀ (N : ℕ) (m : B), (((((V - x • 1).restrict hV) ^ N) m : B) : X) = ((V - x • 1) ^ N) m :=
    fun N m => pow_coe _ _ (fun _ => rfl) N m
  have h0 : ⟨y, hy⟩ ∈ LinearMap.ker (((V - x • 1).restrict hV) ^ k) :=
    LinearMap.mem_ker.2 (Subtype.ext ((e k _).trans hk))
  have h1 := LinearMap.mem_ker.1 (Module.End.ker_pow_le_ker_pow_finrank _ k h0)
  have h2 : ((V - x • 1) ^ Module.finrank K B) y = 0 := (e _ ⟨y, hy⟩).symm.trans (congrArg Subtype.val h1)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm, pow_add, Module.End.mul_apply, h2, map_zero]

theorem step_bij {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {τ : Γ → Matrix ι ι K} {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {w : Pl L} {n : ℕ} {ϖ : (Fv w)ˣ}
    {β : Multiset K} {α : K} {cc : ℕ → K} {x : K} (G : Submodule K (Γ → ι → K))
    (hF : TameTaylorWilesSystems.T.FinIdx) (hTW : TameTaylorWilesSystems.T.TaylorWilesLevelResidual) (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g)
    (hQ : ∀ w' ∈ Q, Gd F T w') (hwQ : w ∉ Q) (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w')
    (hbw : Par w (b w) = Par w (b2 a n))
    (hq : (Ideal.absNorm w.asIdeal : K) = 1) (hU : Unif ϖ) (hcard : β.card = a) (hcount : β.count α = n)
    (hfd : FiniteDimensional K (D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1))
    (hG : ∀ h, ∀ m ∈ G, D.tr w K ι h m ∈ G)
    (hEig : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1 ⊓ G,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
        β.esymm j • 1 : Module.End K (Γ → ι → K)) ^ N) m = 0)
    (hx : x = ∑ j ∈ Finset.range (n + 1), cc j * (Multiset.replicate n α).esymm j)
    (hsep : ∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), cc j * γ.esymm j = x →
      γ = Multiset.replicate n α) :
    Set.BijOn (hkR (D.tr w K ι) (Kx w a) (Par w (b w)) 1 1)
      (D.S Δ τ (insert w Q) b 1 ⊓ G ⊓ (Vop (D.tr w K ι) n cc ϖ).maxGenEigenspace x : Submodule K (Γ → ι → K))
      (D.S Δ τ Q b 1 ⊓ G : Submodule K (Γ → ι → K)) := by
  rw [hbw]
  have sI := fun c => s_insert D Δ b h1 hinv hQ hwQ hw hap c
  have sB := s_base D Δ b h1 hinv hQ hw hap
  obtain ⟨W, hW⟩ : ∃ W, W = AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ := ⟨_, rfl⟩
  simp only [← hW] at sI sB
  have hS : ∀ h, ∀ m ∈ W ⊓ G, D.tr w K ι h m ∈ W ⊓ G := by
    rintro h m ⟨h1, h2⟩
    exact ⟨hW ▸ translate_mem_algebraicForms D Δ hw inf_le_right h (hW ▸ h1), hG h m h2⟩
  have eI : ∀ c, D.S Δ τ (insert w Q) (Function.update b w c) 1 ⊓ G =
      (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w c) 1 := fun c => by rw [sI c, inf_right_comm]
  have eB : D.S Δ τ Q b 1 ⊓ G = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Kx w a) 1 := by rw [sB, inf_right_comm]
  have eP : D.S Δ τ (insert w Q) b 1 ⊓ G = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w (b2 a n)) 1 := by
    have := eI (b w)
    rwa [Function.update_eq_self, hbw] at this
  have hfd' : FiniteDimensional K ↥((W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1 : Submodule K (Γ → ι → K)) :=
    Submodule.finiteDimensional_of_le (S₂ := D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1)
      (by rw [sI]; exact fun m hm => ⟨hm.1.1, hm.2⟩)
  have fin := fun c c' g => (hF L w a c c' g).1
  have hE' : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ (W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
        β.esymm j • 1 : Module.End K (Γ → ι → K)) ^ N) m = 0 := fun j hj => by
    obtain ⟨N, hN⟩ := hEig j hj
    exact ⟨N, fun m hm => hN m (by rw [eI]; exact hm)⟩
  obtain ⟨N₁, h⟩ := tw_sub hTW (D.tr w K ι) (W ⊓ G) hS fin ϖ β α cc x hq hU hcard hcount hfd' hE' hx hsep
  obtain ⟨N₂, hI⟩ := tw_inj hTW (D.tr w K ι) (W ⊓ G) hS fin ϖ β α cc x hq hU hcard hcount hfd' hE' hx hsep
  rw [eP, eB]
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w (b2 a n)) 1 := ⟨_, rfl⟩
  obtain ⟨As, hAs⟩ : ∃ As, As = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Kx w a) 1 := ⟨_, rfl⟩
  simp only [← hBs, ← hAs] at h hI ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = Vop (D.tr w K ι) n cc ϖ := ⟨_, rfl⟩
  simp only [← hV] at h hI ⊢
  have fB : FiniteDimensional K Bs := Submodule.finiteDimensional_of_le (S₂ := (W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1)
    (by rw [hBs]; exact fun m hm => ⟨hm.1, iso_mono (iwahori_le_parahoric₅ n) hm.2⟩)
  have fA : FiniteDimensional K As := Submodule.finiteDimensional_of_le (S₂ := Bs)
    (by rw [hBs, hAs]; exact fun m hm => ⟨hm.1, iso_mono (parahoric_le_maximalCompact₂ _) hm.2⟩)
  have hVB : ∀ y ∈ Bs, (V - x • 1) y ∈ Bs := by
    intro y hy
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hy)
    rw [hV]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have := fin (b2 a n) (b2 a n) (diagonalPowerOnSet ϖ (lastIndices a j))
    rw [hBs] at hy ⊢
    exact ⟨doubleCoset_hecke_mem_of_stable _ _ hS _ _ _ _ hy.1, doubleCoset_hecke_mem_isotypic _ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hy.2⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max (max N₁ N₂) (Module.finrank K Bs) := ⟨_, rfl⟩
  have n1 : N₁ ≤ N := by omega
  have n2 : N₂ ≤ N := by omega
  have n3 : Module.finrank K Bs ≤ N := by omega
  obtain ⟨-, -, r3⟩ := h N n1
  have hinj := hI N n2
  have hMem : ∀ y, y ∈ Bs ⊓ V.maxGenEigenspace x ↔ y ∈ Bs ⊓ LinearMap.ker ((V - x • 1) ^ N) := fun y =>
    ⟨fun hy => ⟨hy.1, LinearMap.mem_ker.2 (gen_pow Bs V x hVB N n3 hy.1 hy.2)⟩, fun hy =>
      ⟨hy.1, (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨N, LinearMap.mem_ker.1 hy.2⟩⟩⟩
  obtain ⟨Tr, hTr⟩ : ∃ Tr, Tr = hkR (D.tr w K ι) (Kx w a) (Par w (b2 a n)) 1 1 := ⟨_, rfl⟩
  simp only [← hTr] at hinj ⊢
  have hmap : ∀ y ∈ Bs, Tr y ∈ As := by
    intro y hy
    rw [hBs] at hy
    rw [hAs, hTr]
    have := fin (fun _ => 0) (b2 a n) 1
    exact ⟨doubleCoset_hecke_mem_of_stable _ _ hS _ _ _ _ hy.1, hecke_trace_mem_invariants (fin _ _ 1) hy.2⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Bs ⊓ LinearMap.ker ((V - x • 1) ^ N) := ⟨_, rfl⟩
  simp only [← hM] at hMem
  have r3' : Module.finrank K As = Module.finrank K M := by
    subst hM hAs hBs hV
    exact r3
  have hMB : ∀ y ∈ M, y ∈ Bs := fun y hy => (hM ▸ hy : y ∈ Bs ⊓ _).1
  have fM : FiniteDimensional K M := Submodule.finiteDimensional_of_le (S₂ := Bs) hMB
  let g : M →ₗ[K] As := LinearMap.codRestrict As (Tr.domRestrict M) fun y => hmap _ (hMB _ y.2)
  have gi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ e
    have hy' := hy
    rw [hM] at hy'
    exact Subtype.ext (hinj y hy'.1 hy'.2 (congrArg Subtype.val e))
  have gs : Function.Surjective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank r3'.symm).1 gi
  refine ⟨fun y hy => hmap y (hMB _ ((hMem y).1 hy)), fun y hy y' hy' e => ?_, fun m hm => ?_⟩
  · have := @gi ⟨y, (hMem y).1 hy⟩ ⟨y', (hMem y').1 hy'⟩ (Subtype.ext e)
    exact congrArg Subtype.val this
  · obtain ⟨y, hy⟩ := gs ⟨m, hm⟩
    exact ⟨y.1, (hMem _).2 y.2, congrArg Subtype.val hy⟩
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain

namespace TameTaylorWilesSystems.ResidueUnitGenerator₂
variable {L : Fld} [NumberField L]

theorem nlt (w : Pl L) (x : Fv w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem gen (w : Pl L) : ∃ ζ : Fv w, Valued.v ζ = 1 ∧ ∀ t : Fv w, Valued.v t = 1 → ∃ m : ℕ, Valued.v (t - ζ ^ m) < 1 := by
  have hf := LocalHarmonicAnalysis.JacquetGenericSupport.res_fin (F := L) w
  have : Finite (IsLocalRing.ResidueField (LocalHarmonicAnalysis.JacquetGenericSupport.O w))ˣ := inferInstance
  have : IsCyclic (IsLocalRing.ResidueField (LocalHarmonicAnalysis.JacquetGenericSupport.O w))ˣ := isCyclic_of_subgroup_isDomain (Units.coeHom _) (fun a b h => Units.ext h)
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (IsLocalRing.ResidueField (LocalHarmonicAnalysis.JacquetGenericSupport.O w))ˣ)
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (g : IsLocalRing.ResidueField (LocalHarmonicAnalysis.JacquetGenericSupport.O w))
  have hmem : ∀ x : Fv w, x ∈ LocalHarmonicAnalysis.JacquetGenericSupport.O w ↔ Valued.v x ≤ 1 := fun x => HeightOneSpectrum.mem_adicCompletionIntegers _ _ _
  refine ⟨(y : Fv w), ?_, fun t ht => ?_⟩
  · refine le_antisymm ((hmem _).1 y.2) (not_lt.1 fun h => ?_)
    have : IsLocalRing.residue (LocalHarmonicAnalysis.JacquetGenericSupport.O w) y = 0 := (LocalHarmonicAnalysis.JacquetGenericSupport.res_zero w y).2 ((nlt w _).2 h)
    rw [hy] at this; exact g.ne_zero this
  · let tO : LocalHarmonicAnalysis.JacquetGenericSupport.O w := ⟨t, (hmem t).2 ht.le⟩
    have h0 : IsLocalRing.residue (LocalHarmonicAnalysis.JacquetGenericSupport.O w) tO ≠ 0 := fun h => by
      have := (nlt w _).1 ((LocalHarmonicAnalysis.JacquetGenericSupport.res_zero w tO).1 h); rw [ht] at this; exact lt_irrefl _ this
    obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg (Units.mk0 _ h0))
    refine ⟨m, ?_⟩
    have : IsLocalRing.residue (LocalHarmonicAnalysis.JacquetGenericSupport.O w) (tO - y ^ m) = 0 := by
      rw [map_sub, map_pow, hy, sub_eq_zero]
      have := congrArg Units.val hm
      rw [Units.val_pow_eq_pow_val, Units.val_mk0] at this
      exact this.symm
    have e : ((tO - y ^ m : LocalHarmonicAnalysis.JacquetGenericSupport.O w) : Fv w) = t - (y : Fv w) ^ m := by
      rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
    have := (nlt w _).1 ((LocalHarmonicAnalysis.JacquetGenericSupport.res_zero w _).1 this)
    rwa [e] at this
end TameTaylorWilesSystems.ResidueUnitGenerator₂
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory

namespace TameTaylorWilesSystems.TameInertiaGenerator
variable {L : Fld} [NumberField L] {w : Pl L} {P : Ideal Zb}

theorem tame_pow {A : Type} [CommRing A] {χ : Fv w → A} (hχ : IsTameChar w χ) {ζ : Fv w} (hζ : Valued.v ζ = 1) :
    ∀ m : ℕ, χ (ζ ^ m) = χ ζ ^ m
  | 0 => by simpa using hχ.1
  | m + 1 => by rw [pow_succ, hχ.2.1 _ _ (by rw [map_pow, hζ, one_pow]) hζ, tame_pow hχ hζ m, pow_succ]

theorem tame {A : Type} [CommRing A] {χ : Fv w → A} (hχ : IsTameChar w χ) {ζ t : Fv w} (hζ : Valued.v ζ = 1)
    (ht : Valued.v t = 1) {m : ℕ} (hm : Valued.v (t - ζ ^ m) < 1) : χ t = χ ζ ^ m := by
  have hz : ζ ^ m ≠ 0 := pow_ne_zero _ (fun h => by rw [h, map_zero] at hζ; exact zero_ne_one hζ)
  have hvz : Valued.v (ζ ^ m) = 1 := by rw [map_pow, hζ, one_pow]
  have hs : Valued.v (t * (ζ ^ m)⁻¹ - 1) < 1 := by
    rw [show t * (ζ ^ m)⁻¹ - 1 = (t - ζ ^ m) * (ζ ^ m)⁻¹ by field_simp, map_mul, map_inv₀, hvz, inv_one, mul_one]
    exact hm
  have hvs : Valued.v (t * (ζ ^ m)⁻¹) = 1 := by rw [map_mul, map_inv₀, hvz, inv_one, mul_one, ht]
  have e : t = t * (ζ ^ m)⁻¹ * ζ ^ m := by field_simp
  rw [e, hχ.2.1 _ _ hvs hvz, hχ.2.2 _ hs, one_mul, tame_pow hχ hζ]

theorem small {ζ t : Fv w} (hζ : Valued.v ζ = 1) {m : ℕ} (hm : Valued.v (t - ζ ^ m) < 1) :
    Valued.v (t * (ζ ^ m)⁻¹ - 1) < 1 := by
  have hz : ζ ^ m ≠ 0 := pow_ne_zero _ (fun h => by rw [h, map_zero] at hζ; exact zero_ne_one hζ)
  have hvz : Valued.v (ζ ^ m) = 1 := by rw [map_pow, hζ, one_pow]
  rw [show t * (ζ ^ m)⁻¹ - 1 = (t - ζ ^ m) * (ζ ^ m)⁻¹ by field_simp, map_mul, map_inv₀, hvz, inv_one, mul_one]
  exact hm

variable (hOv : Ov w P)
include hOv

theorem rc_ne {g : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) : rc w P g ≠ 0 := by
  rw [ParahoricReciprocityLemmas.rc_mem hOv hg]; exact Units.ne_zero _

theorem rc_mul {g h : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) (hh : h ∈ (ParahoricReciprocityLemmas.pt hOv).W) :
    rc w P (g * h) = rc w P g * rc w P h :=
  ((T.rc L w P hOv).2.2.1 g h (rc_ne hOv hg) (rc_ne hOv hh)).1

theorem rc_inv {g : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) : rc w P g⁻¹ = (rc w P g)⁻¹ :=
  ((T.rc L w P hOv).2.2.1 g g (rc_ne hOv hg) (rc_ne hOv hg)).2

theorem rc_pow {g : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) : ∀ n : ℕ, rc w P (g ^ n) = rc w P g ^ n
  | 0 => by
    have := rc_mul hOv hg (inv_mem hg); rw [mul_inv_cancel, rc_inv hOv hg, mul_inv_cancel₀ (rc_ne hOv hg)] at this
    simpa using this
  | n + 1 => by rw [pow_succ, rc_mul hOv (pow_mem hg n) hg, rc_pow hg n, pow_succ]

theorem mem_I {g : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) (h1 : Valued.v (rc w P g) = 1) : g ∈ Ine P ⊓ Gal L := by
  rw [ParahoricReciprocityLemmas.val_rc hOv hg] at h1
  exact ((WeilDeligneTheory.weil.ker (ParahoricReciprocityLemmas.pt hOv) g hg).1).1 (WithZero.exp_eq_one.1 h1)

theorem I_W {g : G} (hg : g ∈ Ine P ⊓ Gal L) : g ∈ (ParahoricReciprocityLemmas.pt hOv).W := (WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt hOv)).1 hg
theorem W_loc {g : G} (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W) : g ∈ AutomorphyLiftingStatement.loc L P := (WeilDeligneTheory.weil.le (ParahoricReciprocityLemmas.pt hOv)).2 hg
end TameTaylorWilesSystems.TameInertiaGenerator
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory

namespace TameTaylorWilesSystems.TameInertiaGenerator
variable {l a : ℕ} [Fact l.Prime] {r : Rep a (Ol l)} {H : Subgroup G}

theorem gen_mul (hR : IsHom H r) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    ((gen r (g * h) : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) = (gen r g : Matrix (Fin a) (Fin a) (Ql l)) * (gen r h : Matrix (Fin a) (Fin a) (Ql l)) := by
  rw [← Units.val_mul]; congr 1; simp only [gen, hR g hg h hh, map_mul]

theorem gen_one (hR : IsHom H r) : gen r 1 = 1 := by
  have e := hR 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  have : r 1 = 1 := by
    have := congrArg (fun x => (r 1)⁻¹ * x) e; simpa using this.symm
  simp [gen, this]

theorem gen_pow (hR : IsHom H r) {g : G} (hg : g ∈ H) :
    ∀ n : ℕ, ((gen r (g ^ n) : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) = (gen r g : Matrix (Fin a) (Fin a) (Ql l)) ^ n
  | 0 => by simp [gen_one hR]
  | n + 1 => by rw [pow_succ, gen_mul hR (pow_mem hg n) hg, gen_pow hR hg n, pow_succ]

theorem gen_fin {g : G} {e : ℕ} (h : r g ^ e = 1) : (gen r g : Matrix (Fin a) (Fin a) (Ql l)) ^ e = 1 := by
  rw [← Units.val_pow_eq_pow_val]
  have : gen r g ^ e = 1 := by simp [gen, ← map_pow, h]
  rw [this, Units.val_one]
end TameTaylorWilesSystems.TameInertiaGenerator

namespace TameTaylorWilesSystems.T
open TameInertiaGenerator PowerSumTriangular in
theorem principalSeriesOfTraces_holds : T.PrincipalSeriesOfTraces := by
  intro l a _ L _ w P r ϖ ξ χ hOv hRep hU hT hξ ⟨e, he, hfin⟩ htr
  have hR := hRep.1
  have trW : ∀ g (hg : g ∈ (ParahoricReciprocityLemmas.pt hOv).W), ((gen r g : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)).trace =
      ∑ i, ((ξ i (Units.mk0 _ (rc_ne hOv hg)) : (Ql l)ˣ) : Ql l) := fun g hg =>
    htr g (W_loc hOv hg) _ rfl
  have K1 : ∀ h ∈ Ine P ⊓ Gal L, (∀ i, χ i (TameTaylorWilesSystems.rc w P h) = 1) →
      ((gen r h : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) = 1 := by
    intro h hh hχ
    have hW := I_W hOv hh
    refine one_of he (gen_fin (hfin h hh)) fun n => ?_
    have hn : h ^ n ∈ (ParahoricReciprocityLemmas.pt hOv).W := pow_mem hW n
    rw [← gen_pow hR (W_loc hOv hW), trW _ hn]
    have hv : Valued.v (TameTaylorWilesSystems.rc w P h) = 1 := (T.rc L w P hOv).1 h hh
    have e1 : Units.mk0 _ (rc_ne hOv hn) = Units.mk0 _ (rc_ne hOv hW) ^ n := Units.ext (by
      rw [Units.val_mk0, Units.val_pow_eq_pow_val, Units.val_mk0]; exact rc_pow hOv hW n)
    have : ∀ i, ((ξ i (Units.mk0 _ (rc_ne hOv hn))) : Ql l) = 1 := fun i => by
      have e2 := hξ i (Units.mk0 _ (rc_ne hOv hW)) (by rw [Units.val_mk0]; exact hv)
      rw [Units.val_mk0, hχ i] at e2
      rw [e1, map_pow, Units.val_pow_eq_pow_val, e2, one_pow]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hI : ∀ i, χ i 1 = 1 := fun i => (hT i).1
  obtain ⟨ζ, hζ1, hζ⟩ := ResidueUnitGenerator₂.gen w
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
  obtain ⟨h0, h0loc, h0rc, h0I, -⟩ := (T.rc L w P hOv).2.1 (Units.mk0 ζ hζ0)
  rw [Units.val_mk0] at h0rc
  have h0I' : h0 ∈ Ine P ⊓ Gal L := ⟨h0I (by rw [Units.val_mk0]; exact hζ1), (Subgroup.mem_inf.1 h0loc).2⟩
  have h0W := I_W hOv h0I'
  obtain ⟨Φ, -, Φrc, -, -⟩ := (T.rc L w P hOv).2.1 ϖ
  have ΦW : Φ ∈ (ParahoricReciprocityLemmas.pt hOv).W := ParahoricReciprocityLemmas.mem_of_ne hOv (by rw [Φrc]; exact Units.ne_zero ϖ)
  have hloc : ∀ {g}, g ∈ (ParahoricReciprocityLemmas.pt hOv).W → g ∈ AutomorphyLiftingStatement.loc L P := fun hg => W_loc hOv hg
  have K2 : ∀ h ∈ Ine P ⊓ Gal L, ∃ m : ℕ, ((gen r h : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) =
      ((gen r h0 : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) ^ m ∧ ∀ i, χ i (TameTaylorWilesSystems.rc w P h) = χ i ζ ^ m := by
    intro h hh
    have hv : Valued.v (TameTaylorWilesSystems.rc w P h) = 1 := (T.rc L w P hOv).1 h hh
    obtain ⟨m, hm⟩ := hζ _ hv
    have hI' : h * (h0 ^ m)⁻¹ ∈ Ine P ⊓ Gal L := mul_mem hh (inv_mem (pow_mem h0I' m))
    have hrc : TameTaylorWilesSystems.rc w P (h * (h0 ^ m)⁻¹) = TameTaylorWilesSystems.rc w P h * (ζ ^ m)⁻¹ := by
      rw [rc_mul hOv (I_W hOv hh) (inv_mem (pow_mem h0W m)), rc_inv hOv (pow_mem h0W m), rc_pow hOv h0W, h0rc]
    have e1 := K1 _ hI' fun i => by rw [hrc]; exact (hT i).2.2 _ (small hζ1 hm)
    refine ⟨m, ?_, fun i => tame (hT i) hζ1 hv hm⟩
    have e2 : h = h * (h0 ^ m)⁻¹ * h0 ^ m := by group
    rw [e2, gen_mul hR (hloc (I_W hOv hI')) (hloc (pow_mem h0W m)), e1, Matrix.one_mul,
      gen_pow hR (hloc h0W)]
  have K0 : ∀ k ∈ (ParahoricReciprocityLemmas.pt hOv).W, TameTaylorWilesSystems.rc w P k = 1 →
      ((gen r k : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) = 1 := fun k hk h1 =>
    K1 k (mem_I hOv hk (by rw [h1, map_one])) fun i => by rw [h1]; exact hI i
  have hϖ0 : (ϖ : Fv w) ≠ 0 := Units.ne_zero ϖ
  have KF : ∀ g ∈ AutomorphyLiftingStatement.loc L P, TameTaylorWilesSystems.rc w P g = ϖ → ((gen r g : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) =
      ((gen r Φ : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) := by
    intro g _ hg
    have gW : g ∈ (ParahoricReciprocityLemmas.pt hOv).W := ParahoricReciprocityLemmas.mem_of_ne hOv (by rw [hg]; exact hϖ0)
    have kW : Φ⁻¹ * g ∈ (ParahoricReciprocityLemmas.pt hOv).W := mul_mem (inv_mem ΦW) gW
    have e1 := K0 _ kW (by rw [rc_mul hOv (inv_mem ΦW) gW, rc_inv hOv ΦW, Φrc, hg, inv_mul_cancel₀ hϖ0])
    have e2 : g = Φ * (Φ⁻¹ * g) := by group
    rw [e2, gen_mul hR (hloc ΦW) (hloc kW), e1, Matrix.mul_one]
  have hAB : ((gen r h0 : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) * (gen r Φ : GL (Fin a) (Ql l)) =
      (gen r Φ : GL (Fin a) (Ql l)) * ((gen r h0 : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) := by
    have kW : (Φ * h0)⁻¹ * (h0 * Φ) ∈ (ParahoricReciprocityLemmas.pt hOv).W := mul_mem (inv_mem (mul_mem ΦW h0W)) (mul_mem h0W ΦW)
    have e1 := K0 _ kW (by
      rw [rc_mul hOv (inv_mem (mul_mem ΦW h0W)) (mul_mem h0W ΦW), rc_inv hOv (mul_mem ΦW h0W),
        rc_mul hOv ΦW h0W, rc_mul hOv h0W ΦW, Φrc, h0rc, mul_comm ζ, inv_mul_cancel₀ (mul_ne_zero hϖ0 hζ0)])
    have e2 : h0 * Φ = Φ * h0 * ((Φ * h0)⁻¹ * (h0 * Φ)) := by group
    rw [← gen_mul hR (hloc h0W) (hloc ΦW), ← gen_mul hR (hloc ΦW) (hloc h0W), e2,
      gen_mul hR (hloc (mul_mem ΦW h0W)) (hloc kW), e1, Matrix.mul_one]
  have htr' : ∀ n m : ℕ, (((gen r Φ : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) ^ n *
      ((gen r h0 : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) ^ m).trace =
      ∑ i, ((ξ i ϖ : (Ql l)ˣ) : Ql l) ^ n * χ i ζ ^ m := by
    intro n m
    have gW : Φ ^ n * h0 ^ m ∈ (ParahoricReciprocityLemmas.pt hOv).W := mul_mem (pow_mem ΦW n) (pow_mem h0W m)
    rw [← gen_pow hR (hloc ΦW), ← gen_pow hR (hloc h0W), ← gen_mul hR (hloc (pow_mem ΦW n)) (hloc (pow_mem h0W m)),
      trW _ gW]
    have e1 : Units.mk0 _ (rc_ne hOv gW) = ϖ ^ n * Units.mk0 ζ hζ0 ^ m := Units.ext (by
      rw [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0,
        rc_mul hOv (pow_mem ΦW n) (pow_mem h0W m), rc_pow hOv ΦW, rc_pow hOv h0W, Φrc, h0rc])
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 := hξ i (Units.mk0 ζ hζ0) (by rw [Units.val_mk0]; exact hζ1)
    rw [Units.val_mk0] at e2
    rw [e1, map_mul, map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, e2]
  obtain ⟨X, h1, h2, h3, h4⟩ := la _ _ (fun i => χ i ζ) (fun i => ((ξ i ϖ : (Ql l)ˣ) : Ql l)) he
    (gen_fin (hfin h0 h0I')) hAB (fun i => Units.ne_zero _) htr'
  have hcj : ∀ g, ((LocalLiftingRing.cj X (gen r) g : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) =
      PowerSumTriangular.conjugation₂ X ((gen r g : GL (Fin a) (Ql l)) : Matrix (Fin a) (Fin a) (Ql l)) := fun g => by
    simp only [LocalLiftingRing.cj, Units.val_mul, PowerSumTriangular.conjugation₂]
  refine ⟨X, fun g hg => ?_, fun g hg hgr => ?_⟩
  · obtain ⟨m, hgm, hχm⟩ := K2 g hg
    rw [hcj, hgm, ← PowerSumTriangular.matrixConj_pow, h1, Matrix.diagonal_pow]
    congr 1; funext i; exact (hχm i).symm
  · rw [hcj, KF g hg hgr]
    refine ⟨h2, h3, fun i j ⟨y, hy, hne⟩ => h4 i j fun heq => hne ?_⟩
    obtain ⟨m, hm⟩ := hζ y hy
    rw [tame (hT i) hζ1 hy hm, tame (hT j) hζ1 hy hm]
    exact congrArg (· ^ m) heq
end TameTaylorWilesSystems.T
end
