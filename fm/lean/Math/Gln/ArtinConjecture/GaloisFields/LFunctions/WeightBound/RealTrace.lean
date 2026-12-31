import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.ConjugateSymmetry
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AW ArtinGalois.AW.Places

section mat
variable (n : ℕ)

def sg (i : Fin (2 * n + 1)) : Fin (2 * n + 1) := if h : i.val = 0 then i else ⟨2 * n + 1 - i.val, by omega⟩
theorem indexInvolution_val (i : Fin (2 * n + 1)) : (sg n i).val = if i.val = 0 then 0 else 2 * n + 1 - i.val := by
  unfold sg; split_ifs with h <;> simp [h]
theorem indexInvolution_involutive (i : Fin (2 * n + 1)) : sg n (sg n i) = i := by
  apply Fin.ext; rw [indexInvolution_val, indexInvolution_val]; split_ifs <;> omega
def cs (i : Fin (2 * n + 1)) : ℂ := if i.val = 0 then 1 else if i.val < 2 * n + 1 - i.val then 1 else -1
def MonomialMatrix₂ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := Matrix.of fun i j => if j = sg n i then cs n i else 0
def dg : Fin (2 * n + 1) → ℂ := fun i => if i.val = 0 then 1 else -1
def e0 : Fin (2 * n + 1) → ℂ := fun i => if i.val = 0 then 1 else 0

theorem Km_mul_apply (L : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (i k : Fin (2 * n + 1)) :
    (MonomialMatrix₂ n * L) i k = cs n i * L (sg n i) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sg n i)]
  · simp [MonomialMatrix₂]
  · intro j _ hj; simp [MonomialMatrix₂, hj]
  · simp

theorem Km_mul_self_eq_diagonal : MonomialMatrix₂ n * MonomialMatrix₂ n = diagonal (dg n) := by
  ext i k
  rw [Km_mul_apply, diagonal_apply]
  simp only [MonomialMatrix₂, of_apply, indexInvolution_involutive, dg]
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte]
    unfold cs; rw [indexInvolution_val]
    split_ifs <;> first | omega | norm_num
  · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero]

theorem diagonal_dg_mul_self : diagonal (dg n) * diagonal (dg n) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; unfold dg; split_ifs <;> norm_num

theorem Jm_add_diagonal_eq_Km : ArtinGalois.AW.DegenerateAlternatingMatrix n + diagonal (e0 n) = MonomialMatrix₂ n := by
  ext i j
  rw [Matrix.add_apply]
  have hj : j = sg n i ↔ (if i.val = 0 then 0 else 2 * n + 1 - i.val) = j.val := by
    rw [Fin.ext_iff, indexInvolution_val]; constructor <;> intro h <;> omega
  have hij : i = j ↔ i.val = j.val := Fin.ext_iff
  have hi := i.isLt; have hj' := j.isLt
  simp only [ArtinGalois.AW.DegenerateAlternatingMatrix, MonomialMatrix₂, of_apply, diagonal_apply, e0, cs, hj, hij, Fin.lt_def]
  split_ifs <;> first | omega | norm_num

variable {n}
theorem row_zero_eq_of_unitary_of_mulVec_single (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hu : star M * M = 1)
    (h0 : M *ᵥ Pi.single 0 1 = Pi.single 0 1) (i : Fin (2 * n + 1)) : M 0 i = e0 n i := by
  have h1 : star M *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    conv_lhs => rw [← h0]
    rw [mulVec_mulVec, hu, one_mulVec]
  have h2 := congrFun h1 i
  rw [mulVec_single_one] at h2
  simp only [star_apply, Matrix.col_apply] at h2
  have h3 : M 0 i = star ((Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ) i) := by rw [← h2, star_star]
  rw [h3]; unfold e0
  by_cases hi : i = 0
  · subst hi; simp
  · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [Pi.single_apply, hi, this]

theorem tr_E (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hu : star M * M = 1)
    (h0 : M *ᵥ Pi.single 0 1 = Pi.single 0 1) : Mᵀ * diagonal (e0 n) * M = diagonal (e0 n) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp only [mul_diagonal, transpose_apply, row_zero_eq_of_unitary_of_mulVec_single M hu h0, diagonal_apply, e0]
    by_cases hi : i.val = 0 <;> by_cases hk : k.val = 0
    · have : i = k := Fin.ext (by omega)
      simp [hi, hk, this]
    · have : i ≠ k := fun h => hk (by rw [← h]; exact hi)
      simp [hi, hk, this]
    · have : i ≠ k := fun h => hi (by rw [h]; exact hk)
      simp [hi, hk, this]
    · simp [hi, hk]
  · intro j _ hj
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [mul_diagonal, e0, this]
  · simp

theorem conj_trace_pow (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hu : star M * M = 1)
    (hJ : Mᵀ * ArtinGalois.AW.DegenerateAlternatingMatrix n * M = ArtinGalois.AW.DegenerateAlternatingMatrix n) (h0 : M *ᵥ Pi.single 0 1 = Pi.single 0 1) (m : ℕ) :
    conj (M ^ m).trace = (M ^ m).trace := by
  have hu' : M * star M = 1 := mul_eq_one_comm.mp hu
  have hK : Mᵀ * MonomialMatrix₂ n * M = MonomialMatrix₂ n := by
    rw [← Jm_add_diagonal_eq_Km, Matrix.mul_add, Matrix.add_mul, hJ, tr_E M hu h0]
  set Q := MonomialMatrix₂ n * diagonal (dg n) with hQ
  have hKQ : MonomialMatrix₂ n * Q = 1 := by rw [hQ, ← Matrix.mul_assoc, Km_mul_self_eq_diagonal, diagonal_dg_mul_self]
  have hQK : Q * MonomialMatrix₂ n = 1 := mul_eq_one_comm.mp hKQ
  have hT : Mᵀ = MonomialMatrix₂ n * star M * Q := by
    calc Mᵀ = Mᵀ * MonomialMatrix₂ n * (M * star M) * Q := by rw [hu', Matrix.mul_one, Matrix.mul_assoc, hKQ, Matrix.mul_one]
      _ = (Mᵀ * MonomialMatrix₂ n * M) * star M * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hK]
  have hP : ∀ m : ℕ, (Mᵀ) ^ m = MonomialMatrix₂ n * (star M) ^ m * Q := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hKQ]
    | succ m ih =>
      have hQK' : ∀ X, Q * (MonomialMatrix₂ n * X) = X := by intro X; rw [← Matrix.mul_assoc, hQK, Matrix.one_mul]
      rw [pow_succ, ih, hT, pow_succ]
      simp only [Matrix.mul_assoc, hQK']
  have e1 : (M ^ m).trace = ((Mᵀ) ^ m).trace := by rw [← transpose_pow, trace_transpose]
  have e2 : ((Mᵀ) ^ m).trace = ((star M) ^ m).trace := by
    rw [hP, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQK, Matrix.mul_one]
  have e3 : (M ^ m).trace = conj (M ^ m).trace := by
    calc (M ^ m).trace = ((Mᵀ) ^ m).trace := e1
      _ = ((star M) ^ m).trace := e2
      _ = conj (M ^ m).trace := by rw [← star_pow, star_eq_conjTranspose, trace_conjTranspose]; rfl
  exact e3.symm
end mat

section world
variable {B : Base} (W : TowerWithFamilies B)
theorem trp_bar_eq_conj₂ (i : W.Fam) (p : B.P) (g : W.K) : W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  unfold TowerWithFamilies.tracePowerAtPrime
  rw [place_bar₅, deg_bar]
  by_cases hs : B.split (pl p)
  · have hb : (bar p).1.2.1 = !p.1.2.1 := by unfold bar pl at *; simp [hs]
    rw [if_pos hs, if_pos hs, hb]
    cases p.1.2.1 <;> simp
  · have hb : bar p = p := by unfold bar pl at *; simp [hs]
    rw [if_neg hs, if_neg hs]
    have hm := (g (pl p)).2
    have hm' : ((g (pl p)).val.val)ᵀ * ArtinGalois.AW.DegenerateAlternatingMatrix W.n * (g (pl p)).val.val = ArtinGalois.AW.DegenerateAlternatingMatrix W.n ∧
        (g (pl p)).val.val *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have := hm; simp only [grp, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, hs, if_false] at this
      exact this
    have hu : star (g (pl p)).val.val * (g (pl p)).val.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (g (pl p)).val.2
    exact (conj_trace_pow _ hu hm'.1 hm'.2 _).symm
end world
end ArtinGaloisProofs.a12_wt
