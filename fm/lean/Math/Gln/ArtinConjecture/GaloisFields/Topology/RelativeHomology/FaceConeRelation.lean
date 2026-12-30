import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.Reduction
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.ConeIntegralRelativeDegree

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι)

def kap (y : X.H) : Fin (Fintype.card X.ι) → ℝ := fun i => y (o i).1 (o i).2.1 (o i).2.2

def FaceMatrix (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) :
    Matrix (Fin (Fintype.card X.ι)) (Fin (Fintype.card X.ι)) ℝ :=
  Matrix.of fun i l => kap X o (x (k.succAbove l)) i

def lam (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) : ℝ :=
  (-1) ^ k.val * (FaceMatrix X o x k).det

def cone' (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) : Set X.H :=
  {y | ∃ t : Fin (Fintype.card X.ι) → ℝ, (∀ a, 0 < t a) ∧ y = ∑ a, t a • x (k.succAbove a)}

theorem kap_sum {n : ℕ} (c : Fin n → ℝ) (x : Fin n → X.H) (i : Fin (Fintype.card X.ι)) :
    kap X o (∑ l, c l • x l) i = ∑ l, c l * kap X o (x l) i := by
  simp [kap, Finset.sum_apply]

theorem kap_inj {y y' : X.H} (h : kap X o y = kap X o y') : y = y' := by
  funext σ a b
  have := congrFun h (o.symm (σ, a, b))
  simpa [kap] using this

theorem cramer (x : Fin (Fintype.card X.ι + 1) → X.H) : ∑ k, lam X o x k • x k = 0 := by
  apply kap_inj X o
  funext r
  rw [kap_sum]
  have h0 : kap X o (0 : X.H) r = 0 := by simp [kap]
  rw [h0]
  let B : Matrix (Fin (Fintype.card X.ι + 1)) (Fin (Fintype.card X.ι + 1)) ℝ :=
    Matrix.of fun i j => Fin.cases (kap X o (x j) r) (fun i' => kap X o (x j) i') i
  have hB : B.det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm ?_
    funext j
    simp [B]
  rw [Matrix.det_succ_row_zero] at hB
  rw [← hB]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : B.submatrix Fin.succ k.succAbove = FaceMatrix X o x k := by
    ext i l
    simp [B, FaceMatrix]
  rw [hs, lam]
  simp [B]
  ring

theorem indep (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) (hk : (FaceMatrix X o x k).det ≠ 0)
    (δ : Fin (Fintype.card X.ι) → ℝ) (h : ∑ a, δ a • x (k.succAbove a) = 0) : δ = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hk ?_
  funext i
  have := congrFun (congrArg (kap X o) h) i
  rw [kap_sum] at this
  simp only [kap, Pi.zero_apply] at this
  simp only [Matrix.mulVec, dotProduct, FaceMatrix, Matrix.of_apply, Pi.zero_apply, kap]
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem ker (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) (hk : (FaceMatrix X o x k).det ≠ 0)
    (δ : Fin (Fintype.card X.ι + 1) → ℝ) (h : ∑ i, δ i • x i = 0) :
    δ = (δ k / lam X o x k) • lam X o x := by
  have hl : lam X o x k ≠ 0 := by
    unfold lam
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  set δ' := δ - (δ k / lam X o x k) • lam X o x with hδ'
  have h1 : ∑ i, δ' i • x i = 0 := by
    simp only [hδ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib, h, mul_smul,
      ← Finset.smul_sum, cramer, smul_zero, sub_zero]
  have h2 : δ' k = 0 := by
    simp only [hδ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [Fin.sum_univ_succAbove _ k, h2, zero_smul, zero_add] at h1
  have h3 := indep X o x k hk _ h1
  have h4 : δ' = 0 := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨a, rfl⟩
    · exact h2
    · exact congrFun h3 a
  rw [hδ', sub_eq_zero] at h4
  exact h4

theorem rep (x : Fin (Fintype.card X.ι + 1) → X.H) (k : Fin (Fintype.card X.ι + 1)) (y : X.H) :
    y ∈ cone' X x k ↔ ∃ c : Fin (Fintype.card X.ι + 1) → ℝ, c k = 0 ∧ (∀ i, i ≠ k → 0 < c i) ∧
      y = ∑ i, c i • x i := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Fin.insertNth k 0 t, by simp, fun i hi => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
      simpa using ht a
    · rw [Fin.sum_univ_succAbove _ k]
      simp
  · rintro ⟨c, hck, hc, rfl⟩
    refine ⟨fun a => c (k.succAbove a), fun a => hc _ (Fin.succAbove_ne k a), ?_⟩
    rw [Fin.sum_univ_succAbove _ k, hck, zero_smul, zero_add]

end ArtinGaloisProofs.RelativeBoundarySplit
