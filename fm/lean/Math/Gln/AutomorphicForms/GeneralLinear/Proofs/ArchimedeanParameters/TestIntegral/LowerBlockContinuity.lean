import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.NearIdentity

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r : ℕ}

theorem sum_rev (h : r ≤ N) (f : Fin r → 𝕜) :
    ∑ j : Fin N, (if hj : j.val < r then f ⟨r - 1 - j.val, by omega⟩ else 0) = ∑ a, f a := by
  let em : Fin r ↪ Fin N := ⟨fun a => ⟨r - 1 - a.val, by have := a.isLt; omega⟩, fun a b hab => by
    have h1 := congrArg Fin.val hab
    have := a.isLt
    have := b.isLt
    simp only at h1
    ext; omega⟩
  have h1 : ∑ a, f a = ∑ j ∈ Finset.univ.map em,
      (if hj : j.val < r then f ⟨r - 1 - j.val, by omega⟩ else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : (em a).val < r := by have := a.isLt; show r - 1 - a.val < r; omega
    rw [dif_pos h2]; congr 1; ext
    have := a.isLt
    show a.val = r - 1 - (r - 1 - a.val); omega
  rw [h1]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rw [dif_neg]
  intro hjr
  apply hj
  rw [Finset.mem_map]
  exact ⟨⟨r - 1 - j.val, by omega⟩, Finset.mem_univ _, by ext; show r - 1 - (r - 1 - j.val) = j.val; omega⟩

def lowerBlockMatrix (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : Mx N 𝕜 := fun i j =>
  if hi : i.val < r then (if hj : j.val < r then x.inv ⟨r - 1 - j.val, by omega⟩ ⟨r - 1 - i.val, by omega⟩ else 0)
  else if hj : j.val < r then -∑ c, Y c ⟨N - 1 - i.val, by omega⟩ * x.inv ⟨r - 1 - j.val, by omega⟩ c else if i = j then 1 else 0

def lowerBlockMatrixInv (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : Mx N 𝕜 := fun i j =>
  if hi : i.val < r then (if hj : j.val < r then x.val ⟨r - 1 - j.val, by omega⟩ ⟨r - 1 - i.val, by omega⟩ else 0)
  else if hj : j.val < r then Y ⟨r - 1 - j.val, by omega⟩ ⟨N - 1 - i.val, by omega⟩ else if i = j then 1 else 0

theorem lw_eq_gm_lowerBlockMatrix (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : lw x Y = gm (lowerBlockMatrix x Y) := rfl

theorem vi (x : GL (Fin r) 𝕜) (b c : Fin r) : ∑ a, x.val b a * x.inv a c = if b = c then 1 else 0 := by
  have h3 := congrFun (congrFun x.val_inv b) c
  rwa [Matrix.mul_apply, Matrix.one_apply] at h3

theorem lowerBlockMatrix_mul_inv (h : r ≤ N) (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) :
    (of (lowerBlockMatrix x Y) : Matrix (Fin N) (Fin N) 𝕜) * of (lowerBlockMatrixInv x Y) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [of_apply]
  by_cases hi : i.val < r
  · obtain ⟨f, hf⟩ : ∃ f : Fin r → 𝕜, f = (fun a : Fin r => x.inv a ⟨r - 1 - i.val, by omega⟩ *
          (if hj : j.val < r then x.val ⟨r - 1 - j.val, by omega⟩ a else 0)) := ⟨_, rfl⟩
    have h1 : ∀ l : Fin N, lowerBlockMatrix x Y i l * lowerBlockMatrixInv x Y l j = if hl : l.val < r then
        f ⟨r - 1 - l.val, by omega⟩ else 0 := by
      intro l
      by_cases hl : l.val < r
      · simp only [hf, lowerBlockMatrix, lowerBlockMatrixInv, dif_pos hi, dif_pos hl]
      · simp only [lowerBlockMatrix, dif_pos hi, dif_neg hl, zero_mul]
    rw [Finset.sum_congr rfl fun l _ => h1 l, sum_rev h f, hf]
    by_cases hj : j.val < r
    · simp only [dif_pos hj]
      rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, vi]
      exact if_congr (by simp only [Fin.ext_iff]; omega) rfl rfl
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [dif_neg hj, hij]
  · obtain ⟨f, hf⟩ : ∃ f : Fin r → 𝕜, f = (fun a : Fin r => (-∑ c, Y c ⟨N - 1 - i.val, by omega⟩ * x.inv a c) *
          (if hj : j.val < r then x.val ⟨r - 1 - j.val, by omega⟩ a else 0)) := ⟨_, rfl⟩
    have h1 : ∀ l : Fin N, lowerBlockMatrix x Y i l * lowerBlockMatrixInv x Y l j = (if hl : l.val < r then
        f ⟨r - 1 - l.val, by omega⟩ else 0)
        + (if l = i then lowerBlockMatrixInv x Y i j else 0) := by
      intro l
      by_cases hl : l.val < r
      · have hli : l ≠ i := fun h => hi (h ▸ hl)
        simp only [hf, lowerBlockMatrix, lowerBlockMatrixInv, dif_neg hi, dif_pos hl, if_neg hli, add_zero]
      · by_cases hli : l = i
        · subst hli; simp [lowerBlockMatrix, dif_neg hl]
        · simp [lowerBlockMatrix, dif_neg hi, dif_neg hl, hli, Ne.symm hli]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, sum_rev h f, Finset.sum_ite_eq' ,
      if_pos (Finset.mem_univ i), hf]
    by_cases hj : j.val < r
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [dif_pos hj, lowerBlockMatrixInv, dif_neg hi, if_neg hij]
      have h2 : ∀ a : Fin r, (-∑ c, Y c ⟨N - 1 - i.val, by omega⟩ * x.inv a c) * x.val ⟨r - 1 - j.val, by omega⟩ a
          = -∑ c, Y c ⟨N - 1 - i.val, by omega⟩ * (x.val ⟨r - 1 - j.val, by omega⟩ a * x.inv a c) := by
        intro a; rw [neg_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_neg_distrib, Finset.sum_comm]
      simp only [← Finset.mul_sum, vi]
      simp
    · simp [dif_neg hj, lowerBlockMatrixInv, dif_neg hi]

def lowerBlockUnit (h : r ≤ N) (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : GL (Fin N) 𝕜 :=
  ⟨of (lowerBlockMatrix x Y), of (lowerBlockMatrixInv x Y), lowerBlockMatrix_mul_inv h x Y, mul_eq_one_comm.1 (lowerBlockMatrix_mul_inv h x Y)⟩

theorem lw_eq_lowerBlockUnit (h : r ≤ N) (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : lw x Y = lowerBlockUnit h x Y := by
  have hu : IsUnit (of (lowerBlockMatrix x Y) : Matrix (Fin N) (Fin N) 𝕜) := ⟨lowerBlockUnit h x Y, rfl⟩
  rw [lw_eq_gm_lowerBlockMatrix]; unfold gm; rw [dif_pos hu]
  exact Units.ext hu.unit_spec

theorem cont_val (a b : Fin r) : Continuous fun g : GL (Fin r) 𝕜 => g.val a b :=
  Continuous.matrix_elem Units.continuous_val a b
theorem cont_inv (a b : Fin r) : Continuous fun g : GL (Fin r) 𝕜 => g.inv a b :=
  Continuous.matrix_elem (Units.continuous_val.comp continuous_inv) a b

theorem continuous_lower_block (h : r ≤ N) :
    Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => lw q.1 q.2 := by
  have : (fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => lw q.1 q.2) = fun q => lowerBlockUnit h q.1 q.2 :=
    funext fun q => lw_eq_lowerBlockUnit h _ _
  rw [this, Units.continuous_iff]
  have hY : ∀ a b, Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => q.2 a b :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)
  have hv : ∀ a b, Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => q.1.val a b :=
    fun a b => (cont_val a b).comp continuous_fst
  have hi : ∀ a b, Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => q.1.inv a b :=
    fun a b => (cont_inv a b).comp continuous_fst
  constructor
  · refine continuous_matrix fun i j => ?_
    show Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => lowerBlockMatrix q.1 q.2 i j
    unfold lowerBlockMatrix
    by_cases h1 : i.val < r <;> by_cases h2 : j.val < r <;> simp only [dif_pos, dif_neg, h1, h2, not_false_eq_true]
    · exact hi _ _
    · exact continuous_const
    · exact (continuous_finsetSum _ fun c _ => (hY _ _).mul (hi _ _)).neg
    · exact continuous_const
  · refine continuous_matrix fun i j => ?_
    show Continuous fun q : GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => lowerBlockMatrixInv q.1 q.2 i j
    unfold lowerBlockMatrixInv
    by_cases h1 : i.val < r <;> by_cases h2 : j.val < r <;> simp only [dif_pos, dif_neg, h1, h2, not_false_eq_true]
    · exact hv _ _
    · exact continuous_const
    · exact hY _ _
    · exact continuous_const

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
