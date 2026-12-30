import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.CompactMirabolicTopology

section gen
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (r : ι → ι → ℝ) (A : Matrix ι ι K) : Prop := ∀ i j, ‖(A - 1) i j‖ ≤ r i j

theorem bd_one {r : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ r i j) : Bd r (1 : Matrix ι ι K) := fun i j => by
  simp [h0 i j]

theorem bd_mul {r : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ r i j) (hr : ∀ i k j, r i k * r k j ≤ r i j)
    {A B : Matrix ι ι K} (hA : Bd r A) (hB : Bd r B) : Bd r (A * B) := by
  intro i j
  have e : (A * B - 1) i j = (A - 1) i j + (B - 1) i j + ∑ k, (A - 1) i k * (B - 1) k j := by
    have : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by noncomm_ring
    rw [this]; rfl
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hA i j) (hB i j))) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (h0 i j) fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))).trans (hr i k j)

theorem bd_inv [Nonempty ι] {s : ι → ι → ℝ} {ε : ℝ} (hs0 : ∀ i j, 0 < s i j) (hs1 : ∀ i, 1 ≤ s i i)
    (hs : ∀ i k j, s i k * s k j ≤ s i j) (hε0 : 0 ≤ ε) (hε : ε < 1)
    {A Y : Matrix ι ι K} (hA : Bd (fun i j => ε * s i j) A) (hY : A * Y = 1) :
    Bd (fun i j => ε * s i j) Y := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι => ‖Y p.1 p.2‖ / s p.1 p.2) with hM
  have hYle : ∀ i j, ‖Y i j‖ ≤ M * s i j := fun i j => by
    have := Finset.le_sup' (fun p : ι × ι => ‖Y p.1 p.2‖ / s p.1 p.2) (Finset.mem_univ (i, j))
    rw [div_le_iff₀ (hs0 i j)] at this; exact this
  have M0 : 0 ≤ M := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (div_nonneg (norm_nonneg _) (hs0 i i).le).trans
      (Finset.le_sup' (fun p : ι × ι => ‖Y p.1 p.2‖ / s p.1 p.2) (Finset.mem_univ (i, i)))
  have key : ∀ i j, ‖(Y - 1) i j‖ ≤ ε * M * s i j := fun i j => by
    have e : Y - 1 = -((A - 1) * Y) := by
      have : (A - 1) * Y = A * Y - Y := by rw [Matrix.sub_mul, Matrix.one_mul]
      rw [this, hY]; abel
    rw [e, Matrix.neg_apply, norm_neg]
    show ‖∑ l, (A - 1) i l * Y l j‖ ≤ _
    have hsij := hs0 i j
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    have h1 := hs0 i l
    have h2 := hs0 l j
    calc ‖(A - 1) i l‖ * ‖Y l j‖ ≤ (ε * s i l) * (M * s l j) :=
          mul_le_mul (hA i l) (hYle l j) (norm_nonneg _) (by positivity)
      _ = ε * M * (s i l * s l j) := by ring
      _ ≤ ε * M * s i j := mul_le_mul_of_nonneg_left (hs i l j) (by positivity)
  have M1 : M ≤ 1 := by
    by_contra hM1
    push_neg at hM1
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : ι × ι => ‖Y p.1 p.2‖ / s p.1 p.2)
    have hMp : M = ‖Y p.1 p.2‖ / s p.1 p.2 := hp
    have hsp := hs0 p.1 p.2
    have h1 : ‖Y p.1 p.2‖ ≤ max (‖(1 : Matrix ι ι K) p.1 p.2‖) (ε * M * s p.1 p.2) := by
      have : Y p.1 p.2 = (1 : Matrix ι ι K) p.1 p.2 + (Y - 1) p.1 p.2 := by rw [Matrix.sub_apply]; ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (key _ _))
    have h2 : ‖(1 : Matrix ι ι K) p.1 p.2‖ ≤ s p.1 p.2 := by
      by_cases h : p.1 = p.2
      · rw [h, Matrix.one_apply_eq, norm_one]; exact hs1 p.2
      · rw [Matrix.one_apply_ne h, norm_zero]; exact hsp.le
    have h3 : M * s p.1 p.2 = ‖Y p.1 p.2‖ := by rw [hMp, div_mul_cancel₀ _ hsp.ne']
    have h4 := h1.trans (max_le_max h2 le_rfl)
    rw [← h3] at h4
    have hMs : 0 < M * s p.1 p.2 := mul_pos (by linarith) hsp
    rcases le_max_iff.1 h4 with h | h
    · nlinarith
    · nlinarith
  intro i j
  have hsij := hs0 i j
  calc ‖(Y - 1) i j‖ ≤ ε * M * s i j := key i j
    _ ≤ ε * 1 * s i j := by gcongr
    _ = ε * s i j := by ring

def unitSq (X : Matrix ι ι K) (h : X * X = 0) : (Matrix ι ι K)ˣ :=
  ⟨1 + X, 1 - X, by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, sub_zero, sub_add_cancel],
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, h, add_zero, add_sub_cancel_right]⟩

theorem unitSq_val (X : Matrix ι ι K) (h : X * X = 0) : (unitSq X h).val = 1 + X := rfl
theorem unitSq_inv (X : Matrix ι ι K) (h : X * X = 0) : ((unitSq X h)⁻¹).val = 1 - X := rfl

theorem mul_apply_of_row_eq_one {A : Matrix ι ι K} {i : ι} (h : ∀ k, A i k = (1 : Matrix ι ι K) i k) (B : Matrix ι ι K) (j : ι) :
    (A * B) i j = B i j := by
  simp only [Matrix.mul_apply, h]
  rw [← Matrix.mul_apply, Matrix.one_mul]

theorem mul_inv_apply_of_row_eq {A Q Qi : Matrix ι ι K} (hQ : Q * Qi = 1) {r : ι} (h : ∀ c, A r c = Q r c) (c : ι) :
    (A * Qi) r c = (1 : Matrix ι ι K) r c := by
  rw [← hQ]; simp only [Matrix.mul_apply, h]

end gen

section ut
variable {K : Type} [Field K] {n : ℕ}

theorem unitUpperTriangular_mul {u v : Matrix (Fin n) (Fin n) K} (hu : u.BlockTriangular id ∧ ∀ i, u i i = 1)
    (hv : v.BlockTriangular id ∧ ∀ i, v i i = 1) : (u * v).BlockTriangular id ∧ ∀ i, (u * v) i i = 1 := by
  refine ⟨hu.1.mul hv.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hu.2, hv.2, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hv.1 h, mul_zero]
  · simp

def sd (A : Matrix (Fin n) (Fin n) K) : K := ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then A i j else 0

theorem sd_add (A B : Matrix (Fin n) (Fin n) K) : sd (A + B) = sd A + sd B := by
  simp only [sd, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem sd_one : sd (1 : Matrix (Fin n) (Fin n) K) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [Matrix.one_apply_ne]; intro e; rw [e] at h; omega
  · rfl

theorem sd_one_add (A : Matrix (Fin n) (Fin n) K) : sd (1 + A) = sd A := by rw [sd_add, sd_one, zero_add]

def singleColumnMatrix₂ (j₁ : Fin n) (g : Fin n → K) : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if b = j₁ then g a else 0

theorem superdiagSum_singleColumnMatrix (i j₁ : Fin n) (h : i.val + 1 = j₁.val) (g : Fin n → K) : sd (singleColumnMatrix₂ j₁ g) = g i := by
  unfold sd singleColumnMatrix₂
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j₁]
    · simp [h]
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h1 h2
    · exfalso; apply ha; ext; rw [h2] at h1; omega
    · rfl
    · rfl
  · simp

theorem singleColumnMatrix_mul_self (j₁ : Fin n) (g : Fin n → K) (h : g j₁ = 0) : singleColumnMatrix₂ j₁ g * singleColumnMatrix₂ j₁ g = 0 := by
  ext a b
  simp only [singleColumnMatrix₂, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single j₁]
  · simp [h]
  · intro c _ hc; simp [hc]
  · simp

end ut
end ArtinGaloisProofs.CompactMirabolicTopology
