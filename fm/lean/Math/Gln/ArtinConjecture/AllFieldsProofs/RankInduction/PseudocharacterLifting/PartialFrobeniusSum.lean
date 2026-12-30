import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.Symmetry
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open ArtinAllFields.EF.RankInduction₂

section
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (D : A →ₗ[R] R)

noncomputable def W : ∀ m, (Fin m → A) → A
  | 0, _ => 1
  | m + 1, v => algebraMap R A (frobSum D (m + 1) v) - ∑ i, v i * W m (Fin.removeNth i v)

theorem W_zero (v : Fin 0 → A) : W D 0 v = 1 := by simp [W]

theorem W_succ (m : ℕ) (v : Fin (m + 1) → A) : W D (m + 1) v =
    algebraMap R A (frobSum D (m + 1) v) - ∑ i, v i * W D m (Fin.removeNth i v) := by
  simp [W]

theorem D_mul_alg (x : A) (r : R) : D (x * algebraMap R A r) = r * D x := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem D_alg_mul (x : A) (r : R) : D (algebraMap R A r * x) = r * D x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

variable (hD : ∀ x y, D (x * y) = D (y * x))
include hD

theorem hole : ∀ (m : ℕ) (x : A) (v : Fin m → A),
    frobSum D (m + 1) (Fin.cons x v) = D (x * W D m v) := by
  intro m
  induction m with
  | zero => intro x v; rw [fs_cons, fs_zero, W_zero]; simp
  | succ m ih =>
    intro x v
    rw [fs_cons, W_succ, mul_sub, map_sub, D_mul_alg, Finset.mul_sum, map_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [fs_update (⇑D) hD, ih, mul_assoc]

theorem W_eq_zero_of (hN : ∀ w, (∀ x, D (x * w) = 0) → w = 0) (n : ℕ)
    (hF : ∀ v : Fin (n + 1) → A, frobSum D (n + 1) v = 0) (v : Fin n → A) : W D n v = 0 :=
  hN _ fun x => by rw [← hole D hD, hF]

omit hD in
def Orth {m : ℕ} (v : Fin m → A) : Prop := (∀ i j, i ≠ j → v i * v j = 0) ∧ ∀ i, v i * v i = v i

omit hD in
theorem Orth.comp {m m' : ℕ} {v : Fin m → A} (h : Orth v) {f : Fin m' → Fin m} (hf : Function.Injective f) :
    Orth (v ∘ f) :=
  ⟨fun i j hij => h.1 _ _ (fun e => hij (hf e)), fun i => h.2 _⟩

omit hD in
theorem prod_erase_succAbove {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → R) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j, f (i.succAbove j) := by
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]

theorem W_orth : ∀ (m : ℕ) (v : Fin m → A), Orth v →
    frobSum D m v = ∏ i, D (v i) ∧
    W D m v = algebraMap R A (∏ i, D (v i)) - ∑ i, algebraMap R A (∏ j ∈ Finset.univ.erase i, D (v j)) * v i := by
  intro m
  induction m with
  | zero => intro v _; simp [fs_zero, W_zero]
  | succ m ih =>
    intro v hv
    have hF : frobSum D (m + 1) v = ∏ i, D (v i) := by
      have ht := (ih (Fin.tail v) (hv.comp (Fin.succ_injective m))).2
      conv_lhs => rw [← Fin.cons_self_tail v]
      rw [hole D hD, ht, mul_sub, map_sub, D_mul_alg, Finset.mul_sum, map_sum, Fin.prod_univ_succ]
      have : ∀ i : Fin m, D (v 0 * (algebraMap R A (∏ j ∈ Finset.univ.erase i, D (Fin.tail v j)) * Fin.tail v i)) = 0 := by
        intro i
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc, D_alg_mul]
        simp only [Fin.tail]
        rw [hv.1 0 i.succ (Fin.succ_ne_zero i).symm, map_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => this i), sub_zero]
      simp only [Fin.tail]
      ring
    refine ⟨hF, ?_⟩
    rw [W_succ, hF]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(ih (Fin.removeNth i v) (hv.comp (Fin.succAbove_right_injective (p := i)))).2, mul_sub, Finset.mul_sum]
    have : ∀ l : Fin m, v i * (algebraMap R A (∏ j ∈ Finset.univ.erase l, D ((Fin.removeNth i v) j)) *
        Fin.removeNth i v l) = 0 := by
      intro l
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
      simp only [Fin.removeNth]
      rw [hv.1 i (i.succAbove l) (Fin.succAbove_ne i l).symm, mul_zero]
    rw [Finset.sum_eq_zero (fun l _ => this l), sub_zero, ← Algebra.commutes, prod_erase_succAbove]
    rfl

omit hD in
theorem removeNth_succ_cons {m : ℕ} (i : Fin (m + 1)) (y : A) (v : Fin (m + 1) → A) :
    Fin.removeNth i.succ (Fin.cons y v : Fin (m + 2) → A) = Fin.cons y (Fin.removeNth i v) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.succ_succAbove_succ]

theorem W_cons_orth (y : A) : ∀ (m : ℕ) (v : Fin m → A), Orth v → (∀ i, y * v i = 0) → (∀ i, v i * y = 0) →
    W D (m + 1) (Fin.cons y v) = D y • W D m v - algebraMap R A (∏ i, D (v i)) * y := by
  intro m
  induction m with
  | zero =>
    intro v _ _ _
    rw [W_succ, hole D hD, Fin.sum_univ_one]
    simp [W_zero, Algebra.smul_def]
  | succ m ih =>
    intro v hv hy1 hy2
    obtain ⟨hFv, hWv⟩ := W_orth D hD (m + 1) v hv
    have hyW : y * W D (m + 1) v = algebraMap R A (∏ i, D (v i)) * y := by
      rw [hWv, mul_sub, Finset.mul_sum, ← Algebra.commutes]
      have : ∀ i : Fin (m + 1), y * (algebraMap R A (∏ j ∈ Finset.univ.erase i, D (v j)) * v i) = 0 := by
        intro i; rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hy1, mul_zero]
      simp [this]
    rw [W_succ, hole D hD, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, removeNth_succ_cons]
    rw [hyW]
    have hs : ∀ i : Fin (m + 1), v i * W D (m + 1) (Fin.cons y (Fin.removeNth i v)) =
        D y • (v i * W D m (Fin.removeNth i v)) := by
      intro i
      rw [ih (Fin.removeNth i v) (hv.comp (Fin.succAbove_right_injective (p := i)))
        (fun j => hy1 _) (fun j => hy2 _), mul_sub, ← mul_assoc (v i) (algebraMap R A _), ← Algebra.commutes,
        mul_assoc, hy2, mul_zero, sub_zero, mul_smul_comm]
    simp only [hs, ← Finset.smul_sum]
    rw [W_succ D m v, hFv, D_alg_mul, smul_sub, Algebra.smul_def (D y) (algebraMap R A _), ← map_mul, mul_comm (D y)]
    abel

omit hD in
theorem unit_cancel {u : Rˣ} {c : R} (hu : (u : R) = c) (t : A) :
    algebraMap R A (↑u⁻¹ : R) * (algebraMap R A c * t) = t := by
  rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]

theorem corner (m : ℕ) (hW : ∀ v : Fin (m + 1) → A, W D (m + 1) v = 0) (v : Fin m → A) (hv : Orth v)
    (hu : IsUnit (∏ i, D (v i))) (z : A) :
    (1 - ∑ i, v i) * z * (1 - ∑ i, v i) = D ((1 - ∑ i, v i) * z * (1 - ∑ i, v i)) • (1 - ∑ i, v i) := by
  have sv : ∀ i, (∑ j, v j) * v i = v i := by
    intro i
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => hv.1 j i hj) (by simp), hv.2]
  have vs : ∀ i, v i * (∑ j, v j) = v i := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hv.1 i j (Ne.symm hj)) (by simp), hv.2]
  set e := 1 - ∑ i, v i with he
  have ev : ∀ i, e * v i = 0 := fun i => by rw [he, sub_mul, one_mul, sv, sub_self]
  have ve : ∀ i, v i * e = 0 := fun i => by rw [he, mul_sub, mul_one, vs, sub_self]
  have ee : e * e = e := by
    rw [he, mul_sub, mul_one, sub_mul, one_mul, Finset.sum_mul]
    simp only [vs]; abel
  set y := e * z * e with hy
  have h0 := hW (Fin.cons y v)
  rw [W_cons_orth D hD y m v hv (fun i => by rw [hy, mul_assoc, ev, mul_zero])
    (fun i => by rw [hy, ← mul_assoc, ← mul_assoc, ve, zero_mul, zero_mul]), sub_eq_zero] at h0
  have hWe : W D m v * e = algebraMap R A (∏ i, D (v i)) * e := by
    rw [(W_orth D hD m v hv).2, sub_mul, Finset.sum_mul]
    have : ∀ i : Fin m, algebraMap R A (∏ j ∈ Finset.univ.erase i, D (v j)) * v i * e = 0 := by
      intro i; rw [mul_assoc, ve, mul_zero]
    rw [Finset.sum_eq_zero (fun i _ => this i), sub_zero]
  have ye : y * e = y := by rw [hy, mul_assoc, ee]
  have h1 : D y • (algebraMap R A (∏ i, D (v i)) * e) = algebraMap R A (∏ i, D (v i)) * y := by
    have := congrArg (· * e) h0
    rw [smul_mul_assoc, hWe, mul_assoc, ye] at this
    exact this
  obtain ⟨u, hu⟩ := hu
  calc y = algebraMap R A (↑u⁻¹ : R) * (algebraMap R A (∏ i, D (v i)) * y) := (unit_cancel hu y).symm
    _ = algebraMap R A (↑u⁻¹ : R) * (algebraMap R A (∏ i, D (v i)) * (D y • e)) := by rw [mul_smul_comm, h1]
    _ = D y • e := unit_cancel hu _

theorem D_corner_one (m : ℕ) (hW : ∀ v : Fin (m + 1) → A, W D (m + 1) v = 0) (v : Fin m → A) (hv : Orth v)
    (hu : IsUnit (∏ i, D (v i))) (he : IsUnit (D (1 - ∑ i, v i))) : D (1 - ∑ i, v i) = 1 := by
  have h := corner D hD m hW v hv hu 1
  have vs : ∀ i, v i * (∑ j, v j) = v i := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hv.1 i j (Ne.symm hj)) (by simp), hv.2]
  have ee : (1 - ∑ i, v i) * 1 * (1 - ∑ i, v i) = 1 - ∑ i, v i := by
    rw [mul_one, mul_sub, mul_one, sub_mul, one_mul, Finset.sum_mul]
    simp only [vs]; abel
  rw [ee] at h
  have h2 := congrArg D h
  rw [map_smul, smul_eq_mul] at h2
  obtain ⟨w, hw⟩ := he
  rw [← hw] at h2 ⊢
  have := congrArg (fun t => (↑w⁻¹ : R) * t) h2
  simp only [← mul_assoc, Units.inv_mul, one_mul] at this
  exact this.symm

theorem eq_zero_of_orth (m : ℕ) (hW : ∀ v : Fin (m + 1) → A, W D (m + 1) v = 0) (v : Fin m → A) (hv : Orth v)
    (hu : IsUnit (∏ i, D (v i))) (h : A) (h1 : ∀ i, h * v i = 0) (h2 : ∀ i, v i * h = 0) (hd : D h = 0) :
    h = 0 := by
  have h0 := hW (Fin.cons h v)
  rw [W_cons_orth D hD h m v hv h1 h2, hd, zero_smul, zero_sub, neg_eq_zero] at h0
  obtain ⟨u, hu⟩ := hu
  rw [← unit_cancel hu h, h0, mul_zero]

end

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
