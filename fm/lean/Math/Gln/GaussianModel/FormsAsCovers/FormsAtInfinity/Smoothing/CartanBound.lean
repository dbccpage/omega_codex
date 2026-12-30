import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CuspForms
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix

variable {n k : ℕ}

lemma min_le_prod {a : ℕ → ℝ} (p : ∀ i, 0 < a i) (d : Antitone a) {i j l : ℕ} (u : i ≤ j) (v : j ≤ l) :
    min (∏ c ∈ range i, a c) (∏ c ∈ range l, a c) ≤ ∏ c ∈ range j, a c := by
  have z (s : Finset ℕ) := (prod_pos (s := s) fun c _ => p c).le
  rcases le_total 1 (a j) with h | h
  · refine min_le_of_left_le ?_
    rw [← prod_range_mul_prod_Ico a u]
    exact le_mul_of_one_le_right (z _) (one_le_prod₀ fun c m => h.trans (d (mem_Ico.1 m).2.le))
  · refine min_le_of_right_le ?_
    rw [← prod_range_mul_prod_Ico a v]
    exact mul_le_of_le_one_right (z _) (prod_le_one₀ (fun c _ => (p c).le) fun c m => (d (mem_Ico.1 m).1).trans h)

lemma norms_cartan {U V : Mat n} (u : ∀ i j, ‖U i j‖ ≤ 1) (v : ∀ i j, ‖V i j‖ ≤ 1) {G G' : Fin n → Fin n → ℂ} (e : of G' = U * of G * V) :
    ‖G'‖ ≤ n ^ 2 * ‖G‖ ∧ wedgeNorm G' ≤ n ^ 4 * wedgeNorm G := by
  have t (G : Fin n → Fin n → ℂ) : ‖fun i j => G j i‖ ≤ ‖G‖ ∧ (wedgeNorm fun i j => G j i) ≤ wedgeNorm G := by
    simp only [wedgeNorm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    refine ⟨fun i j => (norm_le_pi_norm (G j) i).trans (norm_le_pi_norm G j), fun k m i j => ?_⟩
    have (F : Fin n → Fin n → Fin n → Fin n → ℂ) : ‖F i j k m‖ ≤ ‖F‖ :=
      (norm_le_pi_norm (F i j k) m).trans ((norm_le_pi_norm (F i j) k).trans ((norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)))
    rw [mul_comm (G j k)]; exact this fun i j k m => G i k * G j m - G i m * G j k
  have p := norms_mul zero_le_one u (G := fun i j => (of G * V) i j) (e.trans (Matrix.mul_assoc ..))
  have q := norms_mul (A := Vᵀ) zero_le_one (fun i j => v j i) (G := fun i j => G j i) (G' := fun i j => (of G * V) j i) (transpose_mul (of G) V)
  have r := t fun i j => (of G * V) j i
  constructor
  · grw [p.1, r.1, q.1, (t G).1]; apply le_of_eq; ring
  · grw [p.2, r.2, q.2, (t G).2]; apply le_of_eq; ring

theorem cartan_le_xi (k : ℕ) (c : ℕ → ℝ) (h : ∀ i, 0 ≤ c i ∧ c i ≤ 2) : ∃ C, ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Antitone a → ∏ i ∈ range (k + 2), a i = 1 →
    ∀ U ∈ unitaryGroup (Fin (k + 2)) ℂ, ∀ V ∈ unitaryGroup (Fin (k + 2)) ℂ, ∀ x, gm x = U * diagonal (fun i : Fin (k + 2) => (a i : ℂ)) * V →
      ∏ i ∈ range (k + 1), (∏ j ∈ range (i + 1), a j) ^ (c i - 2) ≤ C * xi (∑ i ∈ range (k + 1), c i) x := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k + 2 : ℕ) ^ 4 := ⟨_, rfl⟩
  have k0 : 0 < K := by rw [hK]; positivity
  have k2 : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ K := hK ▸ pow_le_pow_right₀ (by norm_cast; omega) (by omega)
  refine ⟨K ^ (∑ i ∈ range (k + 1), c i) * (K * K ^ k) ^ 2, fun a p d one U u V v x e => ?_⟩
  have b {U : Mat (k + 2)} (u : U ∈ unitaryGroup _ ℂ) := entry_norm_bound_of_unitary u
  have u' := Unitary.star_mem u; have v' := Unitary.star_mem v
  let D (f : ℕ → ℝ) (i j : Fin (k + 2)) : ℂ := diagonal (fun i : Fin (k + 2) => (f i : ℂ)) i j
  have dd (f : ℕ → ℝ) : of (D f) = diagonal fun i : Fin (k + 2) => (f i : ℂ) := rfl
  have e' : of (mat true x) = (star U)ᵀ * of (D a⁻¹) * (star V)ᵀ := by
    have : (gm x)⁻¹ = star V * (of (D a⁻¹) * star U) := by
      rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv u.1, inv_eq_left_inv v.1, inv_eq_left_inv (B := of (D a⁻¹))]
      simp [dd, (p _).ne']
    change (gm x)⁻¹ᵀ = _; simp [this, dd]
  have both {U V : Mat (k + 2)} (u : U ∈ unitaryGroup _ ℂ) (v : V ∈ unitaryGroup _ ℂ) {G G'} (e : of G' = U * of G * V) :
      (‖G'‖ ≤ K * ‖G‖ ∧ ‖G‖ ≤ K * ‖G'‖) ∧ wedgeNorm G' ≤ K * wedgeNorm G ∧ wedgeNorm G ≤ K * wedgeNorm G' := by
    have p := norms_cartan (b u) (b v) e
    have q := norms_cartan (b (Unitary.star_mem u)) (b (Unitary.star_mem v)) (G := G') (G' := G) (by
      simp only [e, ← Matrix.mul_assoc, u.1]; rw [Matrix.mul_assoc, v.2]; simp)
    exact ⟨⟨p.1.trans (by gcongr), q.1.trans (by gcongr)⟩, hK ▸ p.2, hK ▸ q.2⟩
  obtain ⟨g, -⟩ := both u v (G := D a) (G' := mat false x) e
  obtain ⟨i, w⟩ := both (transpose_mem_unitaryGroup_iff.2 u') (transpose_mem_unitaryGroup_iff.2 v') e'
  have top (f : ℕ → ℝ) (p : ∀ i, 0 < f i) (m : Fin (k + 2)) (l : ∀ i : Fin (k + 2), f i ≤ f m) : ‖D f‖ = f m := le_antisymm (by
    simp only [pi_norm_le_iff_of_nonneg (p m).le]; intro i j
    by_cases h : i = j <;> simp [D, h, abs_of_pos (p _), l, (p _).le])
    (by simpa [D, abs_of_pos (p _)] using (norm_le_pi_norm (D f m) m).trans (norm_le_pi_norm (D f) m))
  have p' (i : ℕ) := inv_pos.2 (p i)
  have inv {i j : ℕ} (h : i ≤ j) := inv_anti₀ (p j) (d h)
  rw [top a p 0 fun _ => d (Nat.zero_le _)] at g
  rw [top a⁻¹ p' (.last _) fun i => inv i.le_last] at i
  have two : wedgeNorm (D a⁻¹) = (a k)⁻¹ * (a (k + 1))⁻¹ := by
    have z := (mul_pos (p' k) (p' (k + 1))).le
    have m (i j : Fin (k + 2)) (h : i ≠ j) : (a i)⁻¹ * (a j)⁻¹ ≤ (a k)⁻¹ * (a (k + 1))⁻¹ := by
      rcases h.lt_or_gt with h | h; on_goal 2 => rw [mul_comm]
      all_goals exact mul_le_mul (inv (by omega)) (inv (by omega)) (p' _).le (p' _).le
    refine le_antisymm ?_ ?_
    · simp only [wedgeNorm, pi_norm_le_iff_of_nonneg z]; intro i j c d
      by_cases h : i = j; simpa [h, mul_comm] using z
      simp only [D, diagonal_apply]; split_ifs <;> first | omega | simp [abs_of_pos (p _), m i j h, z]
    have (F : Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → Fin (k + 2) → ℂ) (i j) : ‖F i j i j‖ ≤ ‖F‖ :=
      (norm_le_pi_norm (F i j i) j).trans ((norm_le_pi_norm (F i j) i).trans ((norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)))
    exact le_trans (by simp [D, abs_of_pos (p _)]) (this _ ⟨k, by omega⟩ ⟨k + 1, by omega⟩)
  have P (j : ℕ) : 0 < ∏ i ∈ range j, a i := prod_pos fun i _ => p i
  rw [prod_range_succ] at one
  rw [Pi.inv_apply, Fin.val_last, ← eq_inv_of_mul_eq_one_left one] at i
  rw [prod_range_succ, mul_assoc] at one
  rw [two, ← _root_.mul_inv, ← eq_inv_of_mul_eq_one_left one] at w
  have flip {x y : ℝ} (o : 0 < y) (h : x ≤ K * y ∧ y ≤ K * x) : y⁻¹ ≤ K * x⁻¹ := by
    rw [le_mul_inv_iff₀ (pos_of_mul_pos_right (o.trans_le h.2) k0.le), inv_mul_le_iff₀' o]; exact h.1
  have each (j : ℕ) {s y z : ℝ} (o : 0 < y) (l : y ≤ s) (m : y ≤ K * (‖mat false x‖ + ‖mat true x‖)) (r : y⁻¹ ≤ z) :
      s ^ (c j - 2) ≤ (K * (‖mat false x‖ + ‖mat true x‖)) ^ c j * z ^ 2 := by
    refine (Real.rpow_le_rpow_of_nonpos o l (sub_nonpos.2 (h j).2)).trans ?_
    rw [Real.rpow_sub o, Real.rpow_two, div_eq_mul_inv, ← inv_pow]; gcongr; exact (h j).1
  have w0 : 0 ≤ wedgeNorm (mat true x) := norm_nonneg _
  have mid (j) (m : j ∈ range k) := each j (z := K * (‖mat false x‖⁻¹ + (wedgeNorm (mat true x))⁻¹)) (lt_min (P 1) (P k))
    (min_le_prod p d (Nat.le_add_left 1 j) (mem_range.1 m)) (min_le_of_left_le (by rw [prod_range_one]; exact g.2.trans (by gcongr; simp))) (by
      rw [prod_range_one]
      rcases min_choice (a 0) (∏ i ∈ range k, a i) with h | h <;> rw [h]
      exacts [(flip (p 0) g).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.2 w0)) k0.le),
        (flip (P k) w).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) k0.le)])
  rw [prod_range_succ]
  refine (mul_le_mul (prod_le_prod₀ (fun j _ => (Real.rpow_pos_of_pos (P _) _).le) mid) (each k (P _) le_rfl (i.2.trans (by gcongr; simp)) (flip (P _) i))
    (Real.rpow_pos_of_pos (P _) _).le (prod_nonneg fun j m => (Real.rpow_pos_of_pos (P _) _).le.trans (mid j m))).trans_eq ?_
  have pos : 0 < K * (‖mat false x‖ + ‖mat true x‖) := (P _).trans_le (i.2.trans (by gcongr; simp))
  rw [prod_mul_distrib, mul_mul_mul_comm, ← prod_range_succ (fun j => (K * (‖mat false x‖ + ‖mat true x‖)) ^ c j), ← Real.rpow_sum_of_pos pos, Real.mul_rpow k0.le (by positivity)]
  unfold xi; generalize ‖mat false x‖⁻¹ + (wedgeNorm (mat true x))⁻¹ = B; simp; ring

end FormsAsCovers.Infinity.Tail
