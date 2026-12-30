import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.FirstColumnMatrices

open Matrix hiding col
open MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.SupportLemmas
open HoweGaussDecomposition
variable {F : Type} [NormedField F] {n : ℕ}

theorem mul_elem (x : Mx (n + 1) F) (p : Fin (n + 1)) (z : F) : mul x (elem (n + 1) 0 p.val z) = x + fun i k => if k = p then z * x i 0 else 0 := by
  rw [elem, WeightedShifting.mul_add, WeightedShifting.mul_one]
  funext i k
  simp [mul_apply, Fin.sum_univ_succ, Fin.val_inj, mul_comm]

variable [MeasurableSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}
theorem vanish {L t R : ℝ} {W : Mx (n + 1) F → ℂ} (hW : Partial μ ψ L t W) {q p : Fin (n + 1)} (hq : q.val + 1 = p.val) {c : Fin (n + 1) → F}
    (hc : ∀ i, p ≤ i → c i = 0) {z : F} (hz : ‖z‖ ≤ t) (hψ : ψ (z * c q) ≠ 1) (hR : ∀ i, ‖z * c i‖ ≤ R) (hL : 1 + R ≤ L) (b : F) :
    W (mul (col c) (elem (n + 1) 0 p.val b)) = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hq
  let N : Mx (n + 1) F := fun i k => if k = p then z * c i else 0
  have e1 : mul (mul (col c) (elem (n + 1) 0 p.val b)) (elem (n + 1) 0 p.val z) = mul (one + N) (mul (col c) (elem (n + 1) 0 p.val b)) := by
    rw [mul_elem, WeightedShifting.add_mul, WeightedShifting.one_mul, mul_elem]
    congr 1
    funext i k
    by_cases hk : k = p
    · simp [mul_apply, N, HoweGaussDecomposition.col, hk, hp, hp.symm, hc p le_rfl, WeightedShifting.one_apply]
    · simp [mul_apply, N, HoweGaussDecomposition.col, hk, hc p le_rfl, WeightedShifting.one_apply]
  have hu : Unipotent (one + N) := fun i k hk => by
    by_cases h : k = p
    · simp [N, WeightedShifting.one_apply, hc i (h ▸ hk)]
    · simp [N, WeightedShifting.one_apply, h]
  have hn : ‖one + N‖ ≤ L := (norm_add_le _ _).trans <| le_trans (add_le_add norm_one_le ((norm_le_iff ((norm_nonneg _).trans (hR 0))).2 fun i k => by
    simp only [N]
    split_ifs
    · exact hR i
    · simpa using (norm_nonneg _).trans (hR 0))) hL
  have ha : above (one + N) = z * c q := by
    unfold above
    rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
    · have : q ≠ p := by rintro rfl; omega
      simp [hq, N, WeightedShifting.one_apply, this]
    · intro k _ hk
      rw [if_neg fun h => hk (Fin.ext (by omega))]
    · simp
    · refine fun i _ hi => Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h
      · have h1 : i ≠ k := by rintro rfl; omega
        have h2 : k ≠ p := by rintro rfl; exact hi (Fin.ext (by omega))
        simp [N, WeightedShifting.one_apply, h1, h2]
      · rfl
    · simp
  have h1 := hW.level (elem (n + 1) 0 p.val z) ((norm_le_iff ((norm_nonneg _).trans hz)).2 fun i k => by
    simp only [elem, add_sub_cancel_left]
    split_ifs
    · exact hz
    · simpa using (norm_nonneg _).trans hz) (mul (col c) (elem (n + 1) 0 p.val b))
  rw [e1, hW.left _ _ hu hn, ha] at h1
  by_contra h0
  exact hψ (mul_right_cancel₀ h0 (by rw [h1, _root_.one_mul]))

theorem quot {x a : F} {t : ℝ} (ht : 0 < t) (h : ‖x‖ / t < ‖a‖) : ‖x / a‖ ≤ t ∧ x / a * a = x := by
  have ha : 0 < ‖a‖ := lt_of_le_of_lt (by positivity) h
  refine ⟨?_, div_mul_cancel₀ _ (norm_pos_iff.1 ha)⟩
  rw [norm_div, div_le_iff₀ ha, mul_comm]
  exact ((div_lt_iff₀ ht).1 h).le

theorem support (H : Basic (n + 1) μ ψ δ) {x : F} (hx : ψ x ≠ 1) (j : ℕ) (hj : j + 1 ≤ n) : ∀ t : ℝ, 0 < t → ∃ B : ℝ, ∀ W (c : Fin (n + 1) → F),
    (∀ i, j + 1 ≤ i.val → c i = 0) → Whittaker μ ψ t W → B < ‖c‖ → W (col c) = 0 := by
  revert hj
  have big (j : ℕ) (hj : j + 1 ≤ n) (t : ℝ) (ht : 0 < t) W (c : Fin (n + 1) → F) (hc : ∀ i, j + 1 ≤ i.val → c i = 0) (hW : Whittaker μ ψ t W)
      (h : ‖x‖ / t < ‖c ⟨j, by omega⟩‖) : W (col c) = 0 := by
    obtain ⟨h1, h2⟩ := quot ht h
    have := vanish (hW _) (q := ⟨j, by omega⟩) (p := ⟨j + 1, by omega⟩) rfl hc h1 (by rwa [h2]) (R := t * ‖c‖)
      (fun i => by rw [norm_mul]; exact mul_le_mul h1 (norm_le_pi_norm c i) (norm_nonneg _) ht.le) le_rfl 0
    rwa [elem_zero, WeightedShifting.mul_one] at this
  induction j with
  | zero =>
    refine fun hj t ht => ⟨‖x‖ / t, fun W c hc hW h => big 0 hj t ht W c hc hW (h.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_))⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact le_rfl
    · rw [hc i.succ (by simp)]; simp
  | succ j ih =>
    intro hj t ht
    set M := 1 + ‖x‖ / t with hM
    have hM0 : 0 < M := by positivity
    obtain ⟨B, hB⟩ := ih (by omega) (t / M ^ 2) (by positivity)
    refine ⟨B + ‖x‖ / t, fun W c hc hW h => ?_⟩
    let q : Fin (n + 1) := ⟨j + 1, by omega⟩
    by_cases hq : ‖x‖ / t < ‖c q‖
    · exact big _ hj t ht W c hc hW hq
    let d : Fin (n + 1) → F := Pi.single q (c q)
    have hd : ‖d‖ ≤ ‖x‖ / t := by simpa [d, Pi.norm_single] using hq
    have hd0 : d 0 = 0 := Pi.single_eq_of_ne (by simp [q, Fin.ext_iff]) _
    have hn (d : Fin (n + 1) → F) (hd : ‖d‖ ≤ ‖x‖ / t) : ‖col (Pi.single 0 1 + d)‖ ≤ M :=
      (norm_le_norm_add_norm_sub' _ one).trans (add_le_add norm_one_le ((norm_col_sub d).trans hd))
    have hi : mul (col (Pi.single 0 1 + d)) (col (Pi.single 0 1 + -d)) = one := by rw [col_mul_col _ _ (by simp [hd0]), add_neg_cancel_right, col_single]
    have hi' : WeightedShifting.inv (col (Pi.single 0 1 + d)) = col (Pi.single 0 1 + -d) := Matrix.inv_eq_right_inv (B := of (col (Pi.single 0 1 + -d))) (congrArg of hi)
    have := hB (right (col (Pi.single 0 1 + d)) W) (c - d) (fun i hi => ?_)
      (fun L => H.move' (Matrix.det_ne_zero_of_right_inverse (congrArg of hi)) ht ?_ (hW L)) ?_
    · rwa [right, col_mul_col _ _ hd0, sub_add_cancel] at this
    · by_cases h1 : i = q
      · simp [d, h1]
      · have : i.val ≠ j + 1 := fun h => h1 (Fin.ext h)
        simp [d, h1, hc i (by omega)]
    · rw [hi']
      refine le_trans (b := M * (t / M ^ 2) * M) ?_ (le_of_eq (by field_simp))
      have := hn d hd; have := hn (-d) (by simpa using hd)
      gcongr
    · have := norm_le_norm_add_norm_sub' c d
      linarith

end SupportLemmas
open HoweGaussDecomposition SupportLemmas in
theorem s_support (h1 : St_basic) : St_support := by
  intro F _ _ _ _ _ μ ψ δ n H hn j hj t ht
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, hx⟩ := H.exists_ne
  obtain ⟨B, hB⟩ := support (h1 F μ ψ δ _ H hn) hx j (by omega) t ht.1
  refine ⟨max B (max (1 + ‖x‖) (‖x‖ / t)), fun W c hW h => ?_, fun W a b hW h => ?_⟩
  · rw [firstCol_eq]
    refine hB W _ (fun i hi => dif_neg hi.not_gt) hW (((le_max_left _ _).trans_lt h).trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_))
    have := norm_le_pi_norm (pad (n + 1) c) ⟨i, by omega⟩
    simpa [pad, Nat.lt_succ_iff.1 i.2, i.2] using this
  · obtain ⟨h2, h3⟩ := quot ht.1 (((le_max_right _ _).trans (le_max_right _ _)).trans_lt h)
    rw [firstCol_eq]
    refine vanish hW (q := 0) (p := ⟨1, by omega⟩) rfl (fun i hi => dif_neg (not_lt.2 hi)) h2 (by simpa [pad, h3] using hx) (R := ‖x‖) (fun i => ?_)
      ((le_max_left _ _).trans (le_max_right _ _)) b
    unfold pad
    split_ifs
    · rw [Matrix.cons_val_fin_one, h3]
    · simp

end WeightedShifting
