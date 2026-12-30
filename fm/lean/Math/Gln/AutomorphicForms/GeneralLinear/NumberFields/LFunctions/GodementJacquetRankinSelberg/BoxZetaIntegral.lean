import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.BoxMeasure

open Matrix hiding col
open MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.BoxZetaIntegral
open HoweGaussDecomposition
variable {F : Type} [NormedField F] {n : ℕ} {δ e : Fˣ}

theorem radius_mono (h : ‖e.val‖ ^ 2 ≤ ‖δ.val‖) {d d' : ℤ} (hd : d ≤ d') : radius δ e d ≤ radius δ e d' :=
  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ((one_le_div (pow_pos (norm_pos_iff.2 e.ne_zero) 2)).2 h) hd) (norm_nonneg _)

theorem keeps [IsUltrametricDist F] (he : ‖e.val‖ < 1) {u : Mx n F} (hu : Howe δ e u) {a : ℤ} {c : Fin n → F} (hc : ∀ i, ‖c i‖ ≤ radius δ e (a - i.val)) (i : Fin n) :
    ‖(of u *ᵥ c) i‖ ≤ radius δ e (a - i.val) := by
  have e1 : (of u *ᵥ c) i = ∑ l, (u - one : Mx n F) i l * c l + c i := by
    simp [mulVec, dotProduct, _root_.sub_mul, WeightedShifting.one_apply]
  rw [e1]
  exact add_le ((sum_mul_le (hu i) hc).trans (mul_le_of_le_one_left (radius_pos _).le he.le)) (hc i)

theorem factor {u b x : Mx (n + 1) F} {c : Fin (n + 1) → F} (hu : Unipotent u) (hb : ∀ i k, i < k → b i k = 0) (h0 : ∀ i, mul u b i 0 = one i 0)
    (h1 : ∀ i, x i 0 = (of u *ᵥ c) i) (h2 : ∀ i (k : Fin n), x i k.succ = mul u b i k.succ) : x = mul (mul u (col c)) b := by
  have hd : (of u).det ≠ 0 := by simp [hu.det]
  have hu0 (i) : u i 0 = one i 0 := by rw [hu i 0 (Fin.zero_le _), WeightedShifting.one_apply]
  have hb0 (i) : b i 0 = one i 0 := by
    rw [← WeightedShifting.one_mul b, ← WeightedShifting.inv_mul hd, WeightedShifting.mul_assoc, mul_apply, mul_apply]
    simp only [h0, hu0]
  funext i k
  rw [mul_col, mul_apply]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp [h1, hb0, WeightedShifting.one_apply]
  · simp [h2, mul_apply, Fin.sum_univ_succ, hb 0 k.succ k.succ_pos]

end BoxZetaIntegral
open HoweGaussDecomposition BoxZetaIntegral in
theorem s_box (h1 : St_basic) (h3 : St_gauss) (h4 : St_support) (h5 : St_transform) : St_box := by
  intro F _ _ _ _ _ μ ψ δ n H hn j hj t ht
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have l1 (k : Fin (j + 1)) : k.val < n + 1 := by omega
  have l2 (k : Fin (n + 1 - 1 - j)) : j + 1 + k.val < n + 1 := by omega
  have HB := h1 F μ ψ δ _ H hn
  obtain ⟨B, hB, hB'⟩ := h4 F μ ψ δ _ H hn j hj t ht
  have hδ := norm_pos_iff.2 δ.ne_zero
  have hM : 0 < max 1 B := lt_max_of_lt_left one_pos
  refine ⟨min t (‖δ.val‖ / max 1 B), lt_min ht.1 (by positivity), fun e he => ⟨max B (1 + radius δ e n), fun W hW => ?_⟩⟩
  have he0 := norm_pos_iff.2 e.ne_zero
  have het : ‖e.val‖ ≤ t := he.trans (min_le_left _ _)
  have he1 := het.trans_lt ht.2
  have heB : ‖e.val‖ * max 1 B ≤ ‖δ.val‖ := (le_div_iff₀ hM).1 (he.trans (min_le_right _ _))
  have he2 : ‖e.val‖ ^ 2 ≤ ‖δ.val‖ := by
    rw [sq]; exact (mul_le_mul_of_nonneg_left (he1.le.trans (le_max_left _ _)) he0.le).trans heB
  have small {d : ℤ} (hd : d ≤ 0) : radius δ e d ≤ t := (radius_mono he2 hd).trans (radius_zero.trans_le het)
  have large {d : ℤ} (hd : 1 ≤ d) : B ≤ radius δ e d :=
    (le_max_right 1 B).trans ((le_of_mul_le_mul_left (heB.trans_eq radius_one.symm) he0).trans (radius_mono he2 hd))
  have hP : Partial μ ψ (max B (1 + radius δ e n)) t W := hW.elim (fun h => h _) (·.2)
  have hz (c : Fin (j + 1) → F) (hc : B < ‖c‖) : W (firstCol (n + 1) c) = 0 := by
    rcases hW with hW | ⟨rfl, -⟩
    · exact hB W c hW hc
    · have e1 : c = ![c 0] := by funext i; fin_cases i; rfl
      have := hB' W (c 0) 0 (hP.mono (le_max_left _ _) le_rfl) (hc.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by fin_cases i; exact le_rfl))
      rwa [elem_zero, WeightedShifting.mul_one, ← e1] at this
  have := H.haar
  have hv (m) : SigmaFinite (vec μ m) := by unfold vec; infer_instance
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ∏ d ∈ Finset.range (n + 1 - 1 - j), radius δ e (-d) / √‖δ.val‖ := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := hκ ▸ (Finset.prod_pos fun _ _ => div_pos (radius_pos _) (Real.sqrt_pos.2 hδ)).ne'
  let G : (Fin (n + 1) → F) → ℂ := fun c => if ∀ i, ‖c i‖ ≤ radius δ e (j + 1 - i.val) then W (col c) / κ else 0
  obtain ⟨T, hT, eT⟩ := split_mat HB
  have hi := (h5 F μ ψ δ _ H hn e j (n - 1 - j) (by omega)).1.integrable_mul hP.int
  let Y : Set (Fin n → Fin (n + 1) → F) := Set.univ.pi fun k => Set.univ.pi fun i => Metric.closedBall (one i k.succ) (radius δ e (k.succ.val - i.val))
  have hY : (Measure.pi fun _ => vec μ (n + 1)).real Y = 1 := by
    rw [← prod_vol (δ := δ) (e := e) n]
    simp only [Measure.real, Y, vec, Measure.pi_pi, ENNReal.toReal_prod, real_ball H]
  have hbox (c y) : InBox δ e j (T (c, y)) ↔ (∀ i, ‖c i‖ ≤ radius δ e (j + 1 - i.val)) ∧ y ∈ Y := by
    simp only [InBox, Y, Set.mem_univ_pi, mem_closedBall_iff_norm]
    refine ⟨fun h => ⟨fun i => by simpa [eT] using h i 0, fun k i => by simpa [eT] using h i k.succ⟩, fun h i k => ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · simpa [eT] using h.1 i
    · simpa [eT] using h.2 k i
  obtain ⟨a1, a2⟩ := slice (g := G) ((hT.integrable_comp_emb T.measurableEmbedding).2 hi) (S := Y)
    (MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_closedBall) (by simp [hY]) (fun y hy c => by simp [box, hbox, hy]) fun y hy => by
      obtain ⟨u, b, hu, hu', hu'', hb, hb', e1, e2⟩ := h3 F μ ψ δ _ H hn e (T (fun i => one i 0, y)) he1 fun i k => by
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · simpa [eT] using (radius_pos _).le
        · simpa [eT, dist_eq_norm] using hy k trivial i trivial
      obtain ⟨S, hS, eS⟩ := lin_equiv HB hu.det
      refine ⟨S, hS, fun c => ?_⟩
      have hc : (∀ i, ‖S c i‖ ≤ radius δ e (j + 1 - i.val)) ↔ ∀ i, ‖c i‖ ≤ radius δ e (j + 1 - i.val) := by
        rw [eS]
        refine ⟨fun h => ?_, keeps he1 hu'⟩
        simpa [Matrix.nonsing_inv_mul, hu.det] using keeps he1 hu'' h
      have e3 : above (T (S c, y)) = above (T (fun i => one i 0, y)) := by
        simp [above, Fin.sum_univ_succ (n := n) fun k => ite (_ = k.val) _ _, eT]
      have e4 : W (T (S c, y)) = ψ (above u) * W (col c) := by
        rw [factor (x := T (S c, y)) (c := c) hu hb' (by simp [← e1, eT]) (by simp [eT, eS]) (by simp [← e1, eT]), hP.level, hP.left _ _ hu]
        · refine le_trans ((norm_le_norm_add_norm_sub' _ one).trans (add_le_add norm_one_le ((norm_le_iff (radius_pos _).le).2 fun i k => ?_))) (le_max_right _ _)
          exact (hu' i k).trans (radius_mono he2 (by omega))
        · refine (norm_le_iff ht.1.le).2 fun i k => ?_
          by_cases hik : i < k
          · simp [hb' i k hik, WeightedShifting.one_apply, hik.ne, ht.1.le]
          · exact (hb i k).trans (small (by omega))
      simp only [Function.comp_apply, box, hbox, hy, and_true, hc, G, ← hκ, e3, e4, ← e2]
      split_ifs
      · rw [div_mul_eq_mul_div, ← _root_.mul_assoc, ← AddChar.map_add_eq_mul]; simp
      · simp
  obtain ⟨R, hR, eR⟩ := split_vec (μ := μ) (show n + 1 = (j + 1) + (n + 1 - 1 - j) by omega)
  let D : Set (Fin (n + 1 - 1 - j) → F) := Set.univ.pi fun i => Metric.closedBall 0 (radius δ e (-i.val))
  have hD : (vec μ _).real D = κ := by
    rw [hκ, Finset.prod_range]
    simp only [Measure.real, D, vec, Measure.pi_pi, ENNReal.toReal_prod, real_ball H]
  have cases (i : Fin (n + 1)) : (∃ k : Fin (j + 1), i = ⟨k, l1 k⟩) ∨ ∃ k : Fin (n + 1 - 1 - j), i = ⟨j + 1 + k, l2 k⟩ := by
    by_cases h : i.val < j + 1
    · exact .inl ⟨⟨i, h⟩, rfl⟩
    · exact .inr ⟨⟨i - (j + 1), by omega⟩, Fin.ext (by simp only; omega)⟩
  have hr (k : ℕ) : (j + 1 - (j + 1 + k : ℕ) : ℤ) = -k := by omega
  obtain ⟨b1, b2⟩ := slice (g := fun c => W (firstCol (n + 1) c) / κ) ((hR.integrable_comp_emb R.measurableEmbedding).2 a1) (S := D)
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall) (hD ▸ hκ0)
    (fun y hy c => if_neg fun h => hy fun k _ => by
      have := h ⟨j + 1 + k, l2 k⟩
      rwa [(eR c y).2, hr, ← mem_closedBall_zero_iff] at this)
    fun y hy => ⟨.refl _, .id _, fun c => by
      have hy' (k) : ‖y k‖ ≤ radius δ e (-k.val) := mem_closedBall_zero_iff.1 (hy k trivial)
      have hp (k : Fin (j + 1)) : (R (c, y) - pad (n + 1) c) ⟨k, l1 k⟩ = 0 := by rw [Pi.sub_apply, (eR c y).1, pad, dif_pos k.2, sub_self]
      show G (R (c, y)) = _
      simp only [G]
      split_ifs with h
      · rw [firstCol_eq, ← hP.level (col (Pi.single 0 1 + (R (c, y) - pad (n + 1) c))) ?_ (col (pad _ c)), col_mul_col _ _ (hp 0), add_sub_cancel]
        refine (norm_col_sub _).trans ((pi_norm_le_iff_of_nonneg ht.1.le).2 fun i => ?_)
        rcases cases i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [hp, norm_zero]; exact ht.1.le
        · rw [Pi.sub_apply, (eR c y).2, pad, dif_neg (by simp only; omega), sub_zero]
          exact (hy' k).trans (small (by omega))
      · rw [hz, zero_div]
        by_contra! h'
        refine h fun i => ?_
        rcases cases i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [(eR c y).1]
          exact ((norm_le_pi_norm c k).trans h').trans (large (by simp only; omega))
        · rw [(eR c y).2, hr]; exact hy' k⟩
  have hκ1 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0
  refine ⟨(b1.mul_const κ).congr (.of_forall fun c => div_mul_cancel₀ _ hκ1), ?_⟩
  rw [hD, integral_div, mul_div_cancel₀ _ hκ1] at b2
  rw [hY, Complex.ofReal_one, _root_.one_mul, ← hR.integral_comp'] at a2
  exact ((hT.integral_comp' _).symm.trans a2).trans b2

end WeightedShifting
