import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelSpace.ThickPart
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.Walk
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.Gain
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.VolumeOfClass

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem reach_mono_radius {W : Submodule ℝ (Ten ℝ J (g + g))} {r r' : ℝ} {m : ℕ}
    {k k' : Mat ℝ (g + g)} (h : Reach W r' m k k') (hr : r' ≤ r) : Reach W r m k k' := by
  obtain ⟨c, h0, hm, hs⟩ := h
  refine ⟨c, h0, hm, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, T, hT, h4, h5⟩ := hs i hi
  exact ⟨h1, h2, h3.trans hr, T, hT, h4.trans hr, h5⟩

theorem ev_add_left {S : Type} [CommRing S] (w w' : Ten S J n) (T : Mat S n) :
    ev (w + w') T = ev w T + ev w' T := by
  funext I; simp [ev, add_mul, Finset.sum_add_distrib]

theorem ev_smul_left₂ {S : Type} [CommRing S] (a : S) (w : Ten S J n) (T : Mat S n) :
    ev (a • w) T = a • ev w T := by
  funext I; simp [ev, mul_assoc, Finset.mul_sum]

theorem ev_zero_left {S : Type} [CommRing S] (T : Mat S n) : ev (0 : Ten S J n) T = 0 := by
  funext I; simp [ev]

theorem mul_inv_mem_stabG_of_ev_eq {W : Submodule ℚ (Ten ℚ J (g + g))} {T : Type} {φ : T → Ten ℚ J (g + g)}
    (hφ : Submodule.span ℚ (Set.range φ) = W) {β β' : Mat ℚ (g + g)} (hβ : IsSymplecticMatrix β)
    (hβ' : IsSymplecticMatrix β') (h : ∀ t, ev (φ t) β = ev (φ t) β') : β * β'⁻¹ ∈ stabG W := by
  refine mem_stabilizerGroup_iff.2 ⟨hβ.mul hβ'.inv, fun w hw => ?_⟩
  have key : ∀ w ∈ Submodule.span ℚ (Set.range φ), ev w (β * β'⁻¹) = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      rw [← ev_mul, h t, ev_mul, symplectic_matrix_mul_inv_cancel hβ', ev_one]
    | zero => exact ev_zero_left _
    | add x y _ _ hx hy => rw [ev_add_left, hx, hy]
    | smul a x _ hx => rw [ev_smul_left₂, hx]
  have hw' : w ∈ Submodule.span ℚ (Set.range φ) := by rw [hφ]; exact hw
  rw [key w hw']; exact hw

theorem eq_of_den_of_nm_mul_inv_sub_one_lt {e : ℕ} {β β' : Mat ℚ (g + g)} (h : Den e β) (h' : Den e β')
    (hβ' : IsSymplecticMatrix β') (hs : nm (qr β * (qr β')⁻¹ - 1) * ((e : ℝ) * e) < 1) : β = β' := by
  obtain ⟨he, M, hM⟩ := h.mul (h'.inv hβ')
  have hq : qr β * (qr β')⁻¹ - 1 = qr (β * β'⁻¹ - 1) := by
    rw [← qr_inv, ← qr_mul]; ext i j
    by_cases hij : i = j <;> simp [qr, Matrix.sub_apply, Matrix.one_apply, hij]
  rw [hq] at hs
  have hD : β * β'⁻¹ = 1 := by
    ext i j
    have hMij : (M i j : ℚ) = ((e * e : ℕ) : ℚ) * (β * β'⁻¹) i j := by
      have := congrFun (congrFun hM i) j
      simpa [zq] using this
    set z : ℤ := M i j - (if i = j then ((e * e : ℕ) : ℤ) else 0) with hz
    have hzq : (z : ℚ) = ((e * e : ℕ) : ℚ) * (β * β'⁻¹ - 1) i j := by
      rw [hz, Matrix.sub_apply, Matrix.one_apply]; push_cast [hMij]; split_ifs <;> ring
    have hle : ‖(qr (β * β'⁻¹ - 1)) i j‖ ≤ nm (qr (β * β'⁻¹ - 1)) := norm_entry_le_matrixNorm₂ _ i j
    have hzr : |(z : ℝ)| < 1 := by
      have h1 : (z : ℝ) = ((e : ℝ) * e) * (((β * β'⁻¹ - 1) i j : ℚ) : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hzq
        push_cast at this ⊢; exact this
      rw [h1, abs_mul, abs_of_nonneg (by positivity)]
      have h2 : |(((β * β'⁻¹ - 1) i j : ℚ) : ℝ)| ≤ nm (qr (β * β'⁻¹ - 1)) := by
        simpa [qr, Real.norm_eq_abs] using hle
      calc (e : ℝ) * e * |(((β * β'⁻¹ - 1) i j : ℚ) : ℝ)|
          ≤ (e : ℝ) * e * nm (qr (β * β'⁻¹ - 1)) := by gcongr
        _ = nm (qr (β * β'⁻¹ - 1)) * ((e : ℝ) * e) := by ring
        _ < 1 := hs
    have hz0 : z = 0 := by
      have : |z| < 1 := by exact_mod_cast hzr
      exact Int.abs_lt_one_iff.1 this
    have hee : ((e * e : ℕ) : ℚ) ≠ 0 := by exact_mod_cast he
    have h3 : (β * β'⁻¹ - 1) i j = 0 := by
      rw [hz0] at hzq
      rcases mul_eq_zero.1 hzq.symm with h4 | h4
      · exact absurd h4 hee
      · exact h4
    have h5 := congrArg (fun q => q + (1 : Mat ℚ (g + g)) i j) h3
    simpa [Matrix.sub_apply] using h5
  calc β = β * β'⁻¹ * β' := by rw [mul_assoc, symplectic_matrix_inv_mul_cancel hβ', mul_one]
    _ = β' := by rw [hD, one_mul]

theorem matrixNorm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → Mat ℝ n) :
    nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nm_add _ _).trans (by linarith)

theorem matrixNorm_mul_inv_sub_one_le {M M' : Mat ℝ n} (h : M' * M'⁻¹ = 1) :
    nm (M * M'⁻¹ - 1) ≤ nm (M - M') * nm M'⁻¹ := by
  have : M * M'⁻¹ - 1 = (M - M') * M'⁻¹ := by rw [sub_mul, h]
  rw [this]; exact matrixNorm_mul_le₄ _ _

theorem matrixNorm_le_of_abs_entry_le {X : Mat ℝ n} {η : ℝ} (h : ∀ i j, |X i j| ≤ η) :
    nm X ≤ n * n * η := by
  unfold nm
  calc ∑ i, ∑ j, ‖X i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, η :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]; exact h i j
    _ = n * n * η := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem abs_sub_le_of_floor_div_eq {x x' η : ℝ} (hη : 0 < η) (h : ⌊x / η⌋ = ⌊x' / η⌋) :
    |x - x'| ≤ η := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at this
  exact this.le

theorem exists_many_values_in_fiber_of_lt_measure {X V F : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (S : Set X) (E : Finset ℕ)
    (Fl : Finset F) (e : X → ℕ) (val : X → V) (fl : X → F) (hE : ∀ y ∈ S, e y ∈ E)
    (hF : ∀ y ∈ S, fl y ∈ Fl) (Q : ENNReal)
    (hQ : ∀ e0 v f, μ {y | y ∈ S ∧ e y = e0 ∧ val y = v ∧ fl y = f} ≤ Q) (N : ℕ)
    (hlt : ((E.card : ENNReal) * N * Fl.card) * Q < μ S) :
    ∃ e0 ∈ E, ∃ Vs : Finset V, N ≤ Vs.card ∧ ∀ v ∈ Vs, ∃ y ∈ S, e y = e0 ∧ val y = v := by
  classical
  by_contra hne
  push_neg at hne
  have hfin : ∀ e0 ∈ E, ∃ Vs : Finset V, Vs.card < N ∧ ∀ y ∈ S, e y = e0 → val y ∈ Vs := by
    intro e0 he0
    have hA : (val '' {y | y ∈ S ∧ e y = e0}).Finite := by
      by_contra hinf
      obtain ⟨t, htA, htc⟩ := Set.Infinite.exists_subset_card_eq hinf N
      obtain ⟨v, hv, hv'⟩ := hne e0 he0 t htc.ge
      obtain ⟨y, ⟨hyS, hye⟩, hyv⟩ := htA hv
      exact hv' y hyS hye hyv
    refine ⟨hA.toFinset, ?_, fun y hy hye => hA.mem_toFinset.2 ⟨y, ⟨hy, hye⟩, rfl⟩⟩
    by_contra hge
    push_neg at hge
    obtain ⟨v, hv, hv'⟩ := hne e0 he0 hA.toFinset hge
    obtain ⟨y, ⟨hyS, hye⟩, hyv⟩ := hA.mem_toFinset.1 hv
    exact hv' y hyS hye hyv
  choose! Vs hVs hVm using hfin
  have hsub : S ⊆ ⋃ e0 ∈ E, ⋃ v ∈ Vs e0, ⋃ f ∈ Fl,
      {y | y ∈ S ∧ e y = e0 ∧ val y = v ∧ fl y = f} := by
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨e y, hE y hy, val y, hVm _ (hE y hy) y hy rfl, fl y, hF y hy, hy, rfl, rfl, rfl⟩
  have hle : μ S ≤ ((E.card : ENNReal) * N * Fl.card) * Q := by
    calc μ S ≤ μ (⋃ e0 ∈ E, ⋃ v ∈ Vs e0, ⋃ f ∈ Fl,
          {y | y ∈ S ∧ e y = e0 ∧ val y = v ∧ fl y = f}) := MeasureTheory.measure_mono hsub
      _ ≤ ∑ e0 ∈ E, ∑ v ∈ Vs e0, ∑ f ∈ Fl,
          μ {y | y ∈ S ∧ e y = e0 ∧ val y = v ∧ fl y = f} := by
        refine (MeasureTheory.measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun e0 _ => ?_)
        refine (MeasureTheory.measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun v _ => ?_)
        exact MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ e0 ∈ E, ∑ _v ∈ Vs e0, ∑ _f ∈ Fl, Q :=
        Finset.sum_le_sum fun e0 _ => Finset.sum_le_sum fun v _ =>
          Finset.sum_le_sum fun f _ => hQ _ _ _
      _ ≤ ∑ _e0 ∈ E, ((N : ENNReal) * Fl.card) * Q := by
        refine Finset.sum_le_sum fun e0 he0 => ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← mul_assoc]
        gcongr
        exact_mod_cast (hVs e0 he0).le
      _ = ((E.card : ENNReal) * N * Fl.card) * Q := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
  exact absurd hle (not_le.2 hlt)

theorem exists_mul_pow_mul_exp_neg_le_half (K₀ a : ℝ) (ha : 0 < a) (K₁ : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    K₀ * (m : ℝ) ^ K₁ * Real.exp (-(a * m)) ≤ 1 / 2 := by
  have h := isLittleO_pow_exp_pos_mul_atTop K₁ ha
  have hb := h.bound (c := 1 / (2 * (|K₀| + 1))) (by positivity)
  have hb' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hb'
  refine ⟨M, fun m hm => ?_⟩
  have h1 := hM m hm
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, abs_of_pos (Real.exp_pos _)] at h1
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ K₁ := by positivity
  have e1 : K₀ * (m : ℝ) ^ K₁ ≤ |K₀| * (1 / (2 * (|K₀| + 1)) * Real.exp (a * m)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K₀) hx).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  calc K₀ * (m : ℝ) ^ K₁ * Real.exp (-(a * m))
      ≤ |K₀| * (1 / (2 * (|K₀| + 1)) * Real.exp (a * m)) * Real.exp (-(a * m)) :=
        mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
    _ = |K₀| * (1 / (2 * (|K₀| + 1))) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith [abs_nonneg K₀]

end MumfordTateTateForms
