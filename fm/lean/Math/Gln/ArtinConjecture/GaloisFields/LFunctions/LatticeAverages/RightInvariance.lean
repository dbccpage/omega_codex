import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.Balls
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_iter
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n r : ℕ}

def AveragedInvarianceShape (r c : ℕ) (δ P R : ℝ) (X : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∀ i j : Fin n, (r ≤ i.val → i.val < c → X i j = 0) ∧ (i.val < r → j.val < r → ‖X i j‖ ≤ δ / P) ∧
    (c ≤ i.val → j.val < r → ‖X i j‖ ≤ δ / (R * P)) ∧ (i.val = c → ‖X i j‖ ≤ δ / R) ∧ ‖X i j‖ ≤ δ

def Pre (r c : ℕ) (δ P R : ℝ) (X : Matrix (Fin n) (Fin n) x.K) : Prop :=
  ∀ i j : Fin n, (r ≤ i.val → i.val < c → X i j = 0) ∧ (i.val < r → j.val < r → ‖X i j‖ ≤ δ / P) ∧
    (c ≤ i.val → j.val < r → ‖X i j‖ ≤ δ / (R * P)) ∧ ‖X i j‖ ≤ δ

theorem shp_of_pre {c₀ c : ℕ} (h₀ : r ≤ c₀) (hc : c₀ < c) {δ P R₀ R : ℝ} (hδ : 0 ≤ δ) (hP : 0 < P) (hR₀ : 0 < R₀)
    (hR : R₀ ≤ R) {X : Matrix (Fin n) (Fin n) x.K} (h : Pre r c δ P R X) : AveragedInvarianceShape r c₀ δ P R₀ X := by
  intro i j
  obtain ⟨a, b, e, f⟩ := h i j
  refine ⟨fun u v => a u (v.trans hc), b, fun u v => ?_, fun u => ?_, f⟩
  · by_cases hi : i.val < c
    · rw [a (h₀.trans u) hi, norm_zero]; positivity
    · exact (e (not_lt.1 hi) v).trans (div_le_div_of_nonneg_left hδ (mul_pos hR₀ hP) (mul_le_mul_of_nonneg_right hR hP.le))
  · rw [a (by omega) (by omega), norm_zero]
    positivity

theorem sum_Y (hrn : r ≤ n) (M : Matrix (Fin n) (Fin n) x.K) (c : ℕ) (z : Fin r → x.K) (i j : Fin n) :
    (M * ColumnBlockMatrix₂ n c z) i j = if j.val = c then ∑ t : Fin r, M i (Fin.castLE hrn t) * z t else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · refine (Fintype.sum_of_injective (Fin.castLE hrn) (Fin.castLE_injective hrn) _ _ (fun t ht => ?_) fun s => ?_).symm
    · have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
      simp [ColumnBlockMatrix₂, this]
    · simp [ColumnBlockMatrix₂, hj]
  · exact Finset.sum_eq_zero fun t _ => by simp [ColumnBlockMatrix₂, hj]

theorem Y_mul (c : Fin n) (z : Fin r → x.K) (M : Matrix (Fin n) (Fin n) x.K) (i j : Fin n) :
    (ColumnBlockMatrix₂ n c.val z * M) i j = if h : i.val < r then z ⟨i.val, h⟩ * M c j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single c]
    · simp [ColumnBlockMatrix₂, hi]
    · exact fun t _ ht => by simp [ColumnBlockMatrix₂, Fin.val_ne_of_ne ht]
    · simp
  · exact Finset.sum_eq_zero fun t _ => by simp [ColumnBlockMatrix₂, hi]

theorem columnNilpotent_neg (c : ℕ) (z : Fin r → x.K) : ColumnBlockMatrix₂ n c (-z) = -ColumnBlockMatrix₂ n c z := by
  refine Matrix.ext fun i j => ?_
  simp only [ColumnBlockMatrix₂, Matrix.of_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

theorem Cu_inv_eq_Cu_neg {c : ℕ} (hc : r ≤ c) (z : Fin r → x.K) : (ColumnBlockUnipotent n hc z)⁻¹ = ColumnBlockUnipotent n hc (-z) := by
  apply Units.ext
  show 1 - ColumnBlockMatrix₂ n c z = 1 + ColumnBlockMatrix₂ n c (-z)
  rw [columnNilpotent_neg, sub_eq_add_neg]

theorem Cu_add_eq_mul {c : ℕ} (hc : r ≤ c) (z w : Fin r → x.K) : ColumnBlockUnipotent n hc (z + w) = ColumnBlockUnipotent n hc z * ColumnBlockUnipotent n hc w := by
  apply Units.ext
  rw [Units.val_mul, Cu_val_eq_one_add_Ym, Cu_val_eq_one_add_Ym, Cu_val_eq_one_add_Ym]
  have e : ColumnBlockMatrix₂ n c (z + w) = ColumnBlockMatrix₂ n c z + ColumnBlockMatrix₂ n c w := by
    refine Matrix.ext fun i j => ?_
    simp only [ColumnBlockMatrix₂, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  simp [e, add_mul, mul_add, columnBlockMatrix_mul_eq_zero hc]
  abel

theorem norm_mul_le' {a b : x.K} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hA : 0 ≤ A) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hA

theorem pre_Cu_sub_one_of_norm_le {c : Fin n} (hc : r ≤ c.val) {δ P R : ℝ} (hδ : 0 ≤ δ) (hP : 0 < P) (hR : 0 < R) {w : Fin r → x.K}
    (hw : ‖w‖ ≤ δ) : Pre r c.val δ P R ((ColumnBlockUnipotent n hc w).val - 1) := by
  intro i j
  have e : (ColumnBlockUnipotent n hc w).val - 1 = ColumnBlockMatrix₂ n c.val w := by rw [Cu_val_eq_one_add_Ym, add_sub_cancel_left]
  rw [e]
  simp only [ColumnBlockMatrix₂, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun u _ => absurd h.2 (by omega), fun _ u => absurd u (by omega),
      fun u => absurd h.2 (by omega), (norm_le_pi_norm w _).trans hw⟩
  · simp only [norm_zero]
    exact ⟨fun _ _ => trivial, fun _ _ => by positivity, fun _ _ => by positivity, hδ⟩

set_option maxHeartbeats 800000 in
theorem inv_step (D : LocalCorrespondence.Ms x) {c : Fin n} (hc : r ≤ c.val) {δ P R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hP : 1 ≤ P)
    (hR : P ≤ R) {F : x.G n → ℂ}
    (hF : ∀ g h : x.G n, Pre r c.val δ P R (h.val - 1) → F (g * h) = F g)
    {φ : (Fin r → x.K) → ℂ} (hφ : ∀ z w, ‖w‖ ≤ δ * R / P → φ (z + w) = φ z) (g h : x.G n)
    (hh : AveragedInvarianceShape r c.val δ P R (h.val - 1)) :
    ∫ z in VectorClosedBall x r R, φ z * F (g * h * ColumnBlockUnipotent n hc z) ∂mu D (Fin r) =
      ∫ z in VectorClosedBall x r R, φ z * F (g * ColumnBlockUnipotent n hc z) ∂mu D (Fin r) := by
  have hrn : r ≤ n := hc.trans c.isLt.le
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hR0 : 0 < R := hP0.trans_le hR
  have hR1 : 1 ≤ R := hP.trans hR
  have hRP : 1 ≤ R / P := (one_le_div hP0).2 hR
  have hδR : δ ≤ δ * R / P := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_right hδ.le hRP
  have hδRR : δ * R / P ≤ R := by
    rw [div_le_iff₀ hP0, mul_comm]
    exact mul_le_mul_of_nonneg_left (hδ1.le.trans hP) hR0.le
  obtain ⟨X, hX⟩ : ∃ X, h.val - 1 = X := ⟨_, rfl⟩
  rw [hX] at hh
  have hv : h.val = 1 + X := by rw [← hX, add_sub_cancel]
  let p : Fin r → Fin n := Fin.castLE hrn
  let d : (Fin r → x.K) → x.K := fun z => 1 + X c c + ∑ t, X c (p t) * z t
  let N : (Fin r → x.K) → Fin r → x.K := fun z a => z a + X (p a) c + ∑ t, X (p a) (p t) * z t
  let T : (Fin r → x.K) → Fin r → x.K := fun z a => N z a / d z
  have bnd : ∀ z ∈ VectorClosedBall x r R, ∀ i : Fin n, (r ≤ i.val → c.val ≤ i.val) → ∀ t,
      ‖X i (p t) * z t‖ ≤ δ * R / P := by
    intro z hz i hi t
    have hz' := (mem_vectorClosedBall hR0.le).1 hz t
    by_cases h1 : i.val < r
    · refine (norm_mul_le' ((hh i (p t)).2.1 h1 t.isLt) hz' (by positivity)).trans (le_of_eq ?_)
      ring
    · refine (norm_mul_le' ((hh i (p t)).2.2.1 (hi (not_lt.1 h1)) t.isLt) hz' (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hP0 (le_mul_of_one_le_left hP0.le hR1)
  have bndc : ∀ z ∈ VectorClosedBall x r R, ∀ i : Fin n, c.val ≤ i.val → ‖∑ t, X i (p t) * z t‖ ≤ δ / P := by
    intro z hz i hi
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    refine (norm_mul_le' ((hh i (p t)).2.2.1 hi t.isLt) ((mem_vectorClosedBall hR0.le).1 hz t) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hd1 : ∀ z ∈ VectorClosedBall x r R, ‖d z - 1‖ ≤ δ / P := fun z hz => by
    have e : d z - 1 = X c c + ∑ t, X c (p t) * z t := by simp only [d]; ring
    rw [e]
    exact SymplecticTransfer.norm_add_le_of_le_local (((hh c c).2.2.2.1 rfl).trans (div_le_div_of_nonneg_left hδ.le hP0 hR)) (bndc z hz c le_rfl)
  have hdlt : δ / P < 1 := (div_le_self hδ.le hP).trans_lt hδ1
  have hd : ∀ z ∈ VectorClosedBall x r R, ‖d z‖ = 1 := fun z hz => by
    have h1 : ‖d z - 1‖ < ‖(1 : x.K)‖ := by rw [norm_one]; exact (hd1 z hz).trans_lt hdlt
    calc ‖d z‖ = ‖(1 : x.K) + (d z - 1)‖ := by rw [add_sub_cancel]
      _ = max ‖(1 : x.K)‖ ‖d z - 1‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne'
      _ = 1 := by rw [max_eq_left h1.le, norm_one]
  have hdne : ∀ z ∈ VectorClosedBall x r R, d z ≠ 0 := fun z hz e => by simpa [e] using hd z hz
  have hN : ∀ z ∈ VectorClosedBall x r R, ∀ a, ‖N z a - z a‖ ≤ δ * R / P := fun z hz a => by
    have e : N z a - z a = X (p a) c + ∑ t, X (p a) (p t) * z t := by simp only [N]; ring
    rw [e]
    exact SymplecticTransfer.norm_add_le_of_le_local ((hh _ _).2.2.2.2.trans hδR) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) fun t _ => bnd z hz (p a) (fun u => absurd a.isLt (not_lt.2 u)) t)
  have hTz : ∀ z ∈ VectorClosedBall x r R, ‖T z - z‖ ≤ δ * R / P := fun z hz => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have e : (T z - z) a = ((N z a - z a) - z a * (d z - 1)) / d z := by
      have := hdne z hz
      simp only [T, Pi.sub_apply]
      field_simp
      ring
    rw [e, norm_div, hd z hz, div_one]
    refine SymplecticTransfer.norm_sub_le_of_le_local (hN z hz a) ((norm_mul_le' ((mem_vectorClosedBall hR0.le).1 hz a) (hd1 z hz) hR0.le).trans (le_of_eq ?_))
    ring
  have hTB : ∀ z ∈ VectorClosedBall x r R, T z ∈ VectorClosedBall x r R := fun z hz => by
    refine (mem_vectorClosedBall hR0.le).2 fun a => ?_
    have := SymplecticTransfer.norm_add_le_of_le_local (((norm_le_pi_norm (T z - z) a).trans (hTz z hz)).trans hδRR) ((mem_vectorClosedBall hR0.le).1 hz a)
    simpa using this
  have hiso : ∀ z ∈ VectorClosedBall x r R, ∀ w ∈ VectorClosedBall x r R, ‖T z - T w‖ = ‖z - w‖ := by
    intro z hz w hw
    set m := ‖z - w‖ with hm
    rcases eq_or_ne z w with rfl | hne
    · simp [hm]
    have hm0 : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hsum : ∀ (i : Fin n) (B : ℝ), 0 ≤ B → (∀ t, ‖X i (p t)‖ ≤ B) →
        ‖∑ t, X i (p t) * (z t - w t)‖ ≤ B * m := fun i B hB hb =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ =>
        norm_mul_le' (hb t) (norm_le_pi_norm (z - w) t) hB
    have key : ‖(T z - T w) - (z - w)‖ ≤ δ * m := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
      have e : ((T z - T w) - (z - w)) a = ((∑ t, X (p a) (p t) * (z t - w t)) * d w +
          (z a - w a) * d w * (1 - d z) - N w a * ∑ t, X c (p t) * (z t - w t)) / (d z * d w) := by
        have e1 : (∑ t, X (p a) (p t) * (z t - w t)) = (N z a - z a) - (N w a - w a) := by
          simp only [N, mul_sub, Finset.sum_sub_distrib]; ring
        have e2 : (∑ t, X c (p t) * (z t - w t)) = d z - d w := by
          simp only [d, mul_sub, Finset.sum_sub_distrib]; ring
        have := hdne z hz
        have := hdne w hw
        rw [e1, e2]
        simp only [T, Pi.sub_apply]
        field_simp
        ring
      rw [e, norm_div, norm_mul, hd z hz, hd w hw, one_mul, div_one]
      refine SymplecticTransfer.norm_sub_le_of_le_local (SymplecticTransfer.norm_add_le_of_le_local ?_ ?_) ?_
      · rw [norm_mul, hd w hw, mul_one]
        exact hsum _ δ hδ.le fun t => (hh _ _).2.2.2.2
      · rw [norm_mul, norm_mul, hd w hw, mul_one, norm_sub_rev (1 : x.K) (d z), mul_comm δ]
        exact mul_le_mul (norm_le_pi_norm (z - w) a) ((hd1 z hz).trans (div_le_self hδ.le hP)) (norm_nonneg _) hm0.le
      · have hNw : ‖N w a‖ ≤ R := by
          have := SymplecticTransfer.norm_add_le_of_le_local ((hN w hw a).trans hδRR) ((mem_vectorClosedBall hR0.le).1 hw a)
          simpa using this
        refine (norm_mul_le' hNw (hsum c (δ / (R * P)) (by positivity) fun t => (hh _ _).2.2.1 le_rfl t.isLt)
          hR0.le).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hm0.le
        rw [show R * (δ / (R * P)) = δ / P by field_simp]
        exact div_le_self hδ.le hP
    have hlt : ‖(T z - T w) - (z - w)‖ < ‖z - w‖ := key.trans_lt (mul_lt_of_lt_one_left hm0 hδ1)
    calc ‖T z - T w‖ = ‖(z - w) + ((T z - T w) - (z - w))‖ := by rw [add_sub_cancel]
      _ = max ‖z - w‖ ‖(T z - T w) - (z - w)‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
      _ = m := max_eq_left hlt.le
  have hmove : ∀ z ∈ VectorClosedBall x r R, F (g * h * ColumnBlockUnipotent n hc z) = F (g * ColumnBlockUnipotent n hc (T z)) := by
    intro z hz
    let h' : x.G n := (ColumnBlockUnipotent n hc (T z))⁻¹ * h * ColumnBlockUnipotent n hc z
    have eh : g * h * ColumnBlockUnipotent n hc z = g * ColumnBlockUnipotent n hc (T z) * h' := by simp only [h']; group
    rw [eh]
    apply hF
    obtain ⟨M, hM⟩ : ∃ M, (1 + X) * (1 + ColumnBlockMatrix₂ n c.val z) = M := ⟨_, rfl⟩
    have hMij : ∀ i j, M i j = (if i = j then 1 else 0) + X i j + (if j.val = c.val then
        ((if hi : i.val < r then z ⟨i.val, hi⟩ else 0) + ∑ t, X i (p t) * z t) else 0) := by
      intro i j
      rw [← hM, mul_add, mul_one, add_mul, one_mul]
      simp only [Matrix.add_apply, Matrix.one_apply, sum_Y hrn X c.val z]
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      by_cases hj : j.val = c.val <;> by_cases hi : i.val < r <;> simp [hj, hi] <;> ring
    have hMc : M c c = d z := by
      rw [hMij, if_pos rfl, if_pos rfl, dif_neg (not_lt.2 hc)]
      simp only [d, zero_add]
    have hMa : ∀ a, M (p a) c = N z a := fun a => by
      have hne : p a ≠ c := fun e => by
        have := congrArg Fin.val e
        simp only [p, Fin.val_castLE] at this
        omega
      rw [hMij, if_neg hne, if_pos rfl, dif_pos (show (p a).val < r from a.isLt)]
      show 0 + X (p a) c + (z a + _) = _
      simp only [N]
      ring
    have he : h'.val = M - ColumnBlockMatrix₂ n c.val (T z) * M := by
      simp only [h', Units.val_mul, Cu_inv_eq_Cu_neg, Cu_val_eq_one_add_Ym, columnNilpotent_neg, hv]
      rw [mul_assoc, hM, ← sub_eq_add_neg, sub_mul, one_mul]
    intro i j
    have eij : (h'.val - 1) i j = M i j - (if hi : i.val < r then T z ⟨i.val, hi⟩ * M c j else 0) -
        (if i = j then 1 else 0) := by
      rw [he]
      simp [Y_mul, Matrix.one_apply]
    rw [eij]
    by_cases hi : i.val < r
    · rw [dif_pos hi]
      by_cases hj : j = c
      · rw [hj]
        have hne : i ≠ c := fun e => by rw [e] at hi; omega
        have e0 : M i c - T z ⟨i.val, hi⟩ * M c c - (if i = c then 1 else 0) = 0 := by
          have := hMa ⟨i.val, hi⟩
          rw [show p ⟨i.val, hi⟩ = i from Fin.ext rfl] at this
          rw [this, hMc, if_neg hne]
          show N z _ - N z _ / d z * d z - 0 = 0
          rw [div_mul_cancel₀ _ (hdne z hz), sub_self, sub_zero]
        rw [e0, norm_zero]
        exact ⟨fun u => absurd hi (not_lt.2 u), fun _ _ => by positivity, fun _ _ => by positivity, hδ.le⟩
      · have hj' : ¬ j.val = c.val := fun e => hj (Fin.ext e)
        have e0 : M i j - T z ⟨i.val, hi⟩ * M c j - (if i = j then 1 else 0) = X i j - T z ⟨i.val, hi⟩ * X c j := by
          rw [hMij, hMij, if_neg hj', if_neg hj', if_neg (fun e : c = j => hj e.symm)]
          ring
        rw [e0]
        have hT' := (mem_vectorClosedBall hR0.le).1 (hTB z hz) ⟨i.val, hi⟩
        refine ⟨fun u => absurd hi (not_lt.2 u), fun _ v => SymplecticTransfer.norm_sub_le_of_le_local ((hh i j).2.1 hi v)
            ((norm_mul_le' hT' ((hh c j).2.2.1 le_rfl v) hR0.le).trans (le_of_eq (by field_simp))),
          fun u => absurd hi (by omega), SymplecticTransfer.norm_sub_le_of_le_local (hh i j).2.2.2.2
            ((norm_mul_le' hT' ((hh c j).2.2.2.1 rfl) hR0.le).trans (le_of_eq (by field_simp)))⟩
    · rw [dif_neg hi, sub_zero]
      have hs : M i j - (if i = j then 1 else 0) = X i j + (if j.val = c.val then ∑ t, X i (p t) * z t else 0) := by
        rw [hMij, dif_neg hi, zero_add]
        ring
      rw [hs]
      by_cases hic : i.val < c.val
      · have hz0 : ∀ k, X i k = 0 := fun k => (hh i k).1 (not_lt.1 hi) hic
        simp only [hz0, zero_mul, Finset.sum_const_zero, ite_self, add_zero, norm_zero]
        exact ⟨fun _ _ => trivial, fun _ _ => by positivity, fun _ _ => by positivity, hδ.le⟩
      · refine ⟨fun _ u => absurd u hic, fun u => absurd u hi, fun u v => ?_, ?_⟩
        · rw [if_neg (by omega), add_zero]
          exact (hh i j).2.2.1 u v
        · refine SymplecticTransfer.norm_add_le_of_le_local (hh i j).2.2.2.2 ?_
          split_ifs
          · exact (bndc z hz i (not_lt.1 hic)).trans (div_le_self hδ.le hP)
          · simpa using hδ.le
  have step1 : ∀ z ∈ VectorClosedBall x r R, φ z * F (g * h * ColumnBlockUnipotent n hc z) = (fun u => φ u * F (g * ColumnBlockUnipotent n hc u)) (T z) :=
    fun z hz => by
      have := hφ z (T z - z) (hTz z hz)
      rw [add_sub_cancel] at this
      simp only [hmove z hz, this]
  rw [setIntegral_congr_fun (measurableSet_vectorClosedBall R) step1]
  refine int_isom D (f := fun u => φ u * F (g * ColumnBlockUnipotent n hc u)) hδ (hδ1.le.trans hR1) (fun z w _ hw => ?_) T hTB hiso
  simp only [hφ z w (hw.trans hδR), Cu_add_eq_mul, ← mul_assoc]
  rw [hF _ _ (pre_Cu_sub_one_of_norm_le hc hδ.le hP0 hR0 hw)]

end ArtinGaloisProofs.a5x_iter
