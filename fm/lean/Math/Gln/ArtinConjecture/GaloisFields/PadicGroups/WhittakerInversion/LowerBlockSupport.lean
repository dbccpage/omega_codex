import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerUnipotentIntegral₂
open ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n r l q : ℕ}

theorem ev_val (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl

def Good (ψ : AddChar x.K Circle) (W : x.G n → ℂ) : Prop :=
  (∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ g,
    W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W g) ∧
  ∃ U : Set (x.G n), IsOpen U ∧ 1 ∈ U ∧ ∀ g, ∀ k ∈ U, W (g * k) = W g

theorem good_of_mem {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (h : W ∈ σ.Wh ψ) : Good ψ W := by
  obtain ⟨Λ, b, hΛ, rfl⟩ := h
  refine ⟨fun u h1 h2 g => ?_, {g | σ.π g b = b}, σ.smooth b, by simp, fun g k hk => ?_⟩
  · show Λ (σ.π (u * g) b) = _
    rw [map_mul]; exact hΛ u h1 h2 _
  · show Λ (σ.π (g * k) b) = Λ (σ.π g b)
    rw [map_mul]; exact congrArg (fun t => Λ (σ.π g t)) hk

theorem Good.cont {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (h : Good ψ W) : Continuous W := by
  obtain ⟨U, hU, h1, hW⟩ := h.2
  refine continuous_iff_continuousAt.2 fun g => ?_
  refine (continuousAt_congr ?_).2 (continuousAt_const (y := W g))
  have : (fun y => g⁻¹ * y) ⁻¹' U ∈ 𝓝 g :=
    (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel]; exact hU.mem_nhds h1)
  filter_upwards [this] with y hy
  simpa using hW g _ hy

theorem lowerBlockMatrix_mul_columnBlockMatrix_apply (hr : r ≤ n) (X : Fin l × Fin r → x.K) (z : Fin r → x.K) (i c : Fin n) :
    (LowerBlockMatrix₃ n X * ColumnBlockMatrix₂ n q z) i c =
      if h : c.val = q ∧ r ≤ i.val ∧ i.val < r + l then ∑ s, X (⟨i.val - r, by omega⟩, s) * z s else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · refine (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun t ht => ?_) fun s => ?_).symm
    · have : ¬ t.val < r := fun h' => ht ⟨⟨t.val, h'⟩, rfl⟩
      simp [LowerBlockMatrix₃, this]
    · simp [LowerBlockMatrix₃, ColumnBlockMatrix₂, h.1, h.2.1, h.2.2]
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [LowerBlockMatrix₃, ColumnBlockMatrix₂, Matrix.of_apply]
    split_ifs with h1 h2 <;> first | (exfalso; exact h ⟨h2.1, h1.1, h1.2.1⟩) | simp

theorem columnBlockMatrix_mul_lowerBlockMatrix_eq_zero (p : Fin l) (X : Fin l × Fin r → x.K) (hX : ∀ i : Fin l, p.val < i.val → ∀ c, X (i, c) = 0)
    (z : Fin r → x.K) : ColumnBlockMatrix₂ n (r + p.val + 1) z * LowerBlockMatrix₃ n X = 0 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LowerBlockMatrix₃, ColumnBlockMatrix₂, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [hX _ (by show p.val < t.val - r; omega)]; simp
  all_goals simp

theorem key {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : Good ψ W) (p : Fin l) (hn : r + p.val + 1 < n)
    (X : Fin l × Fin r → x.K) (hX : ∀ i : Fin l, p.val < i.val → ∀ c, X (i, c) = 0) (z : Fin r → x.K) (g : x.G n) :
    W (LowerBlockUnipotent₅ n X * ColumnBlockUnipotent n (q := r + p.val + 1) (by omega) z * g) =
      (ψ ((fun c => X (p, c)) ⬝ᵥ z) : ℂ) * W (LowerBlockUnipotent₅ n X * g) := by
  set C := ColumnBlockUnipotent n (q := r + p.val + 1) (show r ≤ r + p.val + 1 by omega) z with hC
  set u := LowerBlockUnipotent₅ n X * C * (LowerBlockUnipotent₅ n X)⁻¹ with hu
  have e : LowerBlockUnipotent₅ n X * C * g = u * (LowerBlockUnipotent₅ n X * g) := by rw [hu]; group
  have v : u.val = 1 + ColumnBlockMatrix₂ n (r + p.val + 1) z + LowerBlockMatrix₃ n X * ColumnBlockMatrix₂ n (r + p.val + 1) z := by
    rw [hu, hC, Units.val_mul, Units.val_mul, Lu_val_eq_one_add_Mm, Cu_val_eq_one_add_Ym, Lu_inv_val_eq_one_sub_Mm]
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, Mm_mul_Mm_eq_zero, mul_assoc, columnBlockMatrix_mul_lowerBlockMatrix_eq_zero p X hX, mul_zero]
    abel
  have hMY : ∀ i c : Fin n, r + p.val < i.val → (LowerBlockMatrix₃ n X * ColumnBlockMatrix₂ n (r + p.val + 1) z) i c = 0 := fun i c hi => by
    rw [lowerBlockMatrix_mul_columnBlockMatrix_apply (by omega)]
    split_ifs with h
    · exact Finset.sum_eq_zero fun s _ => by rw [hX _ (by show p.val < i.val - r; omega), zero_mul]
    · rfl
  have h1 : u.val.BlockTriangular id := fun i c (hic : c < i) => by
    have hic' : c.val < i.val := hic
    rw [v]
    simp only [Matrix.add_apply, Matrix.one_apply_ne hic.ne']
    have a : ColumnBlockMatrix₂ n (r + p.val + 1) z i c = 0 := by
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]; exact dif_neg fun h => by omega
    rw [a]
    by_cases h : c.val = r + p.val + 1
    · rw [hMY i c (by omega)]; simp
    · rw [lowerBlockMatrix_mul_columnBlockMatrix_apply (by omega), dif_neg fun e => h e.1]; simp
  have h2 : ∀ i, u.val i i = 1 := fun i => by
    rw [v]
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    have a : ColumnBlockMatrix₂ n (r + p.val + 1) z i i = 0 := by
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]; exact dif_neg fun h => by omega
    rw [a]
    by_cases h : i.val = r + p.val + 1
    · rw [hMY i i (by omega)]; simp
    · rw [lowerBlockMatrix_mul_columnBlockMatrix_apply (by omega), dif_neg fun e => h e.1]; simp
  rw [e, hW.1 u h1 h2]
  congr 3
  rw [Finset.sum_eq_single (⟨r + p.val, by omega⟩ : Fin n), Finset.sum_eq_single (⟨r + p.val + 1, hn⟩ : Fin n)]
  · rw [if_pos rfl, v]
    simp only [Matrix.add_apply]
    rw [lowerBlockMatrix_mul_columnBlockMatrix_apply (by omega), dif_pos ⟨rfl, Nat.le_add_right r p.val, by have := p.isLt; simp⟩]
    simp [dotProduct, Fin.ext_iff, ColumnBlockMatrix₂]
  · intro c _ hc
    rw [if_neg fun h => hc (Fin.ext (by simpa using h.symm))]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · rw [v]
      have h0 : i ≠ c := fun e => by subst e; omega
      simp only [Matrix.add_apply, Matrix.one_apply_ne h0]
      have a : ColumnBlockMatrix₂ n (r + p.val + 1) z i c = 0 := by
        simp only [ColumnBlockMatrix₂, Matrix.of_apply]; exact dif_neg fun h' => by omega
      rw [a, lowerBlockMatrix_mul_columnBlockMatrix_apply (by omega), dif_neg fun e => hi (Fin.ext (by simp; omega))]
      simp
    · rfl
  · simp

theorem continuous_lowerBlockUnipotent : Continuous (LowerBlockUnipotent₅ (x := x) (r := r) (l := l) n) := by
  have : Continuous fun X : Fin l × Fin r → x.K => LowerBlockMatrix₃ n X := continuous_matrix fun i c => by
    simp only [LowerBlockMatrix₃, Matrix.of_apply]
    split_ifs <;> fun_prop
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun X => 1 + LowerBlockMatrix₃ n X
    fun_prop
  · show Continuous fun X => 1 - LowerBlockMatrix₃ n X
    fun_prop

theorem continuous_Cu (hq : r ≤ q) : Continuous (ColumnBlockUnipotent (x := x) n hq) := by
  have : Continuous fun z : Fin r → x.K => ColumnBlockMatrix₂ n q z := continuous_matrix fun i c => by
    simp only [ColumnBlockMatrix₂, Matrix.of_apply]
    split_ifs <;> fun_prop
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun z => 1 + ColumnBlockMatrix₂ n q z
    fun_prop
  · show Continuous fun z => 1 - ColumnBlockMatrix₂ n q z
    fun_prop

theorem bound_rows {ψ : AddChar x.K Circle} (hψ : ψ ≠ 1) {W : x.G n → ℂ} (hW : Good ψ W) (hn : r + l < n)
    (g : x.G n) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Fin l × Fin r → x.K, W (LowerBlockUnipotent₅ n X * g) ≠ 0 →
      ∀ i : Fin l, l ≤ i.val + k → ∀ c, ‖X (i, c)‖ ≤ B := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun X _ i hi => absurd i.isLt (by omega)⟩
  | succ k ih =>
    obtain ⟨B, hB, ih⟩ := ih
    by_cases hk : l ≤ k
    · exact ⟨B, hB, fun X hX i _ => ih X hX i (by omega)⟩
    have hl : l - k - 1 < l := by omega
    obtain ⟨t0, ht0⟩ : ∃ t0, ψ t0 ≠ 1 := by
      by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ fun a => by simpa using h a)
    obtain ⟨U, hU, h1, hWU⟩ := hW.2
    let p : Fin l := ⟨l - k - 1, hl⟩
    have hq : r ≤ r + p.val + 1 := by omega
    let φ : (Fin r → x.K) × (Fin l × Fin r → x.K) → x.G n := fun t =>
      g⁻¹ * (LowerBlockUnipotent₅ n t.2)⁻¹ * ColumnBlockUnipotent n hq t.1 * LowerBlockUnipotent₅ n t.2 * g
    have hφ : Continuous φ :=
      (((continuous_const.mul (continuous_lowerBlockUnipotent.comp continuous_snd).inv).mul ((continuous_Cu hq).comp continuous_fst)).mul
        (continuous_lowerBlockUnipotent.comp continuous_snd)).mul continuous_const
    have ev : ∀ᶠ y in 𝓝 (0 : Fin r → x.K), ∀ T ∈ Metric.closedBall (0 : Fin l × Fin r → x.K) B, φ (y, T) ∈ U := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun T _ => ?_
      refine hφ.continuousAt.preimage_mem_nhds (hU.mem_nhds ?_)
      have : φ (0, T) = 1 := by simp [φ, Cu_apply_zero, mul_assoc]
      rwa [this]
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨max B (‖t0‖ / ε), le_max_of_le_left hB, fun X hX i hi c => ?_⟩
    by_cases hik : l ≤ i.val + k
    · exact (ih X hX i hik c).trans (le_max_left _ _)
    have hip : i = p := Fin.ext (by show i.val = l - k - 1; omega)
    subst hip
    refine le_trans ?_ (le_max_right _ _)
    by_contra hc
    rw [not_le] at hc
    have hxc : X (p, c) ≠ 0 := fun e => by
      rw [e, norm_zero] at hc; exact absurd hc (not_lt.2 (by positivity))
    let T : Fin l × Fin r → x.K := fun t => if p.val < t.1.val then X t else 0
    let S : Fin l × Fin r → x.K := fun t => if p.val < t.1.val then 0 else X t
    have hST : X = S + T := by funext t; simp only [S, T, Pi.add_apply]; split_ifs <;> simp
    have hT : T ∈ Metric.closedBall (0 : Fin l × Fin r → x.K) B := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
      intro t
      simp only [T]
      split_ifs with h
      · exact ih X hX t.1 (by have : l - k - 1 < t.1.val := h; omega) t.2
      · simpa using hB
    let y : Fin r → x.K := Pi.single c (t0 / X (p, c))
    have hy : dist y 0 < ε := by
      rw [dist_zero_right, pi_norm_lt_iff hε]
      intro s
      by_cases hs : s = c
      · subst hs
        simp only [y, Pi.single_eq_same, norm_div]
        rw [div_lt_iff₀ (norm_pos_iff.2 hxc)]
        rw [div_lt_iff₀ hε] at hc
        linarith
      · simp [y, Pi.single_eq_of_ne hs, hε]
    have hmem := hWU (LowerBlockUnipotent₅ n S * LowerBlockUnipotent₅ n T * g) _ (hev hy T hT)
    have hrw : LowerBlockUnipotent₅ n S * LowerBlockUnipotent₅ n T * g * φ (y, T) = LowerBlockUnipotent₅ n S * ColumnBlockUnipotent n hq y * (LowerBlockUnipotent₅ n T * g) := by
      simp only [φ]; group
    have hSp : ∀ j : Fin l, p.val < j.val → ∀ c, S (j, c) = 0 := fun j hj c => if_pos hj
    rw [hrw, key hW p (by omega) S hSp, ← mul_assoc (LowerBlockUnipotent₅ n S), ← Lu_add_eq_mul, ← hST] at hmem
    have hd : (fun c => S (p, c)) ⬝ᵥ y = t0 := by
      simp only [y, dotProduct_single, S, lt_irrefl, if_false]
      field_simp
    rw [hd] at hmem
    exact ht0 (Circle.coe_eq_one.1 ((mul_eq_right₀ hX).1 hmem))

theorem compact_supp {ψ : AddChar x.K Circle} (hψ : ψ ≠ 1) {W : x.G n → ℂ} (hW : Good ψ W) (hn : r + l < n)
    (g : x.G n) : HasCompactSupport fun X : Fin l × Fin r → x.K => W (LowerBlockUnipotent₅ n X * g) := by
  obtain ⟨B, hB, h⟩ := bound_rows (l := l) hψ hW hn g l
  refine HasCompactSupport.intro (isCompact_closedBall 0 B) fun X hX => ?_
  by_contra hne
  exact hX (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hB).2 fun t => h X hne t.1 (by omega) t.2))

end ArtinGaloisProofs.WhittakerUnipotentIntegral₂
