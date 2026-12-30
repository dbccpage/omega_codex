import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Entire

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open scoped Classical SchwartzMap ContDiff
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ} {δ : ℝ} {S : Finset (Place E)} {φ : 𝓢(RealMat n n E, ℂ)} {u : RealMat n n E} {x : GA n E}

def square (u : RealMat n n E) : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace E) := of fun i j => u (i, j)

def twin (u : RealMat n n E) : RealMat n n E := fun p => (square u)⁻¹ p.2 p.1

structure IsInside (φ : RealMat n n E → ℂ) : Prop where
  compact : HasCompactSupport φ
  det : ∀ u ∈ tsupport φ, IsUnit (square u).det

theorem square_twin : square (twin u) = (square u)⁻¹ᵀ := rfl

theorem det_twin : IsUnit (square (twin u)).det ↔ IsUnit (square u).det := by rw [square_twin, det_transpose, isUnit_nonsing_inv_det_iff]

theorem twin_twin (ne : IsUnit (square u).det) : twin (twin u) = u := by
  unfold twin
  exact funext fun p => show (square u)⁻¹ᵀ⁻¹ p.2 p.1 = _ by rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ ne]; rfl

theorem contDiff_det {M : RealMat n n E → Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace E)} (h : ∀ i j, ContDiff ℝ ∞ (M · i j)) :
    ContDiff ℝ ∞ fun u => (M u).det := by
  simp only [det_apply']
  exact .sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => h ..)

theorem contDiff_square : ContDiff ℝ ∞ fun u : RealMat n n E => (square u).det := contDiff_det fun i j => contDiff_apply ℝ _ (i, j)

theorem contDiffAt_twin (ne : IsUnit (square u).det) : ContDiffAt ℝ ∞ twin u := contDiffAt_pi.2 fun p => by
  simp only [twin, inv_def, Matrix.smul_apply, adjugate_apply]
  refine ((contDiffAt_ringInverse ℝ ne.unit).comp u contDiff_square.contDiffAt).mul (contDiff_det fun i j => ?_).contDiffAt
  simp only [updateRow_apply]
  split_ifs
  exacts [contDiff_const, contDiff_apply ℝ _ (i, j)]

theorem contDiffAt_logNorm {y : mixedEmbedding.mixedSpace E} (h : IsUnit y) : ContDiffAt ℝ ∞ (fun y => (mixedEmbedding.norm y).log) y := by
  have ne := (h.map mixedEmbedding.norm).ne_zero
  refine .log ?_ ne
  rw [funext mixedEmbedding.norm_apply]
  refine contDiffAt_prod fun w _ => .pow ?_ _
  replace ne := mixedEmbedding.norm_ne_zero_iff.1 ne w
  obtain r | r := w.isReal_or_isComplex
  · rw [funext (mixedEmbedding.normAtPlace_apply_of_isReal r)] at ne ⊢
    exact ContDiffAt.norm ℝ (n := ∞) (f := fun y : mixedEmbedding.mixedSpace E => y.1 ⟨w, r⟩) (by fun_prop) (norm_ne_zero_iff.1 ne)
  · rw [funext (mixedEmbedding.normAtPlace_apply_of_isComplex r)] at ne ⊢
    exact ContDiffAt.norm ℝ (n := ∞) (f := fun y : mixedEmbedding.mixedSpace E => y.2 ⟨w, r⟩) (by fun_prop) (norm_ne_zero_iff.1 ne)

theorem IsInside.exists_twin (h : IsInside φ) (w : ℂ) : ∃ ψ : 𝓢(RealMat n n E, ℂ), IsInside ψ ∧
    ∀ u, ψ u = Complex.exp (-w * (mixedEmbedding.norm (square u).det).log) * φ (twin u) := by
  let ψ (u) := Complex.exp (-w * (mixedEmbedding.norm (square u).det).log) * φ (twin u)
  have c := IsCompact.image_of_continuousOn h.1 fun u m => (contDiffAt_twin (h.2 u m)).continuousAt.continuousWithinAt
  have sub : tsupport ψ ⊆ twin '' tsupport φ := closure_minimal (fun u z =>
    have m := subset_tsupport φ (right_ne_zero_of_mul z)
    ⟨_, m, twin_twin (det_twin.1 (h.2 _ m))⟩) c.isClosed
  have i : IsInside ψ := ⟨c.of_isClosed_subset isClosed_closure sub, fun _ o => by obtain ⟨u, m, rfl⟩ := sub o; exact det_twin.2 (h.2 u m)⟩
  refine ⟨i.1.toSchwartzMap (contDiff_iff_contDiffAt.2 fun u => ?_), i, fun _ => rfl⟩
  by_cases m : u ∈ tsupport ψ
  · exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt u ((contDiffAt_logNorm (i.2 u m)).comp u contDiff_square.contDiffAt))).cexp.mul
      ((φ.smooth ⊤).comp_contDiffAt u (contDiffAt_twin (i.2 u m)))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 m)

theorem square_realMat (X : Mat n n E) : square (realMat X) = arch.mapMatrix X := rfl

theorem twin_realMat (x : GA n E) : twin (realMat x.1) = realMat (dual x).1 := by
  unfold twin
  rw [square_realMat, inv_eq_right_inv (B := arch.mapMatrix x⁻¹.1) (by rw [← map_mul, x.mul_inv, map_one])]; rfl

theorem detNorm_real (m : x ∈ unitsOff n ∅) : detNorm x = mixedEmbedding.norm (square (realMat x.1)).det := by
  rw [detNorm_apply, inorm_eq, GeneralLinearGroup.val_det_apply, finprod_eq_one_of_forall_eq_one fun v => (mem_compact_iff.1 (mem_unitsOff.1 m v (by simp))).2,
    square_realMat, ← RingHom.map_det, mul_one]

variable (n E) in
theorem eventually_isInside : ∀ᶠ δ in 𝓝 0, ∀ φ : RealMat n n E → ℂ, (∀ u, φ u ≠ 0 → dist u (realMat (1 : Mat n n E)) ≤ δ) → IsInside φ := by
  filter_upwards [eventually_closedBall_subset ((Units.isOpen.preimage contDiff_square.continuous).mem_nhds (x := realMat (1 : Mat n n E))
    (by simp [square_realMat]))] with δ s φ h
  have : tsupport φ ⊆ Metric.closedBall _ δ := closure_minimal h Metric.isClosed_closedBall
  exact ⟨(isCompact_closedBall ..).of_isClosed_subset isClosed_closure this, this.trans s⟩

theorem InCell.dual (h : InCell S δ 1 x.1) (small : δ < 1) (m : x ∈ unitsOff n S) : InCell S δ 1 (dual x).1 := fun i j v => by
  split_ifs with o
  · replace h (i j) : ‖ev v (x i j - (1 : Mat n n E) i j)‖ ≤ δ := (h i j v).trans (by simp [o])
    have : Nonempty (Fin n) := ⟨i⟩
    have p := (norm_nonneg _).trans (h i j)
    obtain ⟨k, top⟩ := Finite.exists_max fun k => ‖ev v ((x⁻¹.1 - 1) j k)‖
    rw [← transpose_one]
    refine (top i).trans (not_lt.1 fun l => lt_irrefl ‖ev v ((x⁻¹.1 - 1) j k)‖ ?_)
    conv_lhs => rw [show x⁻¹.1 - 1 = -(x.1 - 1) - (x⁻¹.1 - 1) * (x.1 - 1) by rw [mul_sub_one, sub_one_mul, x.inv_mul]; abel]
    rw [Matrix.sub_apply, map_sub, Matrix.neg_apply, map_neg, Matrix.mul_apply, map_sum]
    refine (norm_sub_le_max ..).trans_lt (max_lt ((norm_neg _).trans_lt ((h j k).trans_lt l)) (lt_of_le_of_lt ?_ (mul_lt_of_lt_one_right (p.trans_lt l) small)))
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => by rw [map_mul]; exact norm_mul_le_of_le (top l) (h l k)
  · rw [map_sub]
    exact (norm_sub_le_max ..).trans (max_le ((mem_compact_iff.1 (mem_unitsOff.1 (dual_mem_unitsOff m) v o)).1 i j) (whole_one v o i j))

theorem InCell.integral {X : Mat n n E} (h : InCell S δ 1 X) (small : δ < 1) (i j) : X i j ∈ integral E := fun v =>
  ((inCell_iff (S := ∅) (δ := 1) whole_one).1 fun i j v => (h i j v).trans (by split_ifs <;> linarith)).1 v (by simp) i j

theorem IsInside.exists_dual (h : IsInside φ) (S) (small : δ < 1) (w : ℂ) : ∃ ψ : 𝓢(RealMat n n E, ℂ), IsInside ψ ∧
    ∀ x ∈ unitsOff n S, cellTest ψ S δ 1 x.1 = power (-w) x * cellTest φ S δ 1 (dual x).1 := by
  obtain ⟨ψ, i, e⟩ := h.exists_twin w
  refine ⟨ψ, i, fun x m => ?_⟩
  rw [cellTest, cellTest, mul_ite, mul_zero]
  have back (c : InCell S δ 1 (dual x).1) : InCell S δ 1 x.1 := c.dual small (dual_mem_unitsOff m)
  refine if_ctx_congr ⟨fun c => c.dual small m, back⟩ (fun c => ?_) fun _ => rfl
  rw [e, twin_realMat, ← detNorm_real (x := x) (mem_unitsOff_empty.2 fun i j => ⟨(back c).integral small i j, c.integral small j i⟩), log_detNorm]
  simp [power]

end Grand.Jacquet
