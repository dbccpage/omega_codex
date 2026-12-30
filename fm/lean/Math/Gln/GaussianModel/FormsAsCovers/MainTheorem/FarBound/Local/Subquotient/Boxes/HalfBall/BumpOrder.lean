import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.BandUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand NumberField Filter FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Set Real MeasureTheory
open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Grand.𝔸
open FormsAsCovers.Tube (view ι)
open scoped SchwartzMap ContDiff

def IsLocal (γ : ℂ) (δ : ℝ) (f : ℂ → ℝ) : Prop := ∀ b, 1 / 2 ≤ ‖b‖ → f b ≠ 0 → ‖b - γ‖ ≤ δ

variable {γ : ℂ} {f : ℂ → ℝ}

theorem exists_node {A : Type*} [AddCommGroup A] (j : A →+ ℂ) {s : ℝ} (big : 2 / 3 ≤ s) (size : ‖γ‖ ∈ Icc (89 / 100) (28 / 25)) (h : ∀ a ≠ 0, ∃ k : ℤ, 0 < k ∧ ‖j a‖ ^ 2 = s * k) :
    ∃ b, 1 / 2 ≤ ‖b‖ ∧ (‖b - γ‖ ≤ 1 / 100 → ‖b‖ ^ 2 = s ∧ b ∈ range j) ∧ ∀ ⦃f⦄, f 0 = 0 → IsLocal γ (1 / 100) f → HasSum (f <| j ·) (f b) := by
  have long {a} (ne : a ≠ 0) : 1 / 2 ≤ ‖j a‖ := let ⟨k, p, e⟩ := h a ne; le_of_sq_le_sq (by grw [e, ← show 1 ≤ k from p, ← big]; norm_num) (norm_nonneg _)
  have near {f a} (z : f 0 = 0) (l : IsLocal γ (1 / 100) f) (ne : f (j a) ≠ 0) := l _ (long fun e => ne (by rw [e, map_zero, z])) ne
  by_cases! any : ∃ a, ‖j a - γ‖ ≤ 1 / 100
  swap
  · have far : ¬‖2 - γ‖ ≤ 1 / 100 := by have := norm_sub_norm_le 2 γ; norm_num at this; linarith [size.2]
    exact ⟨2, by norm_num, far.elim, fun f z l => by
      simpa only [not_imp_comm.1 (l 2 (by norm_num)) far, fun a => not_imp_comm.1 (near z l) (any a).not_ge] using hasSum_zero⟩
  obtain ⟨a, l⟩ := any
  have ⟨x, y⟩ := abs_le.1 ((abs_norm_sub_norm_le ..).trans l)
  obtain ⟨k, p, e⟩ := h a (by rintro rfl; rw [map_zero, norm_zero] at x; linarith [size.1])
  refine ⟨j a, by linarith [size.1], fun _ => ⟨?_, a, rfl⟩, fun f z o => hasSum_single a fun c ne => by_contra fun n => ?_⟩
  · obtain rfl | two : k = 1 ∨ 2 ≤ k := by omega
    · simpa using e
    exact absurd e (ne_of_lt (by grw [← two, ← big, show ‖j a‖ ≤ 113 / 100 by linarith [size.2]]; norm_num))
  linarith [map_sub j c a ▸ long (sub_ne_zero.2 ne), near z o n, norm_sub_le_norm_sub_add_norm_sub (j c) γ (j a), norm_sub_rev γ (j a)]

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify (base n) 1} {c : Chain (base n)} {g : Test (Fin (base n)) ℝ}

variable (K) in
theorem exists_unitOf (bump : Bump f) (null : f 0 = 0) : ∃ F g, IsUnitOf K F g ∧ ∀ b, 1 / 2 ≤ ‖b‖ → F b = f b := by
  obtain ⟨φ, dot⟩ := exists_dot (1 / 4) (δ := 1 / 8) (by norm_num)
  have off {b : ℂ} (l : 1 / 8 < |‖b‖ - 1 / 4|) : φ b = 0 := by_contra fun n => l.not_ge (by simpa using (abs_norm_sub_norm_le ..).trans (dot.le n))
  obtain ⟨g, -, unit, -⟩ := exists_order K (f := fun b => f b - (∫ x, f x) * φ b) ⟨bump.1.sub (contDiff_const.mul dot.smooth), bump.2.sub dot.compact.mul_left⟩
    (by rw [integral_sub (bump.1.continuous.integrable_of_hasCompactSupport bump.2) (dot.integrable.const_mul _), integral_const_mul, dot.one, mul_one, sub_self])
    (by simp [null, off (b := 0) (by norm_num)])
  exact ⟨_, g, unit, fun b l => by simp [off (lt_abs.2 (.inl (by linarith)) : _ < |‖b‖ - _|)]⟩

theorem IsUnitOf.pole (h : IsUnitOf K f g) : ∃ C, ∀ ⦃c x⦄, Labels K c x → |c.G g - depth c * ∑' t : Atom 1, f (x.1 0 0 * t 0)| ≤ C * (c.z + c.mirror.z) := by
  obtain ⟨bump, zero, null, F, val, mean, eq⟩ := h
  obtain ⟨M, slow⟩ : ∃ M, Tempered M f := ⟨_, tempered_of (bump.compact.toSchwartzMap bump.smooth) .id fun j l => Schwartz.le_size (k := 8) _ (by omega)⟩
  obtain ⟨C, -, green⟩ := Pole.exists_green K
  refine ⟨C * M, fun c x h => ?_⟩
  obtain ⟨b, hb, r⟩ := h.blurred
  have := green val slow null mean zero hb r
  rwa [← eq, view_one_mirror_z, Tube.view_z, ← h.depth_eq] at this

theorem exists_opposite {n : ℕ} (K : Complexify n 1) {R : GL (Fin n) ℝ} (det : |R.1.det| = 1) (h : -K.J * R.1 = R.1 * quarter n) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] Euc (Fin n), ∀ v, WithLp.toLp 2 (R⁻¹.1.mulVec v) = e (K.e v 0) := by
  obtain rfl : n = 2 := rank_eq K.f
  have one : !![(0 : ℝ), 1; 1, 0] * !![0, 1; 1, 0] = 1 := by simp [Matrix.one_fin_two]
  obtain ⟨e, conf, -⟩ := exists_isometry K (R := R * ⟨_, _, one, one⟩) (by simpa using det) (by
    rw [Units.val_mul, ← mul_assoc, neg_eq_iff_eq_neg.1 ((neg_mul ..).symm.trans h), ← mul_neg, mul_assoc, mul_assoc]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Graph.GraphBandOrders.quarter, Matrix.mul_apply])
  refine ⟨e.trans (.piLpCongrLeft 2 ℝ ℝ (.swap 0 1)), fun v => ?_⟩
  rw [LinearIsometryEquiv.trans_apply, ← conf, mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  generalize R⁻¹.1.mulVec v = u
  ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]

variable [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rot : K.rot = acting (base n) i)
include hi two rot

theorem exists_even : ∃ e : ℂ ≃ₗᵢ[ℝ] Euc (Fin (base n)), ∀ ⦃f g⦄, IsUnitOf K f g →
    ∃ F G : 𝓢(Euc (Fin (base n)), ℝ), IsPair F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ v, F v = f (e.symm v) + f (-e.symm v)) ∧
      ∀ c : Chain (base n), c.G (squareFrame (base n) • Test.cell F 0 1) = 2 * c.G g := by
  obtain ⟨R, det, ⟨j, hj, comm⟩, frame⟩ : ∃ R : GL (Fin (base n)) ℝ, |R.1.det| = 1 ∧ (∃ j, j * j = -1 ∧
      (acting (base n) j).map Int.cast * R.1 = R.1 * quarter _) ∧ squareFrame (base n) = ratGL (Tube.coords (base n)).mat * Chain.join R 1 :=
    have h := (exists_square (base n)).choose_spec; ⟨_, h.1, h.2.2 (by simp [base, two]), by rw [squareFrame]⟩
  obtain ⟨e, conf⟩ : ∃ e : ℂ ≃ₗᵢ[ℝ] Euc (Fin (base n)), ∀ v, WithLp.toLp 2 (R⁻¹.1.mulVec v) = e (K.e v 0) := by
    obtain rfl | rfl := mul_self_eq_mul_self_iff.1 (hj.trans hi.symm)
    · exact (exists_isometry K det (by rwa [Complexify.J, rot])).imp fun _ => And.left
    exact exists_opposite K det (by rw [Complexify.J, rot, ← comm]; simp [Graph.GraphBandOrders.acting, Matrix.map_neg])
  refine ⟨e, fun f g ⟨bump, zero, null, F₁, val, _, eq⟩ => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝓢(Euc (Fin (base n)), ℝ), ∀ v, F v = f (e.symm v) + f (-e.symm v) :=
    let T (e : Euc (Fin (base n)) ≃ₗᵢ[ℝ] ℂ) := (bump.2.comp_homeomorph e.toHomeomorph).toSchwartzMap (bump.1.comp e.contDiff); ⟨T e.symm + T (e.symm.trans (.neg ℝ)), fun _ => rfl⟩
  have int := bump.1.continuous.integrable_of_hasCompactSupport (μ := volume) bump.2
  have mean : ∫ v, F v = 0 := by
    simp only [hF]
    rw [e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding fun b => f b + f (-b), integral_add int int.comp_neg, integral_neg_eq_self, zero, add_zero]
  have F0 : F 0 = 0 := by simp [hF, null]
  have pair : IsPair F _ := ⟨⟨F, rfl⟩, fun _ => by simp [hF, add_comm], fun _ => rfl⟩
  replace pair : IsPair F ((Test.mirror (Test.cell F 0 1)).slice 0) := pair.congr (fun _ => rfl) fun x => by simp [Test.slice_apply, pair.mirror_apply]
  refine ⟨F, _, pair, F0, pair.integral_eq.symm.trans mean, hF, fun c => ?_⟩
  obtain ⟨a, b⟩ : (Chain.join R 1 • Test.cell F 0 1) 0 = 0 ∧ ∫ x, (Chain.join R 1 • Test.cell F 0 1) x = 0 :=
    let φ := Chain.join R 1 • (⟨Test.cell F 0 1, by simpa, by simpa [Test.integral_cell]⟩ : Exponent (base n)); ⟨φ.2, φ.3⟩
  let F₂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (.neg ℝ) F₁
  have same : Chain.join R 1 • Test.cell F 0 1 = Test.cell F₁ 0 1 + Test.cell F₂ 0 1 := by
    have (x : Fin (base n) → 𝔸) : finite ((Chain.join R 1)⁻¹.1.mulVec x) = finite x := by
      rw [finite_mulVec]; change (finiteGL (Chain.join R 1)⁻¹).1.mulVec _ = _
      rw [map_inv, show finiteGL (Chain.join R 1) = 1 from map_one (Matrix.GeneralLinearGroup.map (n := Fin (base n)) Zhat.subtype)]; simp
    have sum (v : Euc (Fin (base n))) : F (WithLp.toLp 2 (R⁻¹.1.mulVec v)) = F₁ v + F₂ v := by rw [conf]; simp [hF, F₂, val]
    ext x
    change _ = Test.cell F₁ 0 1 x + Test.cell F₂ 0 1 x
    simp only [Test.cell_apply _ _ (one_ne_zero' ℚ), Test.act_apply, real_mulVec]
    rw [this]; split; exacts [sum _, (add_zero _).symm]
  rw [two_mul, eq]
  nth_rw 2 [← Chain.G_neg (c := view c 1) (ψ := Test.cell F₂ 0 1) (φ := Test.cell F₁ 0 1) fun x => by simp [Test.cell_apply, F₂]; split_ifs <;> simp_all]
  rw [← map_add, ← same, view, Chain.smul_G, a, b, frame, ← mul_smul]; simp

theorem exists_value (size : ‖γ‖ ∈ Icc (89 / 100) (28 / 25)) (v) : ∃ b : Chain (base n) → ℂ,
    (∀ c, 1 / 2 ≤ ‖b c‖ ∧ (‖b c - γ‖ ≤ 1 / 100 → ‖b c‖ ^ 2 = max (2 / 3) (c.zFin v / c.fieldMirror.zFin v))) ∧ ∀ ⦃f g⦄, IsUnitOf K f g → IsLocal γ (1 / 100) f →
      ∃ C, ∀ c : Chain (base n), c.IsFixed → 0 < c.fieldMirror.zFin v → 2 * c.fieldMirror.zFin v ≤ 3 * c.zFin v →
        |c.G g - graph c (log (c.fieldMirror.zFin v / c.zFin v)) * f (b c)| ≤ C * c.zFin v := by
  obtain ⟨e, even⟩ := exists_even hi two rot
  let j σ O : (Fin (base n) → ℤ) →+ ℂ := .mk' (e.symm <| node σ O ·) fun _ _ => by simp [node]
  have norm {s : ℝ} (p : 0 < s) (O a) (ne : a ≠ 0) : ∃ k : ℤ, 0 < k ∧ ‖j (-log s) O a‖ ^ 2 = s * k := by
    have k : ‖ι a‖ ^ 2 = (∑ i, a i ^ 2 : ℤ) := by simp [EuclideanSpace.norm_sq_eq]
    refine ⟨_, Int.cast_pos.1 (k ▸ pow_pos (one_pos.trans_le (one_le_norm ne)) 2), ?_⟩
    rw [← k]; simp [j, norm_node, mul_pow, ← exp_nat_mul, show (base n : ℝ) = 2 by simp [base, two], mul_div_cancel₀, exp_log p]
  choose b long near sum using fun c : Chain (base n) => exists_node _ (le_max_left (2 / 3) (c.zFin v / c.fieldMirror.zFin v)) size
    (norm (by positivity) (angle (square c) (log (c.fieldMirror.zFin v / c.zFin v))))
  refine ⟨b, fun c => ⟨long c, (near c · |>.1)⟩, fun f g unit on => ?_⟩
  obtain ⟨F, G, pair, F0, G0, val, eq⟩ := even unit
  obtain ⟨M, M0, decay⟩ := Wild.exists_decay pair F0 G0
  obtain ⟨C, single⟩ := (Wild.eventually_single (n := base n) M0).exists
  refine ⟨C * step v / 2, fun c fixed z' le => ?_⟩
  have z : 0 < c.zFin v := by linarith
  replace single := single fixed z z' (hasSum_graph fixed ((exists_graph fixed z z').elim fun _ => isFinite_of_graph fixed) pair F0 G0) (decay · _)
  replace sum := sum c unit.null on
  rw [max_eq_right ((le_div_iff₀ z').2 (by linarith)), ← log_inv, inv_div] at sum
  rw [eq, show theta F _ _ = _ from (tsum_congr fun a => by simp only [val, Function.comp, Equiv.neg_apply, map_neg]; rfl).trans (sum.add ((Equiv.neg _).hasSum_iff.2 sum)).tsum_eq] at single
  exact abs_le.2 ⟨by linarith [(abs_le.1 single).1], by linarith [(abs_le.1 single).2]⟩

end FormsAsCovers.Summit.Far.Scales
