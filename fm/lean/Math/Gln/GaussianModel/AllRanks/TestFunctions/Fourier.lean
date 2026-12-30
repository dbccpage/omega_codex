import Gln.GaussianModel.AllRanks.TestFunctions.Operations

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸 ComplexConjugate
open scoped SchwartzMap FourierTransform Matrix

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] {N : ℕ}

def _root_.Grand.𝔸.dualGL [DecidableEq ι] : GL ι 𝔸 →* GL ι 𝔸 := .mk' (fun g => ⟨g⁻¹.1ᵀ, g.1ᵀ,
  by rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one], by rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]⟩)
  fun g h => Units.ext (Matrix.transpose_mul h⁻¹.1 g⁻¹.1)

theorem _root_.Grand.𝔸.val_dualGL [DecidableEq ι] (g : GL ι 𝔸) : (dualGL g).1 = g⁻¹.1ᵀ := rfl
@[simp] theorem _root_.Grand.𝔸.dualGL_dualGL [DecidableEq ι] (g : GL ι 𝔸) : dualGL (dualGL g) = g := rfl

@[simp] theorem _root_.Grand.𝔸.absDet_dualGL [DecidableEq ι] (g : GL ι 𝔸) : absDet (dualGL g) = (absDet g)⁻¹ :=
  (congrArg inorm (Units.ext g⁻¹.1.det_transpose)).trans (map_inv absDet g)

section
variable [NormedSpace ℝ E]

def reflect : Test ι E →ₗ[ℝ] Test ι E := dilate (-1)

@[simp] theorem reflect_apply (φ : Test ι E) (x) : reflect φ x = φ (-x) := congrArg φ (neg_one_smul 𝔸 x)
theorem level_reflect_dvd (φ : Test ι E) : (reflect φ).level ∣ φ.level := by simpa using! level_dilate_dvd (a := -1) one_ne_zero (by simp) (by simp) φ
theorem seminorm_reflect_le (φ : Test ι E) (k) : (reflect φ).seminorm k ≤ φ.seminorm k := by simpa using! seminorm_dilate_le (-1) φ k
theorem gauge_reflect_le (φ : Test ι E) (k) : (reflect φ).gauge k ≤ φ.gauge k := gauge_le φ.level_reflect_dvd (by simp) (φ.seminorm_reflect_le k)
theorem cell_eq_translate (f : 𝓢(Euc ι, E)) (a q) : cell f a q = translate (vec 0 a) (cell f 0 q) := by classical ext; simp [cell]
theorem cell_of_mem (f : 𝓢(Euc ι, E)) {a x} {q : ℚ} (n : q ≠ 0) (h : finite x - a ∈ lattice ι q) : cell f a q x = f (real x) := ite_eq_left ⟨n, h⟩
theorem cell_of_notMem (f : 𝓢(Euc ι, E)) {a x} {q : ℚ} (h : finite x - a ∉ lattice ι q) : cell f a q x = 0 := ite_eq_right (h ·.2)

end

variable [NormedSpace ℂ E]

theorem psi_congr {x y ξ : ι → 𝔸} (n : N ≠ 0) (a : real x = real y) (b : finite x - finite y ∈ lattice ι N) (m : finite ξ ∈ lattice ι (N : ℚ)⁻¹) :
    psi (ξ ⬝ᵥ x) = psi (ξ ⬝ᵥ y) := by
  rw [← div_eq_one, ← AddChar.map_sub_eq_div, ← dotProduct_sub, psi_dotProduct, map_sub, map_sub, (mem_lattice_inv (by simpa)).1 m _ b]
  simp [a]

theorem hasLevel_modulate {φ : Test ι E} (h : HasLevel φ N) {ξ} (m : finite ξ ∈ lattice ι (N : ℚ)⁻¹) : HasLevel (fun x => (psi (ξ ⬝ᵥ x) : ℂ) • φ x) N :=
  ⟨h.ne_zero, fun n => h.support (right_ne_zero_of_smul n), fun a b => by rw [h.periodic a b, psi_congr h.ne_zero a b m]⟩

theorem bound_psi (ξ : ι → 𝔸) (k y) : Schwartz.Bound k (fun _ => (7 * (1 + ‖real ξ‖)) ^ k) fun u => (psi (ξ ⬝ᵥ vec u y) : ℂ) := by
  have := (Schwartz.Bound.char k (innerSL ℝ (real ξ)) (B := 1 + ‖real ξ‖) (by simp) (by simp)).map (ContinuousLinearMap.mul ℝ ℂ (psi (0, finite ξ ⬝ᵥ y)))
  simpa [psi_dotProduct, mul_comm (psi (0, finite ξ ⬝ᵥ y) : ℂ), Circle.norm_coe] using this

theorem decays_modulate (ξ) (φ : Test ι E) (k) : Decays k ((14 * (1 + ‖real ξ‖)) ^ k * φ.seminorm k) fun x => (psi (ξ ⬝ᵥ x) : ℂ) • φ x :=
  fun y => ((bound_psi ξ k y).smul (φ.decays k y)).mono fun _ => by rw [← mul_pow, ← mul_assoc, mul_div]; norm_num

def modulate (ξ : ι → 𝔸) : Test ι E →ₗ[ℂ] Test ι E := ⟨⟨fun φ => ⟨fun x => (psi (ξ ⬝ᵥ x) : ℂ) • φ x,
  have ⟨_, h, m⟩ := (φ.hasLevel.eventually.and (eventually_mem_lattice (finite ξ))).exists
  (hasLevel_modulate h m).isTest fun k => ⟨_, decays_modulate ξ φ k⟩⟩, fun _ _ => ext fun _ => smul_add ..⟩, fun c φ => ext fun x => smul_comm _ c (φ x)⟩

@[simp] theorem modulate_apply (ξ) (φ : Test ι E) (x) : modulate ξ φ x = (psi (ξ ⬝ᵥ x) : ℂ) • φ x := rfl

theorem level_modulate_dvd {φ : Test ι E} (h : φ.level ∣ N) {ξ} (m : finite ξ ∈ lattice ι (N : ℚ)⁻¹) : (modulate ξ φ).level ∣ N :=
  level_dvd fun n => hasLevel_modulate (φ.hasLevel.mono h n) m

theorem seminorm_modulate_le (ξ) (φ : Test ι E) (k) : (modulate ξ φ).seminorm k ≤ (14 * (1 + ‖real ξ‖)) ^ k * φ.seminorm k := Decays.le (decays_modulate ξ φ k)

theorem integrable_psi (φ : Test ι E) (ξ) : Integrable fun x => (psi (-(ξ ⬝ᵥ x)) : ℂ) • φ x := by
  simpa only [← neg_dotProduct] using! (modulate (-ξ) φ).integrable

theorem integral_psi_cell (f : 𝓢(Euc ι, E)) (q : ℚ) (ξ) :
    ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • cell f 0 q x = (|(q : ℝ)| ^ Fintype.card ι)⁻¹ • cell (𝓕 f) 0 q⁻¹ ξ := by
  classical
  obtain rfl | n := eq_or_ne q 0
  · simp
  have := integral_parts ((lattice ι q : Set (ι → 𝔸f)).indicator fun y => (psi (0, finite (-ξ) ⬝ᵥ y) : ℂ)) fun u => 𝐞 (-inner ℝ u (real ξ)) • f u
  rw [integral_indicator isCompact_lattice.measurableSet, integral_lattice_psi n, ← Real.fourier_eq, ← SchwartzMap.fourier_coe] at this
  convert this using 1
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [cell_apply _ _ n, ← neg_dotProduct, psi_dotProduct, sub_zero]
    split_ifs with m <;> simp [m, Circle.smul_def, smul_smul, mul_comm, real_inner_comm]
  · rw [cell_apply _ _ (inv_ne_zero n), Complex.coe_smul]; simp

theorem integral_psi_translate (a) (φ : Test ι E) (ξ) :
    ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • translate a φ x = (psi (-a ⬝ᵥ ξ) : ℂ) • ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • φ x := by
  rw [← integral_smul, ← integral_add_right_eq_self _ a]
  simp [smul_smul, ← coe_psi_add, dotProduct_comm a]

theorem integral_psi_eq [DecidableEq ι] [NeZero N] {φ : Test ι E} (h : φ.level ∣ N) (ξ) : ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • φ x = (∑ t : ι → ZMod (N ^ 2),
    modulate (-vec 0 (cellPoint (N : ℚ)⁻¹ t)) (((N : ℝ) ^ Fintype.card ι)⁻¹ • cell (𝓕 (φ.slice (cellPoint (N : ℚ)⁻¹ t))) 0 (N : ℚ)⁻¹)) ξ := by
  conv_lhs => rw [← sum_cells h]
  simp only [sum_apply, Finset.smul_sum]
  refine (integral_finsetSum _ fun _ _ => integrable_psi ..).trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [cell_eq_translate, integral_psi_translate, integral_psi_cell, Rat.cast_natCast, Nat.abs_cast]; rfl

def transform : Test ι E →ₗ[ℂ] Test ι E := ⟨⟨fun φ => ⟨fun ξ => ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • φ x, by
    classical rw [funext (integral_psi_eq (dvd_refl φ.level))]; exact isTest _⟩,
  fun φ ψ => ext fun ξ => by simpa using integral_add (φ.integrable_psi ξ) (ψ.integrable_psi ξ)⟩,
  fun c φ => ext fun ξ => by simp [← integral_smul, smul_comm c]⟩

theorem transform_apply (φ : Test ι E) (ξ) : transform φ ξ = ∫ x, (psi (-(ξ ⬝ᵥ x)) : ℂ) • φ x := rfl
theorem transform_apply_zero (φ : Test ι E) : transform φ 0 = ∫ x, φ x := by simp [transform_apply]

theorem norm_transform_le (φ : Test ι E) (ξ) : ‖transform φ ξ‖ ≤ ∫ x, ‖φ x‖ :=
  (norm_integral_le_integral_norm _).trans (by simp [norm_smul, Circle.norm_coe])

theorem transform_cell (f : 𝓢(Euc ι, E)) (q : ℚ) : transform (cell f 0 q) = (|(q : ℝ)| ^ Fintype.card ι)⁻¹ • cell (𝓕 f) 0 q⁻¹ := ext (integral_psi_cell f q)
theorem transform_translate (a) (φ : Test ι E) : transform (translate a φ) = modulate (-a) (transform φ) := ext (integral_psi_translate a φ)

theorem transform_modulate (a) (φ : Test ι E) : transform (modulate a φ) = translate a (transform φ) := by
  ext; simp [transform_apply, smul_smul, ← coe_psi_add, neg_add_eq_sub]

theorem transform_reflect (φ : Test ι E) : transform (reflect φ) = reflect (transform φ) := by
  ext; rw [transform_apply, ← integral_neg_eq_self]; simp [transform_apply]

theorem level_transform_dvd (φ : Test ι E) : (transform φ).level ∣ φ.level := by
  classical
  rw [show transform φ = _ from ext (integral_psi_eq (dvd_refl φ.level))]
  exact level_sum_dvd fun t _ => level_modulate_dvd ((level_smul_dvd ..).trans (level_cell_inv_dvd _ (zero_mem _) dvd_rfl)) (by simpa using cellPoint_mem t)

variable (ι E) in
theorem seminorm_transform_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test ι E, (transform φ).seminorm k ≤ C * ((φ.level : ℝ) ^ Fintype.card ι * φ.seminorm l) := by
  classical
  obtain ⟨l, C, p, h⟩ := Schwartz.exists_size_le (FourierTransform.fourierCLM ℝ 𝓢(Euc ι, E)) k
  replace h (f : 𝓢(Euc ι, E)) : Schwartz.size k (𝓕 f) ≤ C * Schwartz.size l f := h f
  refine ⟨l, 14 ^ k * C, by positivity, fun φ => ?_⟩
  have b (y : ι → 𝔸f) (c : ℝ) (q : ℚ) : (modulate (-vec 0 y) (c • cell (𝓕 (φ.slice y)) 0 q)).seminorm k ≤ 14 ^ k * (‖c‖ * (C * φ.seminorm l)) := by
    refine (seminorm_modulate_le ..).trans (mul_le_mul (by simp) ?_ (seminorm_nonneg ..) (by positivity))
    rw [seminorm_smul]
    exact mul_le_mul_of_nonneg_left ((seminorm_cell_le ..).trans ((h _).trans (mul_le_mul_of_nonneg_left (φ.size_le_seminorm l y) p.le))) (norm_nonneg _)
  rw [show transform φ = _ from ext (integral_psi_eq (dvd_refl φ.level))]
  refine (seminorm_sum_le ..).trans ((Finset.sum_le_sum fun t _ => b ..).trans_eq ?_)
  have := φ.one_le_level
  simp [pow_right_comm _ 2]; field_simp

variable (ι E) in
theorem gauge_transform_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test ι E, (transform φ).gauge k ≤ C * φ.gauge l := by
  obtain ⟨l, C, p, h⟩ := seminorm_transform_le ι E k
  refine ⟨k + Fintype.card ι + l, C, p, fun φ => (gauge_le φ.level_transform_dvd (by simp) (h φ)).trans ?_⟩
  grw [← φ.le_gauge (Nat.le_add_right _ l) (Nat.le_add_left l _)]
  exact le_of_eq (by ring)

theorem transform_transform [CompleteSpace E] (φ : Test ι E) (x) : transform (transform φ) x = φ (-x) := by
  classical
  induction φ using cell_induction with
  | add φ ψ a b => simp [a, b]
  | cell f a N n =>
    have (u : Euc ι) : 𝓕 (𝓕 f) u = f (-u) := by
      conv_rhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(Euc ι, E)) f, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
      rfl
    rw [cell_eq_translate, transform_translate, transform_modulate, transform_cell, transform.map_smul_of_tower, transform_cell]
    simp [cell, n, this, ← neg_add', -neg_add_rev]

theorem transform_injective [CompleteSpace E] : Function.Injective (transform (ι := ι) (E := E)) :=
  fun φ ψ h => ext fun x => by simpa [transform_transform] using congr(transform $h (-x))

theorem transform_reflect_transform [CompleteSpace E] (φ : Test ι E) : transform (reflect (transform φ)) = φ := by
  ext; simp [transform_reflect, transform_transform]

theorem integral_transform [CompleteSpace E] (φ : Test ι E) : ∫ ξ, transform φ ξ = φ 0 := by rw [← transform_apply_zero, transform_transform, neg_zero]

theorem inversion [CompleteSpace E] (φ : Test ι E) (x) : ∫ ξ, (psi (x ⬝ᵥ ξ) : ℂ) • transform φ ξ = φ x := by
  simpa [transform_apply (transform φ)] using transform_transform φ (-x)

theorem transform_act [DecidableEq ι] (g : GL ι 𝔸) (φ : Test ι E) (ξ) : transform (g • φ) ξ = absDet g • transform φ (g.1ᵀ *ᵥ ξ) := by
  rw [← inv_smul_eq_iff₀ (absDet_pos g).ne', transform_apply, ← integral_mulVec]
  simp only [act_apply, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec, Matrix.dotProduct_mulVec, transform_apply, Matrix.mulVec_transpose]

theorem transform_dilate (a : 𝔸ˣ) (φ : Test ι E) : transform (dilate a φ) = inorm a ^ Fintype.card ι • dilate a⁻¹ (transform φ) := ext fun ξ => by
  rw [smul_apply, ← inv_smul_eq_iff₀ (pow_pos (inorm_pos a) _).ne', transform_apply, ← integral_idele_smul]
  simp only [dilate_apply, smul_smul a⁻¹.1, a.inv_mul, one_smul, inv_inv, transform_apply, dotProduct_smul, smul_dotProduct]

theorem transform_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F) (φ : Test ι E) :
    transform (map (L.restrictScalars ℝ) φ) = map (L.restrictScalars ℝ) (transform φ) :=
  ext fun ξ => by simpa [transform_apply] using L.integral_comp_comm (φ.integrable_psi ξ)

def toComplex : Test ι ℝ →ₗ[ℝ] Test ι ℂ := map Complex.ofRealCLM

@[simp] theorem toComplex_apply (φ : Test ι ℝ) (x) : toComplex φ x = φ x := rfl
theorem gauge_toComplex_le (φ : Test ι ℝ) (k) : (toComplex φ).gauge k ≤ φ.gauge k := by simpa using! gauge_map_le Complex.ofRealCLM φ k

theorem conj_transform (φ : Test ι ℝ) (ξ) : conj (transform (toComplex φ) ξ) = transform (toComplex φ) (-ξ) := by
  simp only [transform_apply, ← integral_conj, smul_eq_mul, map_mul, conj_psi, toComplex_apply, Complex.conj_ofReal, neg_dotProduct]

def mirror : Test ι ℝ →ₗ[ℝ] Test ι ℝ := ⟨⟨fun φ => map Complex.reCLM (transform (toComplex φ)), by simp⟩, by simp⟩

theorem mirror_apply (φ : Test ι ℝ) (ξ) : mirror φ ξ = (transform (toComplex φ) ξ).re := rfl
theorem mirror_neg (φ : Test ι ℝ) (ξ) : mirror φ (-ξ) = mirror φ ξ := by rw [mirror_apply, ← conj_transform]; rfl

theorem mirror_eq (φ : Test ι ℝ) (ξ) : mirror φ ξ = ∫ x, (psi (ξ ⬝ᵥ x) : ℂ).re * φ x :=
  (φ.mirror_neg ξ).symm.trans ((integral_re ((toComplex φ).integrable_psi (-ξ))).symm.trans (by simp))

@[simp] theorem mirror_apply_zero (φ : Test ι ℝ) : mirror φ 0 = ∫ x, φ x := by simp [mirror_eq]

theorem toComplex_mirror (φ : Test ι ℝ) : toComplex (mirror φ) = transform (toComplex ((2⁻¹ : ℝ) • (φ + reflect φ))) := by
  rw [map_smul, transform.map_smul_of_tower, map_add, map_add, show toComplex (reflect φ) = reflect (toComplex φ) from rfl, transform_reflect]
  ext; simp [← conj_transform, mirror_apply, Complex.re_eq_add_conj]; ring

theorem transform_of_even {φ : Test ι ℝ} (h : ∀ x, φ (-x) = φ x) : transform (toComplex φ) = toComplex (mirror φ) := by
  rw [toComplex_mirror]; congr 2; ext; simp [h]; ring

theorem mirror_mirror (φ : Test ι ℝ) (x) : mirror (mirror φ) x = (φ x + φ (-x)) / 2 := by
  rw [mirror_apply, toComplex_mirror, transform_transform, toComplex_apply, Complex.ofReal_re]; simp; ring

@[simp] theorem integral_mirror (φ : Test ι ℝ) : ∫ x, mirror φ x = φ 0 := by rw [← mirror_apply_zero, mirror_mirror]; simp

theorem mirror_act [DecidableEq ι] (g : GL ι 𝔸) (φ : Test ι ℝ) : mirror (g • φ) = absDet g • dualGL g • mirror φ :=
  ext fun ξ => (congrArg Complex.re (transform_act g (toComplex φ) ξ)).trans (Complex.smul_re ..)

theorem mirror_dilate (a : 𝔸ˣ) (φ : Test ι ℝ) : mirror (dilate a φ) = inorm a ^ Fintype.card ι • dilate a⁻¹ (mirror φ) :=
  (congrArg (map Complex.reCLM) (transform_dilate a (toComplex φ))).trans (map_smul ..)

theorem level_mirror_dvd (φ : Test ι ℝ) : (mirror φ).level ∣ φ.level := (level_map_dvd ..).trans ((level_transform_dvd _).trans (level_map_dvd ..))

variable (ι) in
theorem gauge_mirror_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test ι ℝ, (mirror φ).gauge k ≤ C * φ.gauge l := by
  obtain ⟨l, C, p, h⟩ := gauge_transform_le ι ℂ k
  exact ⟨l, C, p, fun φ => (gauge_map_le ..).trans (by grw [Complex.reCLM_norm, one_mul, h, gauge_toComplex_le])⟩

def sobolev (φ : Test ι ℝ) (k : ℕ) : ℝ := max (φ.gauge k) ((mirror φ).gauge k)

theorem sobolev_mirror_le (φ : Test ι ℝ) (k) : (mirror φ).sobolev k ≤ φ.sobolev k := by
  refine max_le (le_max_right ..) (le_max_of_le_left ?_)
  rw [show mirror (mirror φ) = (2⁻¹ : ℝ) • (φ + reflect φ) by ext; simp [mirror_mirror]; ring]
  refine gauge_le ((level_smul_dvd ..).trans (level_add_dvd dvd_rfl φ.level_reflect_dvd)) (by simp) ?_
  grw [seminorm_smul, seminorm_add_le, seminorm_reflect_le]; simp; linarith

theorem sobolev_act_le [DecidableEq ι] (g : GL ι 𝔸) (k : ℕ) : ∃ C > 0, ∀ φ : Test ι ℝ, (g • φ).sobolev k ≤ C * φ.sobolev k := by
  obtain ⟨A, p, a⟩ := gauge_act_le (E := ℝ) g k
  obtain ⟨B, q, b⟩ := gauge_act_le (E := ℝ) (dualGL g) k
  refine ⟨max A (‖absDet g‖ * B), by positivity, fun φ => max_le ((a φ).trans ?_) ?_⟩
  · exact mul_le_mul (le_max_left ..) (le_max_left ..) (φ.gauge_nonneg k) (by positivity)
  · grw [mirror_act, Test.gauge_smul, b, ← mul_assoc]
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (Test.gauge_nonneg _ k) (by positivity)

variable (ι) in
theorem sobolev_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ φ : Test ι ℝ, φ.sobolev k ≤ C * φ.gauge l := by
  obtain ⟨l, C, p, h⟩ := gauge_mirror_le ι k
  refine ⟨k + l, C + 1, by positivity, fun φ => max_le ?_ ?_⟩ <;>
    nlinarith [φ.gauge_nonneg (k + l), h φ, φ.gauge_mono (k.le_add_right l), φ.gauge_mono (l.le_add_left k)]

end Grand.Test
