import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals
import Gln.GaussianModel.AllRanks.Column.Level
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents
import Gln.GaussianModel.AllRanks.Zeta.CuspFormPeriods
import Gln.GaussianModel.AllRanks.Zeta.LeftAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Grand.Zeta

open 𝔸 MeasureTheory Matrix Filter Topology Function
open GaussianFoundations.Ideles (arch)
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open Grand.Column (adelicColumnGL)
open scoped ENNReal

variable {n k : ℕ} {ι B B' : Type} [NormedAddCommGroup B] [NormedAddCommGroup B'] [NormedSpace ℂ B']

instance instCountableMatrixFinRat : Countable (Matrix (Fin n) (Fin k) ℚ) := inferInstanceAs (Countable (Fin n → Fin k → ℚ))

variable [HasField n]

def theta (F : Matrix (Fin n) (Fin k) 𝔸 → B) (γ : GA k (Fld n)) : B := ∑' t : Matrix (Fin n) (Fin k) ℚ, F (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1)

def thetas (F : ι → Matrix (Fin n) (Fin k) 𝔸 → B) (γ : GA k (Fld n)) : B := ∑' U, theta (F U) γ

structure Converges (F F' : ι → Matrix (Fin n) (Fin k) 𝔸 → B) : Prop where
  sparse : IsSparse fun γ => ∑' U, ‖theta (F U) γ‖ₑ
  dense : IsDense fun γ => ∑' U, ‖theta (F' U) γ‖ₑ

theorem theta_global (F : Matrix (Fin n) (Fin k) 𝔸 → B) (δ γ) : theta F (global δ * γ) = theta F γ := Column.tsum_rmul_global ..

theorem theta_rmul (F : Matrix (Fin n) (Fin k) 𝔸 → B) (γ δ : GA k (Fld n)) : theta (fun X => F (X *ᶠ δ.1)) γ = theta F (γ * δ) :=
  tsum_congr fun _ => congrArg F (Column.rmul_rmul ..)

theorem theta_ratGL_mul (F : Matrix (Fin n) (Fin k) 𝔸 → B) {δ : GL (Fin n) ℚ} (m : δ ∈ linearIn n ℚ) : theta (fun X => F ((ratGL δ).1 * X)) = theta F := by
  refine funext fun γ => .trans ?_ (Equiv.tsum_eq ⟨(δ.1 * ·), (δ⁻¹.1 * ·), fun t : Matrix (Fin n) (Fin k) ℚ => by simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
    fun t => by simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩ _)
  simp only [Equiv.coe_fn_mk, Matrix.map_mul]
  exact tsum_congr fun t => congrArg F (Column.mul_rmul (rationalGL_mem_linearGL.2 m) ..).symm

theorem resGL_ray (u : ℝ) : resGL n (ray u) = leftScalarRay u := by
  have : (RamanujanBound.Cusp.dilate (Fld n) (u / n)).1 = adeleInclusion n (Real.exp (u / n), 1) := GaussianFoundations.Ideles.Adele.ext (by simp) fun v => by
    obtain ⟨p, -, -, h⟩ := Restrict.exists_below (n := n) v
    rw [RamanujanBound.Cusp.ev_dilate]
    have := (h ((Real.exp (u / n), 1) - 1)).2 (by simp)
    rwa [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, RingHom.map_one, sub_eq_zero, eq_comm] at this
  refine Units.ext (.trans ?_ (adeleMulMatrix_adeleInclusion n _))
  rw [val_restrictScalarsGL, ray, Cusp.scale_eq_torus, RamanujanBound.Cusp.coe_torus, ← Nat.cast_mul, fieldRank_mul_finrank, this, adeleMulMatrix_eq]; rfl

theorem rmul_ray (X : Matrix (Fin n) (Fin (frank n)) 𝔸) (u : ℝ) : X *ᶠ (ray u : GA (frank n) (Fld n)).1 = (leftScalarRay u : GL (Fin n) 𝔸).1 * X := by
  obtain ⟨Y, rfl⟩ := (Column.cols n).surjective X
  rw [← resGL_ray, Column.restrictScalarsGL_mul_cols, Column.rmul_cols, ray, Cusp.scale_eq_torus, RamanujanBound.Cusp.coe_torus]
  exact congrArg _ (Matrix.ext fun i j => by simp [mul_comm])

theorem theta_ray_mul (F : Matrix (Fin n) (Fin (frank n)) 𝔸 → B) (u γ) : theta F (ray u * γ) = theta (fun X => F ((leftScalarRay u : GL (Fin n) 𝔸).1 * X)) γ := by
  simp only [(ray_comm u γ).eq, ← theta_rmul, rmul_ray]

theorem tsum_enorm_le {f : ι → B} {c : ι → ℝ} {C : ℝ} (s : HasSum c C) (h : ∀ U, ‖f U‖ ≤ c U) : ∑' U, ‖f U‖ₑ ≤ .ofReal C := by
  rw [← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun U => (norm_nonneg _).trans (h U)) s.summable]
  exact ENNReal.tsum_le_tsum fun U => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h U)

variable (ι) in
theorem exists_summable [Fintype ι] : ∃ d : ℕ, Summable fun m : ι → ℤ => ((1 + ‖m‖) ^ d)⁻¹ := by
  classical
  have s : Summable fun m : ℤ => ((1 + ‖m‖) ^ 2)⁻¹ := by
    refine .of_nat_of_neg ?_ ?_ <;> simpa [add_comm] using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine ⟨2 * Fintype.card ι, summable_of_sum_le (c := ∏ _ : ι, ∑' m : ℤ, ((1 + ‖m‖) ^ 2)⁻¹) (fun _ => by dsimp; positivity) fun T => ?_⟩
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => s.sum_le_tsum (T.image (· i)) fun _ _ => by positivity)
  rw [Finset.prod_univ_sum]
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := T)
    (fun m h => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ h) fun _ _ _ => by positivity)
  rw [pow_mul, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const]; gcongr; exact norm_le_pi_norm ..

variable [NormedSpace ℂ B]

def face (i : Bool) (F : Matrix (Fin n) (Fin (k + 1)) 𝔸 → B) (X : Matrix (Fin n) (Fin k) 𝔸) : B :=
  if i then ∫ v : Fin n → 𝔸, F (of fun a => Fin.snoc (X a) (v a)) else F (of fun a => Fin.snoc (X a) 0)

omit [HasField n] in
theorem continuous_mat (F : Test (Fin n × Fin k) B) : Continuous F.mat := F.continuous.comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

variable (n k) in
theorem exists_turn_le : ∃ D ≠ 0, ∃ C ≥ 0, ∀ γ : GA k (Fld n), IsTidy γ → ∀ F : Test (Fin n × Fin k) B,
    (F.turn γ).level ∣ D * F.level ∧ ∀ d, (F.turn γ).seminorm d ≤ (C * size γ) ^ (2 * d) * F.seminorm d := by
  obtain ⟨D, ne, d⟩ := Column.exists_hasDen n k (classLevel_ne_zero (n := k) (E := Fld n))
  obtain ⟨C, p, c⟩ := Column.HasDen.distorts n k
  refine ⟨D, ne, 1 + n * k * (n * k) * C, by positivity, fun γ t F => ⟨(d γ t).level dvd_rfl, fun l => ?_⟩⟩
  refine ((c (d γ t) fun i j => ⟨le_size γ i j, size_inv γ ▸ le_size γ⁻¹ i j⟩).le (φ := F) (fun x => by rw [Column.inv_adelicColumnGL_mulVec]; rfl) l).trans ?_
  have o := one_le_size γ
  have := F.seminorm_nonneg l
  rw [← pow_mul]; gcongr
  exact max_le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) o) (by linarith)

theorem exists_majorant (F : Test (Fin n × Fin k) B) : ∃ (K : ℕ) (b : Matrix (Fin n) (Fin k) ℚ → ℝ), Summable b ∧ ∀ γ : GA k (Fld n),
    IsTidy γ → ∀ t : Matrix (Fin n) (Fin k) ℚ, ‖F.mat (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1)‖ ≤ size γ ^ K * b t := by
  obtain ⟨d, s⟩ := exists_summable (Fin n × Fin k)
  obtain ⟨D, ne, C, p, c⟩ := exists_turn_le (B := B) n k
  replace ne := mul_ne_zero ne F.level_pos.ne'
  replace c := (c · · F)
  generalize D * F.level = N at ne c
  have := F.seminorm_nonneg d
  let e (m : Fin n × Fin k → ℤ) : Matrix (Fin n) (Fin k) ℚ := of fun i j => (N : ℚ)⁻¹ * m (i, j)
  have inj : e.Injective := fun a b h => funext fun p => by simpa [e, ne] using congrFun₂ h p.1 p.2
  refine ⟨2 * d, _, (summable_extend_zero inj).2 (s.mul_left (N ^ d * (C ^ (2 * d) * F.seminorm d))), fun γ q t => ?_⟩
  have b := one_le_size γ
  obtain ⟨v, w⟩ := c γ q
  rw [← Test.mat_turn]
  generalize F.turn γ = Φ at v w
  by_cases z : Φ.mat (t.map (algebraMap ℚ 𝔸)) = 0
  · rw [z, norm_zero]; exact mul_nonneg (by positivity) (by rw [Function.extend]; split_ifs; exacts [by positivity, le_rfl])
  choose m h using fun p : Fin n × Fin k => (algebraMap_mem_multiples.1 (mem_lattice.1 ((Test.hasLevel_iff.2 ⟨ne, v⟩).support z) p) : ∃ m : ℤ, (N : ℚ)⁻¹ * m = t p.1 p.2)
  have l := (Φ.le_seminorm d fun p => algebraMap ℚ 𝔸 (t p.1 p.2)).trans (w d)
  have entry (i j) : |(t i j : ℝ)| ≤ _ := PiLp.norm_apply_le (real fun p : Fin n × Fin k => algebraMap ℚ 𝔸 (t p.1 p.2)) (i, j)
  have pos := norm_nonneg (real fun p : Fin n × Fin k => algebraMap ℚ 𝔸 (t p.1 p.2))
  generalize ‖real fun p : Fin n × Fin k => algebraMap ℚ 𝔸 (t p.1 p.2)‖ = R at l entry pos
  have : ‖m‖ ≤ N * R := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
    rw [Int.norm_eq_abs, show (m p : ℝ) = N * (t p.1 p.2 : ℝ) by simp [← h, ne], abs_mul, Nat.abs_cast]; grw [entry]
  replace : 1 + ‖m‖ ≤ N * (1 + R) := by linarith [show (1 : ℝ) ≤ N from mod_cast ne.bot_lt]
  conv_rhs => rw [← show e m = t from Matrix.ext fun i j => h (i, j), inj.extend_apply, ← mul_assoc]
  rw [le_mul_inv_iff₀' (by positivity)]
  grw [this, mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by ring)

theorem summable_theta (F : Test (Fin n × Fin k) B) (γ : GA k (Fld n)) : Summable fun t : Matrix (Fin n) (Fin k) ℚ => ‖F.mat (t.map (algebraMap ℚ 𝔸) *ᶠ γ.1)‖ :=
  ((Test.summable_rat (F.turn γ)).comp_injective (Equiv.curry _ _ ℚ).symm.injective).congr fun t => congr(‖$(F.mat_turn γ (Matrix.map t (algebraMap ℚ 𝔸)))‖)

theorem exists_theta_le (F : Test (Fin n × Fin k) B) : ∃ K : ℕ, ∃ C ≥ 0, ∀ γ, IsTidy γ → ‖theta F.mat γ‖ ≤ C * size γ ^ K := by
  obtain ⟨K, b, s, h⟩ := exists_majorant F
  refine ⟨K, |∑' t, b t|, abs_nonneg _, fun γ q => (tsum_of_norm_bounded (s.hasSum.mul_left _) (h γ q)).trans ?_⟩
  have := size_pos γ
  grw [← le_abs_self, mul_comm]

theorem slow_theta (F : Test (Fin n × Fin k) B) : Slow (‖theta F.mat ·‖ₑ) :=
  have ⟨K, C, _, h⟩ := exists_theta_le F
  slow_of_le (K := K) (C := C) fun γ m => by simpa using ENNReal.ofReal_le_ofReal (h γ m)

omit [HasField n] in
open scoped Kronecker in
theorem gauge_slide_le (F : Test (Fin n × Fin k) B) {N : ℕ} (ne : N ≠ 0) (l : ℕ) : ∃ C, ∀ g : GL (Fin n) 𝔸,
    (∀ i j, (g.1 i j).2 ∈ multiples (N : ℚ)⁻¹ ∧ (g⁻¹.1 i j).2 ∈ multiples (N : ℚ)⁻¹) → (F.slide g 1).gauge l ≤ C * lsize g ^ (2 * l) := by
  refine ⟨N ^ l * (1 + n * k * (n * k)) ^ (2 * l) * F.gauge l, fun g m => ?_⟩
  let P (g : GL (Fin n) 𝔸) := g.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) 𝔸)
  have b {g : GL (Fin n) 𝔸} (m : ∀ i j, (g.1 i j).2 ∈ multiples (N : ℚ)⁻¹) (i j) : (P g i j).2 ∈ multiples (N : ℚ)⁻¹ ∧ |(P g i j).1| ≤ lsize g := by
    by_cases e : i.2 = j.2 <;> simp [P, one_apply, e, m, abs_entry_le_leftSize, (leftSize_pos g).le]
  have o := one_le_leftSize g
  have := F.gauge_nonneg l
  refine ((Test.LevelSeminormBound.of_entries (P := P g) (Q := P g⁻¹) (fun x => by simp [P, ← mul_kronecker_mul]) ne (b (m · · |>.1)) (leftSize_inv g ▸ b (m · · |>.2))).gauge_le
    (φ := F) (ψ := F.slide g 1) (fun x => congrArg F (funext fun p => by simp [P, mulVec, dotProduct, Fintype.sum_prod_type, one_apply, mul_apply])) l).trans ?_
  rw [mul_pow, ← pow_mul, mul_right_comm _ (F.gauge l), mul_assoc _ _ (lsize g ^ _), ← mul_pow]
  gcongr
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) o) (by linarith)

omit [HasField n] in
theorem exists_split (F : Test (Fin n × Fin (k + 1)) B) : ∃ G : Test (Fin n × Fin k ⊕ Fin n) B,
    ∀ (X : Matrix (Fin n) (Fin k) 𝔸) v, G (Sum.elim (fun p => X p.1 p.2) v) = F.mat (of fun a => Fin.snoc (X a) (v a)) :=
  ⟨F.comp (LinearMap.funLeft 𝔸 𝔸 fun p : Fin n × Fin (k + 1) => p.2.lastCases (.inr p.1) fun j => .inl (p.1, j))
    ⟨LinearMap.funLeft 𝔸 𝔸 (Sum.elim (fun p : Fin n × Fin k => (p.1, p.2.castSucc)) (·, .last k)), fun x => funext <| by rintro (_ | _) <;> simp⟩,
    fun X v => congrArg F (funext fun ⟨i, j⟩ => by cases j using Fin.lastCases <;> simp)⟩

omit [HasField n] in
theorem exists_face (i) (F : Test (Fin n × Fin (k + 1)) B) [CompleteSpace B] : ∃ F₀ : Test (Fin n × Fin k) B, F₀.mat = face i F.mat := by
  obtain ⟨G, e⟩ := exists_split F
  cases i
  · exact ⟨G.restrict, funext fun X => e X 0⟩
  · exact ⟨G.marginal, funext fun X => (G.marginal_apply _).trans (congrArg _ (funext (e X)))⟩

omit [HasField n] in
theorem integrable_face (F : Test (Fin n × Fin (k + 1)) B) (X : Matrix (Fin n) (Fin k) 𝔸) :
    Integrable fun v : Fin n → 𝔸 => F.mat (of fun a => Fin.snoc (X a) (v a)) :=
  have ⟨G, e⟩ := exists_split F; (G.fibre fun p => X p.1 p.2).integrable.congr (.of_forall fun v => (G.fibre_apply ..).trans (e X v))

variable [CompleteSpace B]

theorem continuous_of_tidy {X : Type} [TopologicalSpace X] {𝓕 : GA k (Fld n) → X} (l : ∀ δ γ, 𝓕 (global δ * γ) = 𝓕 γ)
    (c : ∀ γ, IsTidy γ → ContinuousAt 𝓕 γ) : Continuous 𝓕 := continuous_iff_continuousAt.2 fun γ => by
  obtain ⟨δ, m⟩ := exists_tidy γ
  simpa only [comp_def, l] using (c _ m).comp (continuous_const_mul (global δ)).continuousAt

theorem continuousAt_tsum {𝓕 : ι → GA k (Fld n) → B} (d : ∀ U, Continuous (𝓕 U)) {c : ι → ℝ} (s : Summable c) {b : GA k (Fld n) → ℝ} (e : Continuous b)
    (h : ∀ U γ, IsTidy γ → ‖𝓕 U γ‖ ≤ c U * b γ) {γ} (m : IsTidy γ) : ContinuousAt (∑' U, 𝓕 U ·) γ :=
  (continuousOn_tsum (s := {δ | IsTidy δ} ∩ {δ | |b δ| < |b γ| + 1}) (fun U => (d U).continuousOn) (s.abs.mul_right (|b γ| + 1))
    fun U δ m => by grw [h U δ m.1, le_abs_self (c U * _), abs_mul, show |b δ| < _ from m.2]).continuousAt
    ((isOpen_tidy.inter (isOpen_lt e.abs continuous_const)).mem_nhds ⟨m, lt_add_one |b γ|⟩)

theorem continuous_theta (F : Test (Fin n × Fin k) B) : Continuous (theta F.mat) :=
  have ⟨K, b, s, h⟩ := exists_majorant F
  continuous_of_tidy (theta_global _) fun _ => continuousAt_tsum (fun _ => (continuous_mat F).comp (Column.continuous_rmul continuous_const Units.continuous_val)) s
    (b := fun γ => size γ ^ K) (by fun_prop) fun t γ m => by simpa [mul_comm] using h γ m t

theorem measurable_theta (F : Test (Fin n × Fin k) B) : StronglyMeasurable (theta F.mat) := (continuous_theta F).stronglyMeasurable

theorem continuous_thetas {F : ι → Test (Fin n × Fin k) B} {c : ι → ℝ} (s : Summable c) {b : GA k (Fld n) → ℝ} (e : Continuous b)
    (h : ∀ U γ, IsTidy γ → ‖theta (F U).mat γ‖ ≤ c U * b γ) : Continuous (thetas fun U => (F U).mat) :=
  continuous_of_tidy (by simp [thetas, theta_global]) fun _ => continuousAt_tsum (fun U => continuous_theta (F U)) s e h

theorem theta_map (L : B →L[ℂ] B') (F : Test (Fin n × Fin k) B) : theta (fun X => L (F.mat X)) = fun γ => L (theta F.mat γ) :=
  funext fun γ => (L.map_tsum (summable_theta F γ).of_norm).symm

theorem summable_thetas [NeZero k] {F : ι → Test (Fin n × Fin k) B} (h : Slow fun γ => ∑' U, ‖theta (F U).mat γ‖ₑ) (γ) : Summable fun U => theta (F U).mat γ := by
  obtain ⟨δ, m⟩ := exists_tidy γ
  obtain ⟨K, C, h⟩ := h (Real.log (detNorm γ))
  have := h ((ray (Real.log (detNorm γ)))⁻¹ * (global δ * γ)) ⟨by simpa [← ray_neg] using m, by simp [← ray_neg, Real.exp_neg, Real.exp_log (detNorm_pos γ)]⟩
  simp only [mul_inv_cancel_left, theta_global] at this
  exact .of_enorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this)

theorem thetas_map [NeZero k] (L : B →L[ℂ] B') {F : ι → Test (Fin n × Fin k) B} (h : Slow fun γ => ∑' U, ‖theta (F U).mat γ‖ₑ) :
    thetas (fun U X => L ((F U).mat X)) = fun γ => L (thetas (fun U => (F U).mat) γ) := by
  ext γ; simp only [thetas, theta_map, L.map_tsum (summable_thetas h γ)]

theorem tsum_map_le (L : B →L[ℂ] B') (F : ι → Test (Fin n × Fin k) B) (γ) : ∑' U, ‖theta (fun X => L ((F U).mat X)) γ‖ₑ ≤ ‖L‖₊ * ∑' U, ‖theta (F U).mat γ‖ₑ := by
  simp only [theta_map, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun _ => L.le_opENorm _

end Grand.Zeta
