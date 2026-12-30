import Gln.GaussianModel.AllRanks.Column.Fourier
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Measure
import Gln.GaussianModel.AllRanks.ThetaLift.Poisson

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Column
open Matrix 𝔸 Automorphic
open MeasureTheory hiding integral
open NumberField.mixedEmbedding (mixedSpace)
open GaussianFoundations.Ideles (Adele arch withArch integral small)
open RamanujanBound.Cusp (GA)
open Edge (Mat IsRapid IsBruhat hat)
open Test (turn slide fieldFourierTransform)
open scoped Classical SchwartzMap

variable {n j N : ℕ} [HasField n]

variable (n j) in
def flatten : (Fin (frank n) × Fin j → Adele (Fld n)) ≃ₜ+ (Fin n × Fin j → 𝔸) where
  toFun y p := cols n (of y.curry) p.1 p.2
  invFun x p := (cols n).symm (of x.curry) p.1 p.2
  left_inv y := funext fun p => congrFun₂ ((cols n).symm_apply_apply (of y.curry)) p.1 p.2
  right_inv x := funext fun p => congrFun₂ ((cols n).apply_symm_apply (of x.curry)) p.1 p.2
  map_add' y z := funext fun p => congrFun₂ ((cols n).map_add (of y.curry) (of z.curry)) p.1 p.2
  continuous_toFun := continuous_pi fun _ => (continuous_cols.comp (continuous_matrix fun _ _ => continuous_apply _)).matrix_elem ..
  continuous_invFun := continuous_pi fun _ => (continuous_cols_symm.comp (continuous_matrix fun _ _ => continuous_apply _)).matrix_elem ..

theorem integral_cols {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Matrix (Fin n) (Fin j) 𝔸 → B) :
    ∫ y : Fin (frank n) × Fin j → Adele (Fld n), f (cols n (of y.curry)) = ∫ x : Fin n × Fin j → 𝔸, f (of x.curry) :=
  (Restrict.measurePreserving_of_rat (flatten n j) (((Equiv.curry ..).trans of).trans <| (rationalColumns n).toEquiv.trans ((Equiv.curry ..).trans of).symm)
    fun t => funext fun p => congrFun₂ (cols_rat (of t.curry)) p.1 p.2).integral_comp (flatten n j).toHomeomorph.measurableEmbedding fun x => f (of x.curry)

set_option backward.isDefEq.respectTransparency true in
variable (n j) in
def realCols : (Fin (frank n) × Fin j → mixedSpace (Fld n)) ≃L[ℝ] Euc (Fin n × Fin j) := LinearEquiv.toContinuousLinearEquiv
  { toFun y := .toLp 2 fun p => realVectorCoords n (fun i => y (i, p.2)) p.1
    invFun x p := (realVectorCoords n).symm (fun i => x (i, p.2)) p.1
    left_inv y := by simp
    right_inv x := by simp
    map_add' y z := PiLp.ext fun p => congrFun (map_add (realVectorCoords n) (fun i => y (i, p.2)) fun i => z (i, p.2)) p.1
    map_smul' r y := PiLp.ext fun p => congrFun (map_smul (realVectorCoords n) r fun i => y (i, p.2)) p.1 }

theorem real_cols (Y : Mat (frank n) j (Fld n)) : real (fun p => cols n Y p.1 p.2) = realCols n j fun p => arch (Y p.1 p.2) :=
  PiLp.ext fun p => (congrArg Prod.fst (cols_apply ..)).trans congr($(real_adelicCoordinates n (Y · p.2)) p.1)

theorem cols_restrictionIndexEquiv (Y : Mat (frank n) j (Fld n)) (i a c) : cols n Y (restrictionIndexEquiv n (i, a)) c = adeleCoordEquiv n (Y i c) a := by simp [cols_apply]

theorem integral_of_adeleCoordEquiv (m : N ≠ 0) {x} (h : ∀ a, (adeleCoordEquiv n x a).2 ∈ multiples (N : ℚ)⁻¹) : (latticeDenominator n * N : ℕ) * x ∈ integral (Fld n) := by
  rw [Nat.cast_mul, mul_assoc]
  exact latticeDenominator_mul_mem_integral fun a => by rw [adeleCoordEquiv_nat_mul, ← mem_multiples_inv m]; exact h a

theorem adeleCoordEquiv_of_integral (m : N ≠ 0) {x : Adele (Fld n)} (h : N * x ∈ integral (Fld n)) (a) : (adeleCoordEquiv n x a).2 ∈ multiples ((latticeDenominator n * N : ℕ) : ℚ)⁻¹ := by
  rw [mem_multiples_inv (mul_ne_zero (latticeDenominator_ne_zero n) m), Nat.cast_mul, mul_assoc, ← adeleCoordEquiv_nat_mul]; exact latticeDenominator_adeleCoordEquiv h a

theorem mem_multiples_iff_mul {K : Type} [Field K] [NumberField K] (m : N ≠ 0) {x : Adele K} : x ∈ GaussianFoundations.Ideles.multiples K N ↔ ∃ y ∈ integral K, N * y = x := by
  refine ⟨fun h => ⟨algebraMap K _ (N : K)⁻¹ * x, fun v => ?_, ?_⟩, ?_⟩
  · rw [map_mul, GaussianFoundations.Ideles.ev_algebraMap, map_inv₀, map_natCast, norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (h v) (norm_nonneg _)
  · rw [← map_natCast (algebraMap K _), ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mod_cast m), map_one, one_mul]
  · rintro ⟨y, h, rfl⟩ v
    rw [map_mul, norm_mul, map_natCast]; exact mul_le_of_le_one_right (norm_nonneg _) (h v)

theorem adeleCoordEquiv_of_multiple (m : N ≠ 0) {x} (h : x ∈ GaussianFoundations.Ideles.multiples (Fld n) (latticeDenominator n * N)) (a) : (adeleCoordEquiv n x a).2 ∈ multiples N := by
  obtain ⟨y, i, rfl⟩ := (mem_multiples_iff_mul (mul_ne_zero (latticeDenominator_ne_zero n) m)).1 h
  exact ⟨_, latticeDenominator_adeleCoordEquiv i a, by rw [adeleCoordEquiv_nat_mul]; simp [Algebra.smul_def]; ring⟩

theorem multiple_of_adeleCoordEquiv (m : N ≠ 0) {x} (h : ∀ a, (adeleCoordEquiv n x a).2 ∈ multiples (latticeDenominator n * N : ℕ)) : x ∈ GaussianFoundations.Ideles.multiples (Fld n) N := by
  obtain ⟨y, rfl⟩ : (N : Adele (Fld n)) ∣ x := (map_natCast (algebraMap (Fld n) (Adele (Fld n))) N ▸ (Nat.cast_ne_zero.2 m).isUnit.map _).dvd
  refine (mem_multiples_iff_mul m).2 ⟨y, mem_integral_of_adeleCoordEquiv fun a => ?_, rfl⟩
  have := h a
  rwa [adeleCoordEquiv_nat_mul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_multiples_iff (mod_cast m), mul_comm _ N, Nat.cast_mul,
    inv_mul_cancel_left₀ (mod_cast m)] at this

def lift (Ψ : Test (Fin n × Fin j) ℂ) (Y : Mat (frank n) j (Fld n)) : ℂ := Ψ.mat (cols n Y)

variable (Ψ : Test (Fin n × Fin j) ℂ)

theorem lift_apply (Y) : lift Ψ Y = Ψ.mat (cols n Y) := rfl
theorem mat_eq_lift : Ψ.mat = fun X => lift Ψ ((cols n).symm X) := by simp [lift]
theorem lift_injective : Function.Injective (lift (n := n) (j := j)) := fun _ _ h => Test.mat_ext fun _ => by simp only [mat_eq_lift, h]
theorem lift_turn (γ : GA j (Fld n)) (Y) : lift (turn γ Ψ) Y = lift Ψ (Y * γ.1) := by simp [lift, rmul_cols]
theorem lift_slide (g) (Y) : lift (slide (resGL n g) 1 Ψ) Y = lift Ψ (g.1 * Y) := by simp [lift, restrictScalarsGL_mul_cols]
theorem integral_lift : ∫ y : Fin (frank n) × Fin j → Adele (Fld n), lift Ψ (of y.curry) = ∫ x, Ψ x := integral_cols Ψ.mat
@[fun_prop] theorem continuous_lift : Continuous (lift Ψ) := Ψ.continuous.comp (continuous_pi fun _ => continuous_cols.matrix_elem ..)

variable {Ψ} in
theorem lift_support (l : Ψ.level ∣ N) {Y} (z : lift Ψ Y ≠ 0) (i c) : (latticeDenominator n * N : ℕ) * Y i c ∈ integral (Fld n) :=
  Tate.integral_of_dvd (integral_of_adeleCoordEquiv Ψ.level_ne_zero fun a => cols_restrictionIndexEquiv Y i a c ▸ mem_lattice.1 (Ψ.hasLevel.support z) (restrictionIndexEquiv n (i, a), c)) (mul_dvd_mul_left _ l)

variable {Ψ} in
theorem lift_periodic (l : Ψ.level ∣ N) {X Y : Mat (frank n) j (Fld n)} (h : ∀ i c, X i c - Y i c ∈ small (Fld n) (latticeDenominator n * N) 0) : lift Ψ X = lift Ψ Y := by
  refine Ψ.hasLevel.periodic ?_ (mem_lattice.2 (Prod.forall.2 ((forall_restrictionIndexEquiv n).2 fun i a c => ?_)))
  · rw [real_cols, real_cols]; exact congrArg _ (funext fun p => by simpa [sub_eq_zero] using (h p.1 p.2).1)
  · simpa [cols_restrictionIndexEquiv] using adeleCoordEquiv_of_multiple Ψ.level_ne_zero (GaussianFoundations.Ideles.multiples_le (mul_dvd_mul_left _ l) (h i c).2) a

variable (n j) in
theorem lift_decay (k : ℕ) : ∃ C > 0, ∀ (Ψ : Test (Fin n × Fin j) ℂ) Y,
    (1 + ‖fun p : Fin (frank n) × Fin j => arch (Y p.1 p.2)‖) ^ k * ‖lift Ψ Y‖ ≤ C * Ψ.seminorm k := by
  obtain ⟨C, p, h⟩ := (realCols n j).symm.toContinuousLinearMap.bound
  refine ⟨(1 + C) ^ k, by positivity, fun Ψ Y => ?_⟩
  grw [← Ψ.le_seminorm k fun p => cols n Y p.1 p.2, ← mul_assoc, ← mul_pow, real_cols]
  have := h (realCols n j fun p => arch (Y p.1 p.2))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
  unfold lift Test.mat; gcongr
  linarith [norm_nonneg (realCols n j fun p => arch (Y p.1 p.2))]

theorem rapid_lift : IsRapid (lift Ψ) := ⟨(continuous_lift Ψ).comp (continuous_matrix fun _ _ => continuous_apply _),
  ⟨_, mul_ne_zero (latticeDenominator_ne_zero n) Ψ.level_ne_zero, fun _ z p => lift_support dvd_rfl z p.1 p.2⟩,
  fun k => have ⟨_, _, h⟩ := lift_decay n j k; ⟨_, fun y => h Ψ (of y.curry)⟩⟩

theorem lift_fieldFourierTransform (Y) : lift (fieldFourierTransform Ψ) Y = hat (lift Ψ) (algebraMap (Fld n) (Adele (Fld n)) (fdiff n) • Y)ᵀ := by
  rw [lift, Test.mat_fieldFourierTransform, Test.mat, Test.transform_apply]
  refine (integral_cols fun X => (psi (-((fun p : Fin n × Fin j => ((twist n).1 * cols n Y) p.1 p.2) ⬝ᵥ fun p => X p.1 p.2)) : ℂ) • Ψ.mat X).symm.trans ?_
  refine congrArg _ (funext fun y => (mul_comm ..).trans (congrArg (fun z : Circle => lift Ψ (of y.curry) * z) ?_))
  rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
  congr 1
  convert psi_adelicLinearForm₂ n (∑ c, (fun i => y (i, c)) ⬝ᵥ (Y · c)) using 2
  · simp only [map_sum, adelicLinearForm₂_dot]
    simp [dotProduct, Fintype.sum_prod_type_right, val_twist, cols_apply, mulVec_diagonal, mul_comm]
  · simp only [dotProduct, Fintype.sum_prod_type_right, Finset.mul_sum, transpose_apply, Matrix.smul_apply, smul_eq_mul]
    congr! 2; ring

def tate : Test (Fin n × Fin j) ℂ := turn (.scalar _ (GaussianFoundations.Ideles.diag (fdiff n)⁻¹)) (fieldFourierTransform Ψ)

theorem hat_lift (Y) : hat (lift Ψ) Yᵀ = lift (tate Ψ) Y := by
  rw [tate, lift_turn, lift_fieldFourierTransform]
  congr 2; refine Matrix.ext fun i c => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact (Units.inv_mul_cancel_right (Y i c) (GaussianFoundations.Ideles.diag (fdiff n))).symm.trans (congrArg (· * _) (mul_diagonal (fun _ => _) Y i c).symm)

variable (n j) in
theorem level_tate : ∃ D ≠ 0, ∀ Ψ : Test (Fin n × Fin j) ℂ, (tate Ψ).level ∣ D * Ψ.level :=
  have ⟨D, _, d⟩ := Test.LevelSeminormBound.of_unit (adelicColumnGL n (j := j) (.scalar _ (GaussianFoundations.Ideles.diag (fdiff n)⁻¹)))⁻¹
  ⟨D, d.ne_zero, fun Ψ => (d.dvd fun x => by rw [tate, Test.turn_eq, Test.act_apply]).trans (mul_dvd_mul_left D (Test.level_fieldFourierTransform_dvd Ψ))⟩

variable (n j) in
theorem gauge_tate_le (k : ℕ) : ∃ l, ∃ C > 0, ∀ Ψ : Test (Fin n × Fin j) ℂ, (tate Ψ).gauge k ≤ C * Ψ.gauge l := by
  obtain ⟨l, C, p, h⟩ := Test.gauge_fieldFourierTransform_le n (Fin j) ℂ k
  obtain ⟨A, q, a⟩ := Test.gauge_act_le (E := ℂ) (adelicColumnGL n (j := j) (.scalar _ (GaussianFoundations.Ideles.diag (fdiff n)⁻¹))) k
  exact ⟨l, A * C, by positivity, fun Ψ => by grw [tate, Test.turn_eq, a, h, mul_assoc]⟩

theorem bruhat_lift : IsBruhat (lift Ψ) := by
  have h (Φ : Mat (frank n) j (Fld n) → ℂ) (a : IsRapid Φ) (b : IsRapid fun Y : Mat (frank n) j (Fld n) => hat Φ Yᵀ) : IsBruhat Φ := ⟨a, b⟩
  exact h _ (rapid_lift Ψ) (by rw [funext (hat_lift Ψ)]; exact rapid_lift _)

theorem exists_lift {Φ : Mat (frank n) j (Fld n) → ℂ} (m : N ≠ 0) (s : ∀ Y, Φ Y ≠ 0 → ∀ i c, N * Y i c ∈ integral (Fld n))
    (p : ∀ X Y : Mat (frank n) j (Fld n), (∀ i c, X i c - Y i c ∈ small (Fld n) N 0) → Φ X = Φ Y)
    (h : ∀ Y : Mat (frank n) j (Fld n), ∃ f : 𝓢(Fin (frank n) × Fin j → mixedSpace (Fld n), ℂ), ∀ u, Φ (of fun i c => withArch (u (i, c)) (Y i c)) = f u) :
    ∃ Ψ : Test (Fin n × Fin j) ℂ, Ψ.level ∣ latticeDenominator n * N ∧ lift Ψ = Φ := by
  have e (y : Fin (frank n) × Fin j → Adele (Fld n)) (i a c) : finite (flatten n j y) (restrictionIndexEquiv n (i, a), c) = (adeleCoordEquiv n (y (i, c)) a).2 := congrArg Prod.snd (cols_restrictionIndexEquiv (of y.curry) i a c)
  have r (y : Fin (frank n) × Fin j → Adele (Fld n)) : real (flatten n j y) = realCols n j fun p => arch (y p) := real_cols (of y.curry)
  have l : Test.HasLevel (fun x => Φ (of ((flatten n j).symm x).curry)) (latticeDenominator n * N) := by
    refine ⟨mul_ne_zero (latticeDenominator_ne_zero n) m, fun {x} z => ?_, fun {x y} a b => p _ _ fun i c => ?_⟩ <;> obtain ⟨x, rfl⟩ := (flatten n j).surjective x
    · exact mem_lattice.2 (Prod.forall.2 ((forall_restrictionIndexEquiv n).2 fun i a c => e x i a c ▸ adeleCoordEquiv_of_integral m (by simpa using s _ z i c) a))
    obtain ⟨y, rfl⟩ := (flatten n j).surjective y
    rw [r, r, (realCols n j).injective.eq_iff] at a
    simp only [ContinuousAddEquiv.symm_apply_apply, of_apply, Function.curry_apply]
    refine ⟨by simpa [sub_eq_zero] using congrFun a (i, c), multiple_of_adeleCoordEquiv m fun a => ?_⟩
    simpa only [Pi.sub_apply, e, map_sub, Prod.snd_sub] using mem_lattice.1 b (restrictionIndexEquiv n (i, a), c)
  refine ⟨⟨_, ⟨_, l⟩, fun y => ?_⟩, Test.HasLevel.dvd l, funext fun Y => congrArg Φ ((cols n).symm_apply_apply Y)⟩
  obtain ⟨z, q⟩ := (flatten n j).surjective (𝔸.vec 0 y)
  obtain ⟨f, h⟩ := h (of z.curry)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (realCols n j).symm f, fun u => .trans ?_ (h _)⟩
  suffices 𝔸.vec u y = flatten n j fun p => withArch ((realCols n j).symm u p) (z p) by simp only [this, ContinuousAddEquiv.symm_apply_apply]; rfl
  refine ext_parts (by simp [r]) ((congrArg finite q).symm.trans (funext (Prod.forall.2 ((forall_restrictionIndexEquiv n).2 fun i a c => ?_))))
  rw [e, e]; exact finite_adeleCoordEquiv_eq.2 (by simp) a

end Grand.Column
