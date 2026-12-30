import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.WeierstrassCurve.VariableChangePointEquiv
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace PointMapAdditivity
variable {K K' : Type} [Field K] [Field K']

lemma some_congr {W : WeierstrassCurve K} {x y x' y' : K} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Point.some x y h : Pt W) = Point.some x' y' h' := by subst hx hy; rfl

lemma ns (σ : K →+* K') {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (hW : W.map σ = W') {x y : K}
    (h : W.toAffine.Nonsingular x y) : W'.toAffine.Nonsingular (σ x) (σ y) := by
  subst hW; exact (map_nonsingular W.toAffine σ.injective x y).2 h

lemma pointMap_some₂ (σ : K →+* K') {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (hW : W.map σ = W')
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    pm W W' σ (.some x y h) = .some (σ x) (σ y) (ns σ hW h) := by
  simp only [pm, dif_pos (ns σ hW h)]

lemma pointMap_zero (σ : K → K') (W : WeierstrassCurve K) (W' : WeierstrassCurve K') :
    pm W W' σ 0 = 0 := rfl

lemma pointMap_add₂ (σ : K →+* K') (W : WeierstrassCurve K) (P Q : Pt W) :
    pm W (W.map σ) σ (P + Q) = pm W (W.map σ) σ P + pm W (W.map σ) σ Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change pm W _ σ (0 + Q) = pm W _ σ 0 + _
    simp [pointMap_zero]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change pm W _ σ (_ + 0) = _ + pm W _ σ 0
    simp [pointMap_zero]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, pointMap_some₂ σ rfl, pointMap_some₂ σ rfl,
      Point.add_of_Y_eq (congrArg σ hxy.1) (by rw [hxy.2, map_negY]), pointMap_zero]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := fun h => hxy
      ⟨σ.injective h.1, σ.injective (by rw [h.2, map_negY])⟩
    rw [Point.add_some hxy, pointMap_some₂ σ rfl, pointMap_some₂ σ rfl, pointMap_some₂ σ rfl, Point.add_some hxy']
    exact some_congr (by rw [map_slope, map_addX]) (by rw [map_slope, map_addY])

lemma pointMap_injective₂ (σ : K →+* K') (W : WeierstrassCurve K) : Function.Injective (pm W (W.map σ) σ) := by
  intro P Q h
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rw [pointMap_some₂ σ rfl] at h; cases h
  · rw [pointMap_some₂ σ rfl] at h; cases h
  · rw [pointMap_some₂ σ rfl, pointMap_some₂ σ rfl] at h
    injection h with e₁ e₂
    exact some_congr (σ.injective e₁) (σ.injective e₂)

lemma xc_pm_eq_map_xc (σ : K →+* K') (W : WeierstrassCurve K) (P : Pt W) :
    xc (pm W (W.map σ) σ P) = σ (xc P) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · simp [xc, pm]
  · rw [pointMap_some₂ σ rfl]; rfl

variable (C : VariableChange K) (W : WeierstrassCurve K)

lemma vc_negY (x y : K) : variableChangeY C x ((C • W).toAffine.negY x y) =
    W.toAffine.negY (variableChangeX C x) (variableChangeY C x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [variableChangeX, variableChangeY, negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

lemma vc_addX (x₁ x₂ ℓ : K) : W.toAffine.addX (variableChangeX C x₁) (variableChangeX C x₂) (C.u * ℓ + C.s) =
    variableChangeX C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [variableChangeX, addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp; ring

lemma vc_addY (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (variableChangeX C x₁) (variableChangeX C x₂) (variableChangeY C x₁ y₁) (C.u * ℓ + C.s) =
    variableChangeY C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [variableChangeX, variableChangeY, addX, addY, negAddY, negY, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

lemma vc_slope {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (variableChangeX C x₁) (variableChangeX C x₂) (variableChangeY C x₁ y₁) (variableChangeY C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy' : variableChangeY C x₁ y₁ ≠ W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₂) := by
      rw [← vc_negY]; exact fun h => hy (by simpa using congrArg (vcYInv C (variableChangeX C x₁)) h)
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hD : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD' : variableChangeY C x₁ y₁ - W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₁) ≠ 0 := sub_ne_zero.2 hy'
    have eD : variableChangeY C x₁ y₁ - W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [variableChangeX, variableChangeY, negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
      field_simp; ring
    have eN : 3 * variableChangeX C x₁ ^ 2 + 2 * W.a₂ * variableChangeX C x₁ + W.a₄ - W.a₁ * variableChangeY C x₁ y₁ =
        (C.u : K) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * (variableChangeY C x₁ y₁ - W.toAffine.negY (variableChangeX C x₁) (variableChangeY C x₁ y₁)) := by
      simp only [variableChangeX, variableChangeY, negY, variableChange_a₁, variableChange_a₂,
        variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp; ring
    rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy', eN, add_div, mul_div_cancel_right₀ _ hD', eD]
    field_simp
  · have hx' : variableChangeX C x₁ ≠ variableChangeX C x₂ := fun h => hx (by simpa using congrArg (vcXInv C) h)
    rw [slope_of_X_ne hx, slope_of_X_ne hx']
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    have : (C.u : K) ^ 2 * x₁ + C.r - ((C.u : K) ^ 2 * x₂ + C.r) ≠ 0 := by
      simpa [variableChangeX, sub_eq_zero] using hx'
    simp only [variableChangeX, variableChangeY]
    field_simp
    ring

lemma vc_add (P Q : Pt (C • W)) :
    Point.vcFun C W (P + Q) = Point.vcFun C W P + Point.vcFun C W Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change Point.vcFun C W (0 + Q) = Point.vcFun C W 0 + _
    simp
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change Point.vcFun C W (_ + 0) = _ + Point.vcFun C W 0
    simp
  by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Point.add_of_Y_eq (congrArg _ hxy.1) (by rw [hxy.1, hxy.2, vc_negY])).symm
  · have hxy' : ¬(variableChangeX C x₁ = variableChangeX C x₂ ∧ variableChangeY C x₁ y₁ = W.toAffine.negY (variableChangeX C x₂) (variableChangeY C x₂ y₂)) := by
      rintro ⟨e₁, e₂⟩
      have e₃ : x₁ = x₂ := by simpa using congrArg (vcXInv C) e₁
      subst e₃
      rw [← vc_negY] at e₂
      exact hxy ⟨rfl, by simpa using congrArg (vcYInv C (variableChangeX C x₁)) e₂⟩
    rw [Point.add_some hxy]
    refine Eq.trans ?_ (Point.add_some hxy').symm
    exact some_congr (by rw [vc_slope C W h₁.1 h₂.1 hxy, vc_addX])
      (by rw [vc_slope C W h₁.1 h₂.1 hxy, vc_addY])

def variableChangeAddEquiv : Pt (C • W) ≃+ Pt W :=
  { Point.variableChangeEquiv C W with map_add' := vc_add C W }

lemma variableChangeAddEquiv_some {x y : K} (h : (C • W).toAffine.Nonsingular x y) : variableChangeAddEquiv C W (.some x y h) =
    .some (variableChangeX C x) (variableChangeY C x y) ((nonsingular_variableChange_iff x y).mp h) := rfl

theorem pm_holds₂ : T.PointMapAdditive := by
  intro K K' _ _ W
  refine ⟨?_, ?_⟩
  · rintro σ _ rfl
    exact ⟨pointMap_injective₂ σ W, pointMap_add₂ σ W, xc_pm_eq_map_xc σ W⟩
  · rintro C _ rfl
    refine ⟨variableChangeAddEquiv C W, fun x y h => ⟨_, rfl⟩, fun σ hW hC P => ?_⟩
    have hu : σ C.u = C.u := congrArg (fun D : VariableChange K => (D.u : K)) hC
    have hr : σ C.r = C.r := congrArg VariableChange.r hC
    have hs : σ C.s = C.s := congrArg VariableChange.s hC
    have ht : σ C.t = C.t := congrArg VariableChange.t hC
    have hW₁ : (C • W).map σ = C • W := by
      conv_rhs => rw [← hW, ← hC]
      rw [map_variableChange]
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · rw [pointMap_some₂ σ hW₁, variableChangeAddEquiv_some, variableChangeAddEquiv_some, pointMap_some₂ σ hW]
      exact some_congr (by simp [variableChangeX, hu, hr]) (by simp [variableChangeY, hu, hs, ht])
end PointMapAdditivity
end EllipticTateModule
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace EllipticTateModule
namespace PointMapAdditivity
open PadicInt
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]

local instance pne (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

def R (n : ℕ) (x : ℤ_[l]) : ℤ := ((toZModPow n x).val : ℤ)

lemma R_cast (n : ℕ) (x : ℤ_[l]) : ((R n x : ℤ) : ZMod (l ^ n)) = toZModPow n x := by
  simp [R]

lemma dvd_iff (n : ℕ) (x : ℤ_[l]) : (l : ℤ_[l]) ^ n ∣ x ↔ toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

lemma pow_dvd_iff_zmod_cast_eq_zero (n : ℕ) (c : ℤ) : (l : ℤ) ^ n ∣ c ↔ ((c : ℤ) : ZMod (l ^ n)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

def IsTorsionCoordinateMatrix (e g : ℕ → Fin 2 → A) (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) : Prop :=
  ∀ n j, g n j = ∑ i, (toZModPow n (M i j)).val • e n i

variable {e e' g g' h : ℕ → Fin 2 → A} {M M' N : Matrix (Fin 2) (Fin 2) ℤ_[l]}

lemma tors (he : Bas l e) (n : ℕ) (i : Fin 2) : l ^ n • e n i = 0 := by
  induction n with
  | zero => simpa using he.zero i
  | succ n ih => rw [pow_succ, mul_smul, he.succ, ih]

lemma cong (he : Bas l e) (n : ℕ) (c c' : Fin 2 → ℤ) :
    (∑ i, c i • e n i = ∑ i, c' i • e n i) ↔ ∀ i, (l : ℤ) ^ n ∣ c i - c' i := by
  constructor
  · intro h
    refine he.free n (fun i => c i - c' i) ?_
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  · intro h
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := h i
    have t : ((l : ℤ) ^ n) • e n i = 0 := by
      have := tors he n i
      rw [← natCast_zsmul] at this
      simpa using this
    rw [show c i = c' i + (l : ℤ) ^ n * d by rw [← hd]; ring, add_smul, mul_comm, mul_smul, t]
    simp

lemma eq_sum_smul_of_coeffMatrix (hM : IsTorsionCoordinateMatrix e g M) (n : ℕ) (j : Fin 2) : g n j = ∑ i, R n (M i j) • e n i := by
  rw [hM n j]; simp only [R, natCast_zsmul]

lemma coeffMatrix_iff (he : Bas l e) : IsTorsionCoordinateMatrix e g M ↔ ∀ n j, ∃ C : Fin 2 → ℤ,
    (∀ i, toZModPow n (M i j) = ((C i : ℤ) : ZMod (l ^ n))) ∧ g n j = ∑ i, C i • e n i := by
  constructor
  · intro hM n j
    exact ⟨fun i => R n (M i j), fun i => (R_cast n _).symm, eq_sum_smul_of_coeffMatrix hM n j⟩
  · intro H n j
    obtain ⟨C, h1, h2⟩ := H n j
    rw [h2]
    simp only [← natCast_zsmul]
    refine (cong he n _ _).2 fun i => ?_
    rw [pow_dvd_iff_zmod_cast_eq_zero]
    simp [h1 i]

lemma coeffMatrix_mul (he : Bas l e) (hM : IsTorsionCoordinateMatrix e g M) (hN : IsTorsionCoordinateMatrix g h N) : IsTorsionCoordinateMatrix e h (M * N) := by
  rw [coeffMatrix_iff he]
  intro n j
  refine ⟨fun i => ∑ k, R n (M i k) * R n (N k j), fun i => ?_, ?_⟩
  · simp [Matrix.mul_apply, R_cast]
  · rw [eq_sum_smul_of_coeffMatrix hN n j]
    simp only [eq_sum_smul_of_coeffMatrix hM n, Fin.sum_univ_two]
    module

lemma coeffMatrix_add (he : Bas l e) (hM : IsTorsionCoordinateMatrix e g M) (hM' : IsTorsionCoordinateMatrix e g' M') : IsTorsionCoordinateMatrix e (g + g') (M + M') := by
  rw [coeffMatrix_iff he]
  intro n j
  refine ⟨fun i => R n (M i j) + R n (M' i j), fun i => ?_, ?_⟩
  · simp [R_cast]
  · simp only [Pi.add_apply, eq_sum_smul_of_coeffMatrix hM n j, eq_sum_smul_of_coeffMatrix hM' n j, Fin.sum_univ_two]
    module

lemma coeffMatrix_zsmul (he : Bas l e) (a : ℤ) (hM : IsTorsionCoordinateMatrix e g M) : IsTorsionCoordinateMatrix e (a • g) ((a : ℤ_[l]) • M) := by
  rw [coeffMatrix_iff he]
  intro n j
  refine ⟨fun i => a * R n (M i j), fun i => ?_, ?_⟩
  · simp [R_cast]
  · simp only [Pi.smul_apply, eq_sum_smul_of_coeffMatrix hM n j, Fin.sum_univ_two]
    module

lemma coeffMatrix_map (f : A →+ A) (hM : IsTorsionCoordinateMatrix e g M) : IsTorsionCoordinateMatrix (fun n j => f (e n j)) (fun n j => f (g n j)) M := by
  intro n j
  simp only [hM n j, map_sum, map_nsmul]

lemma coeffMatrix_one (he : Bas l e) : IsTorsionCoordinateMatrix (l := l) e e 1 := by
  rw [coeffMatrix_iff he]
  intro n j
  refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · fin_cases j <;> simp [Fin.sum_univ_two]

lemma coeffMatrix_unique (he : Bas l e) (hM : IsTorsionCoordinateMatrix e g M) (hM' : IsTorsionCoordinateMatrix e g M') : M = M' := by
  ext i j
  refine ext_of_toZModPow.1 fun n => ?_
  have := (cong he n _ _).1 ((eq_sum_smul_of_coeffMatrix hM n j).symm.trans (eq_sum_smul_of_coeffMatrix hM' n j)) i
  rw [pow_dvd_iff_zmod_cast_eq_zero] at this
  simpa [R_cast, sub_eq_zero] using this

lemma lim_ex (c : ℕ → ℤ) (hc : ∀ n, (l : ℤ) ^ n ∣ c (n + 1) - c n) :
    ∃ x : ℤ_[l], ∀ n, toZModPow n x = ((c n : ℤ) : ZMod (l ^ n)) := by
  have mono : ∀ m n, m ≤ n → (l : ℤ) ^ m ∣ c m - c n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := dvd_sub ih ((pow_dvd_pow (l : ℤ) hmn).trans (hc n))
      simpa using this
  have key : ∀ (m n : ℕ), m ≤ n → ((c m : ℤ) : ℤ_[l]) ≡ ((c n : ℤ) : ℤ_[l])
      [SMOD ((IsLocalRing.maximalIdeal ℤ_[l]) ^ m • ⊤ : Submodule ℤ_[l] ℤ_[l])] := by
    intro m n hmn
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem, maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have := (Int.castRingHom ℤ_[l]).map_dvd (mono m n hmn)
    simpa using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[l]) (M := ℤ_[l]) inferInstance
    (f := fun n => ((c n : ℤ) : ℤ_[l])) (fun {m n} hmn => key m n hmn)
  refine ⟨L, fun n => ?_⟩
  have := hL n
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem, maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  rw [dvd_iff, map_sub, map_intCast, sub_eq_zero] at this
  exact this.symm

lemma exists_coeffMatrix (he : Bas l e) (g0 : ∀ n j, l ^ n • g n j = 0) (g1 : ∀ n j, l • g (n + 1) j = g n j) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[l], IsTorsionCoordinateMatrix e g M := by
  choose C hC using fun n j => he.span n (g n j) (g0 n j)
  have comp : ∀ i j n, (l : ℤ) ^ n ∣ C (n + 1) j i - C n j i := by
    intro i j n
    refine (cong he n _ _).1 ?_ i
    rw [← hC n j, ← g1 n j, hC (n + 1) j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← he.succ n k, smul_comm]
  choose x hx using fun i j => lim_ex (l := l) (fun n => C n j i) (comp i j)
  exact ⟨Matrix.of x, (coeffMatrix_iff he).2 fun n j => ⟨C n j, fun i => hx i j n, hC n j⟩⟩
end PointMapAdditivity
end EllipticTateModule
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace EllipticTateModule
namespace PointMapAdditivity
open PadicInt
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]

local instance neZero_prime_pow (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

lemma bas_of (e : ℕ → Fin 2 → A) (h0 : ∀ i, e 0 i = 0) (hs : ∀ n i, l • e (n + 1) i = e n i)
    (sp : ∀ P : A, l • P = 0 → ∃ c : Fin 2 → ℤ, P = ∑ i, c i • e 1 i)
    (fr : ∀ c : Fin 2 → ℤ, ∑ i, c i • e 1 i = 0 → ∀ i, (l : ℤ) ∣ c i) : Bas l e := by
  have hpow : ∀ n i, l ^ n • e (n + 1) i = e 1 i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hs (n + 1) i, ih]
  have hp : ∀ n i, e 1 i = ((l : ℤ) ^ n) • e (n + 1) i := by
    intro n i
    rw [← hpow n i, ← natCast_zsmul]
    simp
  refine ⟨h0, hs, ?_, ?_⟩
  · intro n
    induction n with
    | zero => intro P hP; exact ⟨0, by simpa using hP⟩
    | succ n ih =>
      intro P hP
      obtain ⟨c, hc⟩ := ih (l • P) (by rw [← mul_smul, ← pow_succ]; exact hP)
      have hQ : l • (P - ∑ i, c i • e (n + 1) i) = 0 := by
        rw [smul_sub, hc, Finset.smul_sum, sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [← hs n i, smul_comm]
      obtain ⟨d, hd⟩ := sp _ hQ
      refine ⟨fun i => c i + (l : ℤ) ^ n * d i, ?_⟩
      have hd' : P = ∑ i, c i • e (n + 1) i + ∑ i, d i • e 1 i := by rw [← hd]; abel
      rw [hd']
      simp only [hp n, Fin.sum_univ_two]
      module
  · intro n
    induction n with
    | zero => intro c _ i; simp
    | succ n ih =>
      intro c hc i
      have h1 : ∑ i, c i • e n i = 0 := by
        have : l • ∑ i, c i • e (n + 1) i = ∑ i, c i • e n i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← hs n i, smul_comm]
        rw [← this, hc, smul_zero]
      choose d hd using ih c h1
      have h2 : ∑ i, d i • e 1 i = 0 := by
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp n i, hd i, ← mul_smul, mul_comm]
      obtain ⟨k, hk⟩ := fr d h2 i
      exact ⟨k, by rw [hd i, hk, pow_succ]; ring⟩

lemma basis_of_card {V : Type} [AddCommGroup V] [Module (ZMod l) V] [Finite V]
    (hc : Nat.card V = l ^ 2) : Nonempty (Module.Basis (Fin 2) (ZMod l) V) := by
  have hlp : l.Prime := Fact.out
  haveI : Fintype V := Fintype.ofFinite V
  haveI : NeZero l := ⟨hlp.ne_zero⟩
  haveI : Module.Finite (ZMod l) V := Module.Finite.of_finite
  have hr : Module.finrank (ZMod l) V = 2 := by
    have := Module.card_eq_pow_finrank (K := ZMod l) (V := V)
    rw [← Nat.card_eq_fintype_card, hc, ZMod.card] at this
    exact (Nat.pow_right_injective hlp.two_le this).symm
  exact ⟨Module.finBasisOfFinrankEq _ _ hr⟩

lemma base_gen {V : Type} [AddCommGroup V] [Module (ZMod l) V] [Finite V]
    (hc : Nat.card V = l ^ 2) : ∃ b : Fin 2 → V, (∀ x : V, ∃ c : Fin 2 → ℤ, x = ∑ i, c i • b i) ∧
    (∀ c : Fin 2 → ℤ, ∑ i, c i • b i = 0 → ∀ i, (l : ℤ) ∣ c i) := by
  obtain ⟨B⟩ := basis_of_card (l := l) hc
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  refine ⟨B, fun x => ⟨fun i => ((B.repr x i).val : ℤ), ?_⟩, fun c hc i => ?_⟩
  · conv_lhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← ZMod.natCast_zmod_val (B.repr x i), Nat.cast_smul_eq_nsmul]
    exact (natCast_zsmul _ _).symm
  · have h : ∑ i, (c i : ZMod l) • B i = 0 := by
      simpa only [Int.cast_smul_eq_zsmul] using hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (Fintype.linearIndependent_iff.1 B.linearIndependent _ h i)

lemma base_ex (hc : Nat.card {P : A // l • P = 0} = l ^ 2) : ∃ b : Fin 2 → A, (∀ i, l • b i = 0) ∧
    (∀ P : A, l • P = 0 → ∃ c : Fin 2 → ℤ, P = ∑ i, c i • b i) ∧
    (∀ c : Fin 2 → ℤ, ∑ i, c i • b i = 0 → ∀ i, (l : ℤ) ∣ c i) := by
  let H : AddSubgroup A := (nsmulAddMonoidHom l).ker
  have hl : ∀ x : H, l • x = 0 := fun x => Subtype.ext x.2
  letI : Module (ZMod l) H := AddCommGroup.zmodModule hl
  have hcard : Nat.card H = l ^ 2 := hc
  have hlp : l.Prime := Fact.out
  haveI : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hlp.ne_zero)
  obtain ⟨b, sp, fr⟩ := base_gen (l := l) (V := H) hcard
  refine ⟨fun i => (b i : A), fun i => (b i).2, fun P hP => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, h⟩ := sp ⟨P, hP⟩
    refine ⟨c, ?_⟩
    have h' := congrArg Subtype.val h
    simpa [Fin.sum_univ_two] using h'
  · refine fr c (Subtype.ext ?_) i
    simpa [Fin.sum_univ_two] using hc

lemma bas_ex (hd : ∀ Q : A, ∃ P, l • P = Q) (hc : Nat.card {P : A // l • P = 0} = l ^ 2) :
    ∃ e : ℕ → Fin 2 → A, Bas l e := by
  obtain ⟨b, b0, sp, fr⟩ := base_ex hc
  choose D hD using hd
  let s : ℕ → Fin 2 → A := fun n => Nat.rec b (fun _ t i => D (t i)) n
  refine ⟨fun n => Nat.casesOn n 0 s, bas_of _ (fun _ => rfl) ?_ sp fr⟩
  intro n i
  cases n with
  | zero => exact b0 i
  | succ n => exact hD _

variable {e : ℕ → Fin 2 → A}

lemma card_tors (he : Bas l e) (n : ℕ) : Nat.card {P : A // l ^ n • P = 0} = l ^ (2 * n) := by
  let φ : (Fin 2 → ZMod (l ^ n)) → {P : A // l ^ n • P = 0} := fun c =>
    ⟨∑ i, ((c i).val : ℤ) • e n i, by
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, tors he, smul_zero]⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro c c' h
      have := (cong he n (fun i => ((c i).val : ℤ)) (fun i => ((c' i).val : ℤ))).1 (congrArg Subtype.val h)
      funext i
      have := (pow_dvd_iff_zmod_cast_eq_zero n _).1 (this i)
      simpa [sub_eq_zero] using this
    · rintro ⟨P, hP⟩
      obtain ⟨c, hc⟩ := he.span n P hP
      refine ⟨fun i => (c i : ZMod (l ^ n)), Subtype.ext ?_⟩
      refine Eq.trans ?_ hc.symm
      refine (cong he n (fun i => (((c i : ZMod (l ^ n))).val : ℤ)) c).2 fun i => (pow_dvd_iff_zmod_cast_eq_zero n _).2 ?_
      simp
  rw [← Nat.card_eq_of_bijective φ hφ]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul, pow_right_comm]

lemma sub_dvd (he : Bas l e) (n : ℕ) (g : A →+ A) (p : A → Prop) (hp : ∀ P, p P ↔ g P = 0)
    (hH : ∀ P : A, l ^ n • P = 0 → p P) : l ^ (2 * n) ∣ Nat.card {P // p P} := by
  have hle : (nsmulAddMonoidHom (α := A) (l ^ n)).ker ≤ g.ker := fun P h => (hp P).1 (hH P h)
  have d := AddSubgroup.card_dvd_of_le hle
  have c1 : Nat.card (nsmulAddMonoidHom (α := A) (l ^ n)).ker = l ^ (2 * n) := card_tors he n
  have c2 : Nat.card g.ker = Nat.card {P // p P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P => by rw [hp, AddMonoidHom.mem_ker])
  rwa [c1, c2] at d
end PointMapAdditivity
end EllipticTateModule
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace EllipticTateModule
namespace PointMapAdditivity
open PadicInt
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]
variable {e : ℕ → Fin 2 → A} {f : A →+ A} {M : Matrix (Fin 2) (Fin 2) ℤ_[l]}

local instance neZero_prime_pow_aux (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

lemma eq0 (x : ℤ_[l]) (h : ∀ n, (l : ℤ_[l]) ^ n ∣ x) : x = 0 :=
  ext_of_toZModPow.1 fun n => by rw [(dvd_iff n x).1 (h n), map_zero]

lemma R_dvd (n : ℕ) (x : ℤ_[l]) : (l : ℤ_[l]) ^ n ∣ ((R n x : ℤ) : ℤ_[l]) - x := by
  rw [dvd_iff, map_sub, map_intCast, R_cast, sub_self]

lemma apply_basis_eq_zsmul_iff (he : Bas l e) (hM : Mx l e f M) (n : ℕ) (m : ℤ) (j : Fin 2) :
    f (e n j) = m • e n j ↔ ∀ i, toZModPow n (M i j) =
      ((m * (if i = j then 1 else 0) : ℤ) : ZMod (l ^ n)) := by
  have h1 : m • e n j = ∑ i, (m * (if i = j then 1 else 0)) • e n i := by
    fin_cases j <;> simp [Fin.sum_univ_two]
  rw [eq_sum_smul_of_coeffMatrix (g := fun n j => f (e n j)) hM n j, h1, cong he]
  refine forall_congr' fun i => ?_
  rw [pow_dvd_iff_zmod_cast_eq_zero, Int.cast_sub, R_cast, sub_eq_zero]

lemma scal_iff (he : Bas l e) (hM : Mx l e f M) (n : ℕ) (m : ℤ) :
    (∀ P, l ^ n • P = 0 → f P = m • P) ↔
      ∀ i j, (l : ℤ_[l]) ^ n ∣ (M - (m : ℤ_[l]) • 1) i j := by
  have hz : ∀ i j, toZModPow n ((M - (m : ℤ_[l]) • 1) i j) = toZModPow n (M i j) -
      ((m * (if i = j then 1 else 0) : ℤ) : ZMod (l ^ n)) := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have e1 : (∀ i j, (l : ℤ_[l]) ^ n ∣ (M - (m : ℤ_[l]) • 1) i j) ↔ ∀ j, f (e n j) = m • e n j := by
    simp only [dvd_iff, hz, sub_eq_zero, apply_basis_eq_zsmul_iff he hM n m]
    exact forall_comm
  rw [e1]
  refine ⟨fun h j => h _ (tors he n j), fun h P hP => ?_⟩
  obtain ⟨c, hc⟩ := he.span n P hP
  rw [hc, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, h, smul_comm]

lemma hsub (he : Bas l e) {c : ℤ_[l]} (hM : Mx l e f (c • 1)) (n : ℕ) (m : ℤ)
    (hm : (l : ℤ_[l]) ^ n ∣ c - m) (P : A) (hP : l ^ n • P = 0) : f P = m • P := by
  refine (scal_iff he hM n m).2 (fun i j => ?_) P hP
  have : (c • (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) - (m : ℤ_[l]) • 1) i j =
      (c - m) * (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j := by
    simp [Matrix.sub_apply, Matrix.smul_apply, sub_mul]
  rw [this]
  exact hm.mul_right _

lemma m_ex (p : ℕ) (hp : p.Prime) (hpl : p ≠ l) (n : ℕ) (c : ℤ_[l]) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (l : ℤ_[l]) ^ (n + 1) ∣ (m : ℤ_[l]) - c - (l : ℤ_[l]) ^ n := by
  have hl : l.Prime := Fact.out
  have h0 := R_dvd (l := l) (n + 1) c
  by_cases hk : (p : ℤ) ∣ R (n + 1) c + (l : ℤ) ^ n
  · refine ⟨R (n + 1) c + (l : ℤ) ^ n + (l : ℤ) ^ (n + 1), fun h => ?_, ?_⟩
    · have h1 := (Int.dvd_add_right hk).1 h
      have h2 := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow h1
      exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 (Int.natCast_dvd_natCast.1 h2))
    · have := dvd_add h0 (dvd_refl ((l : ℤ_[l]) ^ (n + 1)))
      convert this using 1
      push_cast; ring
  · refine ⟨_, hk, ?_⟩
    convert h0 using 1
    push_cast; ring

lemma two_c (he : Bas l e) {c : ℤ_[l]} (hM : Mx l e f (c • 1)) (a : ℤ) (p q : ℕ) (hp : p.Prime)
    (hpl : p ≠ l) (hc : c ^ 2 - a * c + q = 0)
    (hcard : ∀ m : ℤ, ¬ (p : ℤ) ∣ m →
      (Nat.card {P // m • P + (-1 : ℤ) • f P = 0} : ℤ) = m ^ 2 - a * m + q ∧ 0 < m ^ 2 - a * m + q) :
    2 * c = a := by
  have hl : l.Prime := Fact.out
  refine sub_eq_zero.1 (eq0 _ fun n => ?_)
  obtain ⟨m, hm1, w, hw⟩ := m_ex p hp hpl n c
  have hmc : (m : ℤ_[l]) - c = (l : ℤ_[l]) ^ n * (1 + l * w) := by
    linear_combination hw + (pow_succ (l : ℤ_[l]) n) * w
  have hd := sub_dvd he n (m • AddMonoidHom.id A + (-1 : ℤ) • f)
    (fun P => m • P + (-1 : ℤ) • f P = 0) (fun P => by simp)
    (fun P hP => by
      rw [hsub he hM n m ⟨-(1 + l * w), by linear_combination -hmc⟩ P hP]
      simp)
  have hd' : (l : ℤ) ^ (2 * n) ∣ m ^ 2 - a * m + q := by
    rw [← (hcard m hm1).1]; exact_mod_cast hd
  have hd2 : (l : ℤ_[l]) ^ (2 * n) ∣ ((m : ℤ_[l]) - c) * ((m : ℤ_[l]) - a + c) := by
    obtain ⟨k, hk⟩ := hd'
    have h3 := congrArg (fun z : ℤ => (z : ℤ_[l])) hk
    push_cast at h3
    exact ⟨k, by linear_combination h3 - hc⟩
  rw [hmc, two_mul, pow_add, mul_assoc] at hd2
  have hln : (l : ℤ_[l]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.ne_zero)
  have hd3 := (mul_dvd_mul_iff_left hln).1 hd2
  have hcop : IsCoprime ((l : ℤ_[l]) ^ n) (1 + l * w) := IsCoprime.pow_left ⟨-w, 1, by ring⟩
  have hd4 := hcop.dvd_of_dvd_mul_left hd3
  have := dvd_sub hd4 (Dvd.intro _ hmc.symm)
  convert this using 1
  ring

lemma tr_det (he : Bas l e) (a : ℤ) (p q : ℕ) (hp : p.Prime) (hpl : p ≠ l) (hM : Mx l e f M)
    (hq : ∀ P, f (f P) - a • f P + q • P = 0)
    (hcard : ∀ m : ℤ, ¬ (p : ℤ) ∣ m →
      (Nat.card {P // m • P + (-1 : ℤ) • f P = 0} : ℤ) = m ^ 2 - a * m + q ∧ 0 < m ^ 2 - a * m + q) :
    M.trace = a ∧ M.det = q := by
  have hMM : IsTorsionCoordinateMatrix e (fun n j => f (f (e n j))) (M * M) := coeffMatrix_mul he hM (coeffMatrix_map f hM)
  have hs := coeffMatrix_add he (coeffMatrix_add he hMM (coeffMatrix_zsmul he (-a) hM)) (coeffMatrix_zsmul he (q : ℤ) (coeffMatrix_one he))
  have hz : ((fun n j => f (f (e n j))) + (-a) • (fun n j => f (e n j)) + (q : ℤ) • e) =
      fun _ _ => (0 : A) := by
    funext n j
    change f (f (e n j)) + (-a) • f (e n j) + (q : ℤ) • e n j = 0
    rw [natCast_zsmul, neg_smul, ← sub_eq_add_neg]
    exact hq (e n j)
  have h0 : IsTorsionCoordinateMatrix (l := l) e (fun _ _ => (0 : A)) 0 := fun n j => by simp
  rw [hz] at hs
  have hE := coeffMatrix_unique he hs h0
  have e00 := congrFun (congrFun hE 0) 0
  have e01 := congrFun (congrFun hE 0) 1
  have e10 := congrFun (congrFun hE 1) 0
  have e11 := congrFun (congrFun hE 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e00 e01 e10 e11
  by_cases ht : M 0 0 + M 1 1 - a = 0
  · rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    exact ⟨by linear_combination ht, by linear_combination -e00 + M 0 0 * ht⟩
  · exfalso
    have hy : M 0 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : M 0 1 * (M 0 0 + M 1 1 - a) = 0)).resolve_right ht
      linear_combination e01
    have hz' : M 1 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : M 1 0 * (M 0 0 + M 1 1 - a) = 0)).resolve_right ht
      linear_combination e10
    have hx : M 0 0 - M 1 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (M 0 0 - M 1 1) * (M 0 0 + M 1 1 - a) = 0)).resolve_right ht
      rw [hy] at e00 e11
      linear_combination e00 - e11
    have hMs : M = M 0 0 • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hy, hz', sub_eq_zero.1 hx]
    have h2 := two_c he (hMs ▸ hM) a p q hp hpl (by rw [hy] at e00; linear_combination e00) hcard
    exact ht (by linear_combination h2 - hx)
end PointMapAdditivity
end EllipticTateModule
end
end
section
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace EllipticTateModule
namespace PointMapAdditivity
open PadicInt
variable {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A]
variable {e : ℕ → Fin 2 → A} {f : A →+ A}

local instance neZero_prime_pow_alt (n : ℕ) : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

lemma arith (L m t d : ℤ) (hL : 2 * |t| + 4 * |d| + 1 < L) (hm : 2 * |m| ≤ L)
    (h : L ^ 2 ≤ m ^ 2 - t * m + d) : False := by
  have h1 : -(t * m) ≤ |t| * |m| := by rw [← abs_mul]; exact neg_le_abs _
  have h2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
  have h3 : d ≤ |d| := le_abs_self d
  have a0 := abs_nonneg m
  have t0 := abs_nonneg t
  have d0 := abs_nonneg d
  have h4 : 4 * |m| ^ 2 ≤ L ^ 2 := by nlinarith
  have h5 : 2 * (|t| * |m|) ≤ |t| * L := by nlinarith
  have h6 : |d| ≤ |d| * L := by nlinarith
  nlinarith

lemma no_scal (he : Bas l e) {c : ℤ_[l]} (hM : Mx l e f (c • 1)) (t d : ℤ)
    (h : ∀ m : ℤ, Finite {P // f P = m • P} ∧ (Nat.card {P // f P = m • P} : ℤ) ≤ m ^ 2 - t * m + d) :
    False := by
  have hl : l.Prime := Fact.out
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * |t| + 4 * |d| + 1 < (l : ℤ) ^ n := by
    refine ⟨(2 * |t| + 4 * |d| + 1).toNat, ?_⟩
    have h1 := Nat.lt_pow_self (n := (2 * |t| + 4 * |d| + 1).toNat) hl.one_lt
    have h2 := Int.self_le_toNat (2 * |t| + 4 * |d| + 1)
    have h3 : (((2 * |t| + 4 * |d| + 1).toNat : ℕ) : ℤ) < (l : ℤ) ^ (2 * |t| + 4 * |d| + 1).toNat := by
      exact_mod_cast h1
    exact lt_of_le_of_lt h2 h3
  let m : ℤ := (toZModPow n c).valMinAbs
  have hm : 2 * |m| ≤ (l : ℤ) ^ n := by
    have h1 := ZMod.natAbs_valMinAbs_le (toZModPow n c)
    have h2 : 2 * m.natAbs ≤ l ^ n := by omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hmc : (l : ℤ_[l]) ^ n ∣ c - m := by
    rw [dvd_iff, map_sub, map_intCast, ZMod.coe_valMinAbs, sub_self]
  have hd := sub_dvd he n (f - m • AddMonoidHom.id A) (fun P => f P = m • P)
    (fun P => by simp [sub_eq_zero]) (hsub he hM n m hmc)
  haveI := (h m).1
  haveI : Nonempty {P // f P = m • P} := ⟨⟨0, by simp⟩⟩
  have hle := Nat.le_of_dvd Nat.card_pos hd
  refine arith _ m t d hn hm (le_trans ?_ (h m).2)
  rw [← pow_mul, mul_comm n 2]
  exact_mod_cast hle

lemma base_change {e' : ℕ → Fin 2 → A} (he : Bas l e) (he' : Bas l e') :
    ∃ X : GL (Fin 2) ℤ_[l], ∀ (f : A →+ A) M, Mx l e f M → Mx l e' f (X * M * X⁻¹) := by
  obtain ⟨X, hX⟩ := exists_coeffMatrix he' (tors he) he.succ
  obtain ⟨Y, hY⟩ := exists_coeffMatrix he (tors he') he'.succ
  have h1 : X * Y = 1 := coeffMatrix_unique he' (coeffMatrix_mul he' hX hY) (coeffMatrix_one he')
  have h2 : Y * X = 1 := coeffMatrix_unique he (coeffMatrix_mul he hY hX) (coeffMatrix_one he)
  exact ⟨⟨X, Y, h1, h2⟩, fun f M hM => coeffMatrix_mul he' (coeffMatrix_mul he' hX hM) (coeffMatrix_map f hY)⟩

theorem tateModuleTrace_thm : T.TA := by
  intro l _ A _
  refine ⟨fun hd hc => bas_ex hd hc, fun e he => ⟨fun f => ?_, coeffMatrix_one he, fun f f' M M' hM hM' =>
    ⟨coeffMatrix_mul he hM (coeffMatrix_map f hM'), coeffMatrix_add he hM hM'⟩, fun f M n m hM => scal_iff he hM n m,
    fun e' he' => base_change he he', fun f M a p q hp hpl hM hq hc => tr_det he a p q hp hpl hM hq hc,
    fun f M t d hM h c hc => no_scal he (hc ▸ hM) t d h⟩⟩
  obtain ⟨M, hM⟩ := exists_coeffMatrix he (g := fun n j => f (e n j))
    (fun n j => by rw [← map_nsmul, tors he, map_zero]) (fun n j => by rw [← map_nsmul, he.succ])
  exact ⟨M, hM, fun M' hM' => coeffMatrix_unique he hM' hM⟩
end PointMapAdditivity
end EllipticTateModule
end
end
section
namespace EllipticTateModule
theorem pointMap_additivity_holds : T.PointMapAdditive := PointMapAdditivity.pm_holds₂
theorem ta : T.TA := PointMapAdditivity.tateModuleTrace_thm
end EllipticTateModule
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical
noncomputable section
namespace EllipticTateModule.WeierstrassFormalGroup
variable {K : Type} [Field K]

def A3 (W : WeierstrassCurve K) (s : Fin 3 → K) (i : Fin 3) : K := MvPolynomial.eval s (addSubMap W i)

lemma A3_apply_zero (W : WeierstrassCurve K) (s : Fin 3 → K) :
    A3 W s 0 = s 0 ^ 2 - W.b₄ * s 0 * s 2 - W.b₆ * s 1 * s 2 - W.b₈ * s 2 ^ 2 := by
  simp [A3, addSubMap]
lemma A3_apply_one (W : WeierstrassCurve K) (s : Fin 3 → K) :
    A3 W s 1 = 2 * s 1 * s 0 + W.b₂ * s 0 * s 2 + W.b₄ * s 1 * s 2 + W.b₆ * s 2 ^ 2 := by
  simp [A3, addSubMap]
lemma A3_apply_two (W : WeierstrassCurve K) (s : Fin 3 → K) :
    A3 W s 2 = s 1 ^ 2 - 4 * s 0 * s 2 := by
  simp [A3, addSubMap]

lemma fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i; fin_cases i <;> assumption

lemma weierstrass_sum_x_add_sub_identity (a₁ a₂ a₃ a₄ a₆ x1 x2 y1 y2 : K)
    (e1 : y1^2 + a₁*x1*y1 + a₃*y1 = x1^3 + a₂*x1^2 + a₄*x1 + a₆)
    (e2 : y2^2 + a₁*x2*y2 + a₃*y2 = x2^3 + a₂*x2^2 + a₄*x2 + a₆) :
    ((y1-y2)^2 + a₁*(x1-x2)*(y1-y2) - (a₂+(x1+x2))*(x1-x2)^2) + ((y1+y2+a₁*x2+a₃)^2 + a₁*(x1-x2)*(y1+y2+a₁*x2+a₃) - (a₂+(x1+x2))*(x1-x2)^2) = 2*(x1+x2)*(x1*x2) + (a₁^2+4*a₂)*(x1*x2) + (2*a₄+a₁*a₃)*(x1+x2) + (a₃^2+4*a₆) := by
  linear_combination 2*e1 + 2*e2

lemma weierstrass_prod_x_add_sub_identity (a₁ a₂ a₃ a₄ a₆ x1 x2 y1 y2 : K)
    (e1 : y1^2 + a₁*x1*y1 + a₃*y1 = x1^3 + a₂*x1^2 + a₄*x1 + a₆)
    (e2 : y2^2 + a₁*x2*y2 + a₃*y2 = x2^3 + a₂*x2^2 + a₄*x2 + a₆) :
    ((y1-y2)^2 + a₁*(x1-x2)*(y1-y2) - (a₂+(x1+x2))*(x1-x2)^2) * ((y1+y2+a₁*x2+a₃)^2 + a₁*(x1-x2)*(y1+y2+a₁*x2+a₃) - (a₂+(x1+x2))*(x1-x2)^2) = (x1-x2)^2 * ((x1*x2)^2 - (2*a₄+a₁*a₃)*(x1*x2) - (a₃^2+4*a₆)*(x1+x2) - (a₁^2*a₆+4*a₂*a₆-a₁*a₃*a₄+a₂*a₃^2-a₄^2)) := by
  linear_combination (a₁^2*x1*x2 - a₁^2*x2^2 + a₁*a₃*x1 - a₁*a₃*x2 + a₁*x1*y1 - 2*a₁*x2*y2 - a₂*x1^2 + 4*a₂*x1*x2 - 2*a₂*x2^2 + a₃*y1 - 2*a₃*y2 + a₄*x1 + a₆ - x1^3 + 2*x1^2*x2 + 2*x1*x2^2 - 2*x2^3 + y1^2 - 2*y2^2)*e1 + (-a₁^2*x1^2 + a₁^2*x1*x2 - a₁*a₃*x1 + a₁*a₃*x2 + a₁*x2*y2 - 4*a₂*x1^2 + 4*a₂*x1*x2 - a₂*x2^2 + a₃*y2 - 2*a₄*x1 + a₄*x2 - a₆ - 4*x1^3 + 2*x1^2*x2 + 2*x1*x2^2 - x2^3 + y2^2)*e2

lemma weierstrass_doubling_numerator_identity (a₁ a₂ a₃ a₄ a₆ x y : K)
    (e1 : y^2 + a₁*x*y + a₃*y = x^3 + a₂*x^2 + a₄*x + a₆) :
    (3*x^2+2*a₂*x+a₄-a₁*y)^2 + a₁*(3*x^2+2*a₂*x+a₄-a₁*y)*(2*y+a₁*x+a₃) - (a₂+2*x)*(2*y+a₁*x+a₃)^2
      = x^4 - (2*a₄+a₁*a₃)*x^2 - 2*(a₃^2+4*a₆)*x - (a₁^2*a₆+4*a₂*a₆-a₁*a₃*a₄+a₂*a₃^2-a₄^2) := by
  linear_combination (-a₁^2 - 4*a₂ - 8*x)*e1

lemma weierstrass_complete_square_identity (a₁ a₂ a₃ a₄ a₆ x y : K)
    (e1 : y^2 + a₁*x*y + a₃*y = x^3 + a₂*x^2 + a₄*x + a₆) :
    (2*y+a₁*x+a₃)^2 = 4*x^3 + (a₁^2+4*a₂)*x^2 + 2*(2*a₄+a₁*a₃)*x + (a₃^2+4*a₆) := by
  linear_combination 4*e1

variable (W : WeierstrassCurve K)

lemma addX_mul_denom_sq (x1 x2 n d : K) (hd : d ≠ 0) : W.toAffine.addX x1 x2 (n / d) * d ^ 2 =
    n ^ 2 + W.a₁ * n * d - (W.a₂ + (x1 + x2)) * d ^ 2 := by
  simp only [addX]; field_simp; ring

lemma idX {x1 y1 x2 y2 : K} (h1 : W.toAffine.Nonsingular x1 y1) (h2 : W.toAffine.Nonsingular x2 y2)
    (hx : x1 ≠ x2) : ∀ i, sym2x (some x1 y1 h1 + some x2 y2 h2 : Pt W) (some x1 y1 h1 - some x2 y2 h2) i
      * (x1 - x2) ^ 2 = A3 W (sym2x (some x1 y1 h1) (some x2 y2 h2)) i := by
  have e1 := (equation_iff _ _).1 h1.1
  have e2 := (equation_iff _ _).1 h2.1
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  rw [sub_eq_add_neg, neg_some, add_of_X_ne hx, add_of_X_ne hx, sym2x_some_some, sym2x_some_some,
    slope_of_X_ne hx, slope_of_X_ne hx]
  have a1 : W.toAffine.addX x1 x2 ((y1 - y2) / (x1 - x2)) * (x1 - x2) ^ 2 =
      (y1-y2)^2 + W.a₁*(x1-x2)*(y1-y2) - (W.a₂+(x1+x2))*(x1-x2)^2 := by
    rw [addX_mul_denom_sq W _ _ _ _ hd]; ring
  have a2 : W.toAffine.addX x1 x2 ((y1 - W.toAffine.negY x2 y2) / (x1 - x2)) * (x1 - x2) ^ 2 =
      (y1+y2+W.a₁*x2+W.a₃)^2 + W.a₁*(x1-x2)*(y1+y2+W.a₁*x2+W.a₃) - (W.a₂+(x1+x2))*(x1-x2)^2 := by
    rw [addX_mul_denom_sq W _ _ _ _ hd]; simp only [negY]; ring
  have hS := weierstrass_sum_x_add_sub_identity _ _ _ _ _ _ _ _ _ e1 e2
  have hP := weierstrass_prod_x_add_sub_identity _ _ _ _ _ _ _ _ _ e1 e2
  generalize W.toAffine.addX x1 x2 ((y1 - y2) / (x1 - x2)) = p at *
  generalize W.toAffine.addX x1 x2 ((y1 - W.toAffine.negY x2 y2) / (x1 - x2)) = m at *
  refine fin3 ?_ ?_ ?_
  · simp only [A3_apply_zero, b₄, b₆, b₈, Matrix.cons_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    linear_combination (m * (x1-x2)^2) * a1 + ((y1-y2)^2 + W.a₁*(x1-x2)*(y1-y2) - (W.a₂+(x1+x2))*(x1-x2)^2) * a2 + hP
  · simp only [A3_apply_one, b₂, b₄, b₆, Matrix.cons_val]
    linear_combination a1 + a2 + hS
  · simp only [A3_apply_two, Matrix.cons_val]
    ring

lemma idD {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ t, ∀ i, sym2x (some x y h + some x y h : Pt W) 0 i * t =
      A3 W (sym2x (some x y h) (some x y h)) i := by
  have e1 := (equation_iff _ _).1 h.1
  have hD := weierstrass_doubling_numerator_identity _ _ _ _ _ _ _ e1
  have hE := weierstrass_complete_square_identity _ _ _ _ _ _ _ e1
  by_cases hy : y = W.toAffine.negY x y
  · have hp : 2*y + W.a₁*x + W.a₃ = 0 := by
      have := hy; simp only [negY] at this; linear_combination this
    rw [add_self_of_Y_eq hy, sym2x_some_some, sym2x_zero_zero]
    refine ⟨A3 W ![x * x, x + x, 1] 0, fin3 ?_ ?_ ?_⟩
    · simp
    · simp only [A3_apply_one, b₂, b₄, b₆, Matrix.cons_val]
      rw [hp] at hE
      linear_combination hE
    · simp only [A3_apply_two, Matrix.cons_val]
      ring
  · have hp : y - W.toAffine.negY x y = 2*y + W.a₁*x + W.a₃ := by simp only [negY]; ring
    have hp0 : 2*y + W.a₁*x + W.a₃ ≠ 0 := hp ▸ sub_ne_zero.2 hy
    rw [add_self_of_Y_ne hy, sym2x_some_zero, sym2x_some_some, slope_of_Y_ne rfl hy, hp]
    have a1 : W.toAffine.addX x x ((3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2*y + W.a₁*x + W.a₃)) * (2*y + W.a₁*x + W.a₃) ^ 2 =
        (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)^2 + W.a₁*(3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)*(2*y+W.a₁*x+W.a₃) - (W.a₂+2*x)*(2*y+W.a₁*x+W.a₃)^2 := by
      rw [addX_mul_denom_sq W _ _ _ _ hp0]; ring
    refine ⟨(2*y + W.a₁*x + W.a₃) ^ 2, fin3 ?_ ?_ ?_⟩
    · simp only [A3_apply_zero, b₄, b₆, b₈, Matrix.cons_val]
      linear_combination a1 + hD
    · simp only [A3_apply_one, b₂, b₄, b₆, Matrix.cons_val]
      linear_combination hE
    · simp only [A3_apply_two, Matrix.cons_val]
      ring

lemma exPt (P : Pt W) : P = 0 ∨ ∃ x y h, P = .some x y h := by
  cases P
  · left; rfl
  · right; exact ⟨_, _, _, rfl⟩

theorem exId (P Q : Pt W) : ∃ t, (P ≠ 0 → Q ≠ 0 → P ≠ Q → P ≠ -Q → t = (xc P - xc Q) ^ 2) ∧
    ∀ i, sym2x (P + Q) (P - Q) i * t = A3 W (sym2x P Q) i := by
  rcases exPt W P with rfl | ⟨x1, y1, h1, rfl⟩
  · rcases exPt W Q with rfl | ⟨x2, y2, h2, rfl⟩
    · refine ⟨1, fun h => absurd rfl h, ?_⟩
      rw [add_zero, sub_zero, sym2x_zero_zero]
      refine fin3 ?_ ?_ ?_ <;> simp [A3_apply_zero, A3_apply_one, A3_apply_two]
    · refine ⟨1, fun h => absurd rfl h, ?_⟩
      rw [zero_add, zero_sub, sym2x_neg_right, sym2x_some_some, sym2x_zero_some]
      refine fin3 ?_ ?_ ?_
      · simp [A3_apply_zero]; ring
      · simp [A3_apply_one]; ring
      · simp [A3_apply_two]
  · rcases exPt W Q with rfl | ⟨x2, y2, h2, rfl⟩
    · refine ⟨1, fun _ h => absurd rfl h, ?_⟩
      rw [add_zero, sub_zero, sym2x_some_some, sym2x_some_zero]
      refine fin3 ?_ ?_ ?_
      · simp [A3_apply_zero]; ring
      · simp [A3_apply_one]; ring
      · simp [A3_apply_two]
    · by_cases hx : x1 = x2
      · obtain ⟨t, ht⟩ := idD W h1
        rcases (X_eq_iff.mp hx : (some x1 y1 h1 : Pt W) = some x2 y2 h2 ∨ (some x1 y1 h1 : Pt W) = -some x2 y2 h2) with h | h
        · rw [← h]
          refine ⟨t, fun _ _ hh => absurd rfl hh, ?_⟩
          rw [sub_self]; exact ht
        · have h' : (some x2 y2 h2 : Pt W) = -some x1 y1 h1 := by rw [h, neg_neg]
          rw [h']
          refine ⟨t, fun _ _ _ hh => absurd (neg_neg _).symm hh, ?_⟩
          rw [add_neg_cancel, sub_neg_eq_add, sym2x_comm, sym2x_neg_right]; exact ht
      · exact ⟨(x1 - x2) ^ 2, fun _ _ _ _ => rfl, idX W h1 h2 hx⟩

end EllipticTateModule.WeierstrassFormalGroup
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical
noncomputable section
namespace EllipticTateModule.WeierstrassFormalGroup
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

def CoordinateVectorSize (s : Fin 3 → K) : Γ := max (v (s 0)) (max (v (s 1)) (v (s 2)))

lemma le_Hs (s : Fin 3 → K) : ∀ i, v (s i) ≤ CoordinateVectorSize v s :=
  fin3 (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

lemma Hs_le {s : Fin 3 → K} {c : Γ} (h : ∀ i, v (s i) ≤ c) : CoordinateVectorSize v s ≤ c :=
  max_le (h 0) (max_le (h 1) (h 2))

lemma Hs_eq (s : Fin 3 → K) : ∃ i, v (s i) = CoordinateVectorSize v s := by
  unfold CoordinateVectorSize
  rcases max_choice (v (s 0)) (max (v (s 1)) (v (s 2))) with h | h
  · exact ⟨0, h.symm⟩
  · rw [h]
    rcases max_choice (v (s 1)) (v (s 2)) with h' | h'
    · exact ⟨1, h'.symm⟩
    · exact ⟨2, h'.symm⟩

lemma Hs_mul (s : Fin 3 → K) (t : K) : CoordinateVectorSize v (fun i => s i * t) = CoordinateVectorSize v s * v t := by
  apply le_antisymm
  · apply Hs_le v; intro i; rw [map_mul]; exact mul_le_mul' (le_Hs v s i) le_rfl
  · obtain ⟨i, hi⟩ := Hs_eq v s
    rw [← hi, ← map_mul]; exact le_Hs v (fun i => s i * t) i

lemma gauss (a b : K) : CoordinateVectorSize v ![a * b, a + b, 1] = max 1 (v a) * max 1 (v b) := by
  have h0 := le_Hs v ![a * b, a + b, 1] 0
  have h1 := le_Hs v ![a * b, a + b, 1] 1
  have h2 := le_Hs v ![a * b, a + b, 1] 2
  simp only [Matrix.cons_val, map_one, map_mul] at h0 h1 h2
  have ha : (1 : Γ) ≤ max 1 (v a) := le_max_left _ _
  have hb : (1 : Γ) ≤ max 1 (v b) := le_max_left _ _
  apply le_antisymm
  · apply Hs_le v
    refine fin3 ?_ ?_ ?_
    · simp only [Matrix.cons_val, map_mul]; exact mul_le_mul' (le_max_right _ _) (le_max_right _ _)
    · simp only [Matrix.cons_val]
      refine (v.map_add a b).trans (max_le ?_ ?_)
      · exact (le_max_right 1 (v a)).trans (le_mul_of_one_le_right' hb)
      · exact (le_max_right 1 (v b)).trans (le_mul_of_one_le_left' ha)
    · simp only [Matrix.cons_val, map_one]; exact one_le_mul ha hb
  · rcases le_or_gt (v a) 1 with ha' | ha' <;> rcases le_or_gt (v b) 1 with hb' | hb'
    · rw [max_eq_left ha', max_eq_left hb', one_mul]; exact h2
    · rw [max_eq_left ha', max_eq_right hb'.le, one_mul]
      rwa [Valuation.map_add_eq_of_lt_right v (ha'.trans_lt hb')] at h1
    · rw [max_eq_right ha'.le, max_eq_left hb', mul_one]
      rwa [Valuation.map_add_eq_of_lt_left v (hb'.trans_lt ha')] at h1
    · rw [max_eq_right ha'.le, max_eq_right hb'.le]; exact h0

lemma Hs_x (x : K) : CoordinateVectorSize v ![x, 1, 0] = max 1 (v x) := by
  simp [CoordinateVectorSize, max_comm]

lemma Hs_sym {W : WeierstrassCurve K} (P Q : Pt W) : CoordinateVectorSize v (sym2x P Q) = LocalNaiveHeight v P * LocalNaiveHeight v Q := by
  have hz : LocalNaiveHeight v (0 : Pt W) = 1 := by
    show max 1 (v 0) = 1
    simp
  rcases exPt W P with rfl | ⟨x1, y1, h1, rfl⟩ <;> rcases exPt W Q with rfl | ⟨x2, y2, h2, rfl⟩
  · rw [sym2x_zero_zero, hz, one_mul]; simp [CoordinateVectorSize]
  · rw [sym2x_zero_some, hz, one_mul, Hs_x]; rfl
  · rw [sym2x_some_zero, hz, mul_one, Hs_x]; rfl
  · rw [sym2x_some_some, gauss]; rfl

section integral
variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_asm (f : R →+* S) (W : WeierstrassCurve R) (i : Fin 3) :
    MvPolynomial.map f (addSubMap W i) = addSubMap (W.map f) i := by
  fin_cases i <;> simp [addSubMap, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

set_option maxHeartbeats 2000000 in
lemma map_asc (f : R →+* S) (W : WeierstrassCurve R) (ij : Fin 3 × Fin 3) :
    MvPolynomial.map f (addSubMapCoeff W ij) = addSubMapCoeff (W.map f) ij := by
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;> simp [addSubMapCoeff, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]
end integral

def W0 {W : WeierstrassCurve K} (hv : IsIntegralUnitDiscriminant v W) : WeierstrassCurve v.integer :=
  ⟨⟨W.a₁, hv.a₁⟩, ⟨W.a₂, hv.a₂⟩, ⟨W.a₃, hv.a₃⟩, ⟨W.a₄, hv.a₄⟩, ⟨W.a₆, hv.a₆⟩⟩

lemma integralModel_map_subtype {W : WeierstrassCurve K} (hv : IsIntegralUnitDiscriminant v W) : (W0 v hv).map v.integer.subtype = W := by
  cases W; rfl

lemma bd {p : MvPolynomial (Fin 3) v.integer} {d : ℕ} (hp : p.IsHomogeneous d) (s : Fin 3 → K) :
    v (MvPolynomial.eval s (MvPolynomial.map v.integer.subtype p)) ≤ CoordinateVectorSize v s ^ d := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  apply Valuation.map_sum_le
  intro m hm
  have hd : ∑ i, m i = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [map_mul, map_prod, ← hd, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_of_le_one_left' (p.coeff m).2).trans (Finset.prod_le_prod' fun i _ => ?_)
  rw [map_pow]; exact pow_le_pow_left' (le_Hs v s i) _

lemma Hv_ne_zero₂ {W : WeierstrassCurve K} (P : Pt W) : LocalNaiveHeight v P ≠ 0 :=
  (zero_lt_one.trans_le (le_max_left _ _)).ne'

lemma Hs_A3_eq_sq {W : WeierstrassCurve K} (hv : IsIntegralUnitDiscriminant v W) [W.IsElliptic] (s : Fin 3 → K)
    (hs : CoordinateVectorSize v s ≠ 0) : CoordinateVectorSize v (A3 W s) = CoordinateVectorSize v s ^ 2 := by
  have hmap := integralModel_map_subtype v hv
  apply le_antisymm
  · apply Hs_le v
    intro i
    have := bd v (isHomogeneous_addSubMap (W0 v hv) i) s
    rwa [map_asm, hmap] at this
  · obtain ⟨i, hi⟩ := Hs_eq v s
    have hΔ : v (↑W.Δ'⁻¹ : K) = 1 := by
      have h := congrArg v (Units.mul_inv W.Δ')
      rwa [map_mul, coe_Δ', hv.Δ, one_mul, map_one] at h
    have hc := addSubMapCoeff_condition W s i
    have hj : ∀ j, v (MvPolynomial.eval s (MvPolynomial.C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W (i, j)) *
        MvPolynomial.eval s (addSubMap W j)) ≤ CoordinateVectorSize v s ^ 2 * CoordinateVectorSize v (A3 W s) := by
      intro j
      have := bd v (isHomogeneous_addSubMapCoeff (W0 v hv) (i, j)) s
      rw [map_asc, hmap] at this
      rw [map_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, map_mul, hΔ, one_mul]
      exact mul_le_mul' this (le_Hs v (A3 W s) j)
    have h4 : CoordinateVectorSize v s ^ 2 * CoordinateVectorSize v s ^ 2 ≤ CoordinateVectorSize v s ^ 2 * CoordinateVectorSize v (A3 W s) := by
      have := Valuation.map_sum_le v (s := Finset.univ) fun j _ => hj j
      simp only [MvPolynomial.eval_mul] at this hc
      rw [hc, map_pow, hi] at this
      rwa [← pow_add]
    exact le_of_mul_le_mul_left h4 (pow_pos (zero_lt_iff.mpr hs) 2)

theorem loc : T.LocalParallelogramLaw := by
  intro K _ W P Q hΔ
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨t, ht, hid⟩ := exId W P Q
  have ht0 : t ≠ 0 := by
    rintro rfl
    refine addSubMap_ne_zero W (sym2x_ne_zero P Q) ?_
    funext i
    simpa [A3] using (hid i).symm
  refine ⟨t, ht0, ht, ?_⟩
  intro Γ _ v hv
  have h1 : CoordinateVectorSize v (fun i => sym2x (P + Q) (P - Q) i * t) = CoordinateVectorSize v (A3 W (sym2x P Q)) := by
    congr 1; funext i; exact hid i
  have hne : CoordinateVectorSize v (sym2x P Q) ≠ 0 := by
    rw [Hs_sym]
    exact mul_ne_zero (Hv_ne_zero₂ v P) (Hv_ne_zero₂ v Q)
  rw [Hs_mul, Hs_sym, Hs_A3_eq_sq v hv _ hne, Hs_sym, mul_pow] at h1
  exact h1

end EllipticTateModule.WeierstrassFormalGroup
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical
noncomputable section
namespace EllipticTateModule.WeierstrassFormalGroup
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {W : WeierstrassCurve K}

def AdditionPolynomialA (W : WeierstrassCurve K) (u1 u2 : K) : K :=
  1 - W.b₄ * (u1 * u2) - W.b₆ * ((u1 + u2) * (u1 * u2)) - W.b₈ * (u1 * u2) ^ 2
def WeierstrassAdditionMiddleCoeff (W : WeierstrassCurve K) (u1 u2 : K) : K :=
  2 * (u1 + u2) + W.b₂ * (u1 * u2) + W.b₄ * ((u1 + u2) * (u1 * u2)) + W.b₆ * (u1 * u2) ^ 2

lemma xCoord_zero : xc (0 : Pt W) = 0 := rfl

lemma xCoord_neg₄ (P : Pt W) : xc (-P) = xc P := by
  rcases exPt W P with rfl | ⟨x, y, h, rfl⟩
  · rw [_root_.neg_zero]
  · rw [neg_some]; rfl

lemma u_eq (P : Pt W) : (xc P)⁻¹ = P.xRep 1 / P.xRep 0 := by
  rcases exPt W P with rfl | ⟨x, y, h, rfl⟩
  · simp [xCoord_zero]
  · simp [xc]

lemma key (W : WeierstrassCurve K) (P Q : Pt W) (hP : P.xRep 0 ≠ 0) (hQ : Q.xRep 0 ≠ 0) :
    ∃ c, c * ((P + Q).xRep 0 * (P - Q).xRep 0) = AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ ∧
      c * ((P + Q).xRep 0 * (P - Q).xRep 1 + (P + Q).xRep 1 * (P - Q).xRep 0) = WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ ∧
      c * ((P + Q).xRep 1 * (P - Q).xRep 1) = ((xc P)⁻¹ - (xc Q)⁻¹) ^ 2 := by
  obtain ⟨t, -, hid⟩ := exId W P Q
  have h0 := hid 0
  have h1 := hid 1
  have h2 := hid 2
  have s0 : ∀ A B : Pt W, sym2x A B 0 = A.xRep 0 * B.xRep 0 := fun _ _ => rfl
  have s1 : ∀ A B : Pt W, sym2x A B 1 = A.xRep 0 * B.xRep 1 + A.xRep 1 * B.xRep 0 := fun _ _ => rfl
  have s2 : ∀ A B : Pt W, sym2x A B 2 = A.xRep 1 * B.xRep 1 := fun _ _ => rfl
  rw [A3_apply_zero] at h0
  rw [A3_apply_one] at h1
  rw [A3_apply_two] at h2
  simp only [s0, s1, s2] at h0 h1 h2
  rw [u_eq P, u_eq Q]
  simp only [AdditionPolynomialA, WeierstrassAdditionMiddleCoeff]
  generalize (P + Q).xRep 0 = a at *
  generalize (P + Q).xRep 1 = b at *
  generalize (P - Q).xRep 0 = c at *
  generalize (P - Q).xRep 1 = d at *
  generalize P.xRep 0 = a1 at *
  generalize P.xRep 1 = c1 at *
  generalize Q.xRep 0 = a2 at *
  generalize Q.xRep 1 = c2 at *
  have he : (a1 * a2) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hP hQ)
  refine ⟨t / (a1 * a2) ^ 2, ?_, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, div_eq_iff he]
  · rw [show (1 - W.b₄ * (c1 / a1 * (c2 / a2)) - W.b₆ * ((c1 / a1 + c2 / a2) * (c1 / a1 * (c2 / a2))) -
        W.b₈ * (c1 / a1 * (c2 / a2)) ^ 2) * (a1 * a2) ^ 2 = (a1 * a2) ^ 2 - W.b₄ * (a1 * a2) * (c1 * c2) -
        W.b₆ * (a1 * c2 + c1 * a2) * (c1 * c2) - W.b₈ * (c1 * c2) ^ 2 by field_simp; ring]
    linear_combination h0
  · rw [show (2 * (c1 / a1 + c2 / a2) + W.b₂ * (c1 / a1 * (c2 / a2)) +
        W.b₄ * ((c1 / a1 + c2 / a2) * (c1 / a1 * (c2 / a2))) + W.b₆ * (c1 / a1 * (c2 / a2)) ^ 2) * (a1 * a2) ^ 2 =
        2 * (a1 * c2 + c1 * a2) * (a1 * a2) + W.b₂ * (a1 * a2) * (c1 * c2) +
        W.b₄ * (a1 * c2 + c1 * a2) * (c1 * c2) + W.b₆ * (c1 * c2) ^ 2 by field_simp; ring]
    linear_combination h1
  · rw [show (c1 / a1 - c2 / a2) ^ 2 * (a1 * a2) ^ 2 = (a1 * c2 + c1 * a2) ^ 2 - 4 * (a1 * a2) * (c1 * c2) by
      field_simp; ring]
    linear_combination h2

include v in
lemma hb (hv : IsIntegralUnitDiscriminant v W) : v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧ v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have h := integralModel_map_subtype v hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h, map_b₂]; exact ((W0 v hv).b₂).2
  · rw [← h, map_b₄]; exact ((W0 v hv).b₄).2
  · rw [← h, map_b₆]; exact ((W0 v hv).b₆).2
  · rw [← h, map_b₈]; exact ((W0 v hv).b₈).2

lemma v2 : v (2 : K) ≤ 1 := by
  rw [show (2 : K) = 1 + 1 by norm_num]
  exact v.map_add_le (map_one v).le (map_one v).le

lemma valuation_formal_addition_estimates (hv : IsIntegralUnitDiscriminant v W) {u1 u2 : K} {r : Γ} (hr : r ≤ 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2 - 1) ≤ r ^ 2 ∧ v (WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2)) ≤ r ^ 2 := by
  obtain ⟨b2, b4, b6, b8⟩ := hb v hv
  have hq : r ^ 2 ≤ 1 := pow_le_one' hr 2
  have hm : ∀ b x : K, v b ≤ 1 → v x ≤ r ^ 2 → v (b * x) ≤ r ^ 2 := fun b x hb hx => by
    rw [map_mul]; exact (mul_le_mul' hb hx).trans_eq (one_mul _)
  have hσ : v (u1 * u2) ≤ r ^ 2 := by rw [map_mul, sq]; exact mul_le_mul' h1 h2
  have hτ : v (u1 + u2) ≤ 1 := (v.map_add_le h1 h2).trans hr
  have hτσ := hm _ _ hτ hσ
  have hσ2 : v ((u1 * u2) ^ 2) ≤ r ^ 2 := by rw [sq]; exact hm _ _ (hσ.trans hq) hσ
  constructor
  · rw [show AdditionPolynomialA W u1 u2 - 1 = -(W.b₄ * (u1 * u2) + W.b₆ * ((u1 + u2) * (u1 * u2)) + W.b₈ * (u1 * u2) ^ 2) by
      simp only [AdditionPolynomialA]; ring, Valuation.map_neg]
    exact v.map_add_le (v.map_add_le (hm _ _ b4 hσ) (hm _ _ b6 hτσ)) (hm _ _ b8 hσ2)
  · rw [show WeierstrassAdditionMiddleCoeff W u1 u2 - 2 * (u1 + u2) = W.b₂ * (u1 * u2) + W.b₄ * ((u1 + u2) * (u1 * u2)) + W.b₆ * (u1 * u2) ^ 2 by
      simp only [WeierstrassAdditionMiddleCoeff]; ring]
    exact v.map_add_le (v.map_add_le (hm _ _ b2 hσ) (hm _ _ b4 hτσ)) (hm _ _ b6 hσ2)

lemma vAf (hv : IsIntegralUnitDiscriminant v W) {u1 u2 : K} {r : Γ} (hr : r < 1) (h1 : v u1 ≤ r) (h2 : v u2 ≤ r) :
    v (AdditionPolynomialA W u1 u2) = 1 := by
  have h := (valuation_formal_addition_estimates v hv hr.le h1 h2).1
  have h' : v (AdditionPolynomialA W u1 u2 - 1) < v (1 : K) := by
    rw [map_one]; exact h.trans_lt (pow_lt_one₀ zero_le hr two_ne_zero)
  rw [show AdditionPolynomialA W u1 u2 = 1 + (AdditionPolynomialA W u1 u2 - 1) by ring, Valuation.map_add_eq_of_lt_left v h', map_one]

lemma E1_u {P : Pt W} (h : E1 v P) : v (xc P)⁻¹ < 1 ∧ P.xRep 0 ≠ 0 := by
  rcases exPt W P with rfl | ⟨x, y, hh, rfl⟩
  · simp [xCoord_zero]
  · rcases h with h | h
    · exact absurd h (by simp)
    · have h' : 1 < v x := h
      have hx : x ≠ 0 := by
        rintro rfl
        simp at h'
      refine ⟨?_, by simpa using hx⟩
      simp only [xc]
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h'

lemma E1_of {P : Pt W} (hα : P.xRep 0 ≠ 0) (h : v (xc P)⁻¹ < 1) : E1 v P := by
  rcases exPt W P with rfl | ⟨x, y, hh, rfl⟩
  · exact .inl rfl
  · have hx : x ≠ 0 := by simpa using hα
    refine .inr ?_
    simp only [xc] at h ⊢
    rw [map_inv₀] at h
    exact (inv_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero v).2 hx))).1 h

lemma core (hv : IsIntegralUnitDiscriminant v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    (P + Q).xRep 0 ≠ 0 ∧ (P - Q).xRep 0 ≠ 0 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ * (xc (P - Q))⁻¹) = ((xc P)⁻¹ - (xc Q)⁻¹) ^ 2 ∧
    AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ * ((xc (P + Q))⁻¹ + (xc (P - Q))⁻¹) = WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ := by
  obtain ⟨c, e0, e1, e2⟩ := key W P Q (E1_u v hP).2 (E1_u v hQ).2
  have hA := vAf v hv hr h1 h2
  have hA0 : AdditionPolynomialA W (xc P)⁻¹ (xc Q)⁻¹ ≠ 0 := by
    intro h; rw [h, _root_.map_zero] at hA; exact zero_ne_one hA
  rw [← e0] at hA0
  have hp : (P + Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  have hm : (P - Q).xRep 0 ≠ 0 := fun h => hA0 (by rw [h]; ring)
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [← e2, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp
  · rw [← e1, ← e0, u_eq (P + Q), u_eq (P - Q)]; field_simp; ring

lemma ab1 {a b : K} {r : Γ} (h1 : v (a + b) ≤ r) (h2 : v (a * b) ≤ r ^ 2) : v a ≤ r := by
  by_contra h
  rw [not_le] at h
  have hb : v b = v a := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Valuation.map_add_eq_of_lt_left v hlt] at h1; exact absurd h h1.not_gt
    · rw [Valuation.map_add_eq_of_lt_right v hgt] at h1; exact absurd (h.trans hgt) h1.not_gt
  rw [map_mul, hb, ← sq] at h2
  exact absurd (pow_lt_pow_left₀ h zero_le two_ne_zero) h2.not_gt

lemma fgAdd (hv : IsIntegralUnitDiscriminant v W) {P Q : Pt W} (hP : E1 v P) (hQ : E1 v Q) {r : Γ} (hr : r < 1)
    (h1 : v (xc P)⁻¹ ≤ r) (h2 : v (xc Q)⁻¹ ≤ r) :
    E1 v (P + Q) ∧ E1 v (P - Q) ∧ v (xc (P + Q))⁻¹ ≤ r ∧ v (xc (P - Q))⁻¹ ≤ r := by
  obtain ⟨hp, hm, hD, hB⟩ := core v hv hP hQ hr h1 h2
  have hA := vAf v hv hr h1 h2
  have hab := congrArg v hD
  have hs := congrArg v hB
  rw [map_mul, hA, one_mul] at hab hs
  have hDle : v (((xc P)⁻¹ - (xc Q)⁻¹) ^ 2) ≤ r ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (v.map_sub_le h1 h2) 2
  have hBle : v (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹) ≤ r := by
    rw [show WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ = 2 * ((xc P)⁻¹ + (xc Q)⁻¹) + (WeierstrassAdditionMiddleCoeff W (xc P)⁻¹ (xc Q)⁻¹ - 2 * ((xc P)⁻¹ + (xc Q)⁻¹)) by ring]
    refine v.map_add_le ?_ (((valuation_formal_addition_estimates v hv hr.le h1 h2).2).trans (by rw [sq]; exact mul_le_of_le_one_left' hr.le))
    rw [map_mul]; exact (mul_le_mul' (v2 v) (v.map_add_le h1 h2)).trans_eq (one_mul _)
  have l1 := ab1 v (r := r) (hs.trans_le hBle) (hab.trans_le hDle)
  have l2 := ab1 v (r := r) (a := (xc (P - Q))⁻¹) (b := (xc (P + Q))⁻¹) (by rw [add_comm]; exact hs.trans_le hBle)
    (by rw [mul_comm]; exact hab.trans_le hDle)
  exact ⟨E1_of v hp (l1.trans_lt hr), E1_of v hm (l2.trans_lt hr), l1, l2⟩

end EllipticTateModule.WeierstrassFormalGroup
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace PointReductionHomomorphism
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

def Rl (v : Valuation K Γ) (π : K → K') (x : K) (x' : K') : Prop := v x ≤ 1 ∧ π x = x'

theorem Rl.zero (h : IsResidueEmbedding v π) : Rl v π 0 0 := by
  have h0 : v (0 : K) ≤ 1 := by simp
  exact ⟨h0, (h.ker 0 h0).2 (by simp)⟩
theorem Rl.one (h : IsResidueEmbedding v π) : Rl v π 1 1 := ⟨by simp, h.one⟩
theorem Rl.add (h : IsResidueEmbedding v π) {a b : K} {a' b' : K'} (ha : Rl v π a a') (hb : Rl v π b b') :
    Rl v π (a + b) (a' + b') :=
  ⟨(v.map_add a b).trans (max_le ha.1 hb.1), by rw [h.add _ _ ha.1 hb.1, ha.2, hb.2]⟩
theorem Rl.mul (h : IsResidueEmbedding v π) {a b : K} {a' b' : K'} (ha : Rl v π a a') (hb : Rl v π b b') :
    Rl v π (a * b) (a' * b') :=
  ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by rw [h.mul _ _ ha.1 hb.1, ha.2, hb.2]⟩
theorem Rl.neg (h : IsResidueEmbedding v π) {a : K} {a' : K'} (ha : Rl v π a a') : Rl v π (-a) (-a') := by
  have h1 : v (-a) ≤ 1 := by rw [Valuation.map_neg]; exact ha.1
  have h2 := (Rl.add h ⟨h1, rfl⟩ ha).2
  rw [neg_add_cancel, (Rl.zero h).2] at h2
  exact ⟨h1, eq_neg_of_add_eq_zero_left h2.symm⟩
theorem Rl.sub (h : IsResidueEmbedding v π) {a b : K} {a' b' : K'} (ha : Rl v π a a') (hb : Rl v π b b') :
    Rl v π (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact Rl.add h ha (Rl.neg h hb)
theorem Rl.pow (h : IsResidueEmbedding v π) {a : K} {a' : K'} (ha : Rl v π a a') (n : ℕ) :
    Rl v π (a ^ n) (a' ^ n) := by
  induction n with
  | zero => simpa using Rl.one h
  | succ n ih => rw [pow_succ, pow_succ]; exact Rl.mul h ih ha
theorem Rl.nat (h : IsResidueEmbedding v π) (n : ℕ) : Rl v π (n : K) (n : K') := by
  induction n with
  | zero => simpa using Rl.zero h
  | succ n ih => push_cast; exact Rl.add h ih (Rl.one h)
theorem Rl.ofNat (h : IsResidueEmbedding v π) (n : ℕ) [n.AtLeastTwo] :
    Rl v π (OfNat.ofNat n) (OfNat.ofNat n) := by
  have := Rl.nat (v := v) (π := π) h (OfNat.ofNat n)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at this
theorem Rl.eq {a b : K} {a' b' : K'} (ha : Rl v π a a') (hb : Rl v π b b') (e : a = b) :
    a' = b' := by
  subst e; exact ha.2.symm.trans hb.2
theorem Rl.of_mul (h : IsResidueEmbedding v π) {l d n : K} {l' d' n' : K'} (hd : Rl v π d d') (h0 : d' ≠ 0)
    (hn : Rl v π n n') (e : l * d = n) (e' : l' * d' = n') : Rl v π l l' := by
  have h1 : v d = 1 :=
    le_antisymm hd.1 (not_lt.1 fun g => h0 (hd.2 ▸ (h.ker _ hd.1).2 g))
  have h2 : v l ≤ 1 := by
    have := hn.1
    rwa [← e, map_mul, h1, mul_one] at this
  have h3 := Rl.eq (Rl.mul h ⟨h2, rfl⟩ hd) hn e
  exact ⟨h2, mul_right_cancel₀ h0 (h3.trans e'.symm)⟩

theorem coefs (h : Gd v π W W') : Rl v π W.a₁ W'.a₁ ∧ Rl v π W.a₂ W'.a₂ ∧ Rl v π W.a₃ W'.a₃ ∧
    Rl v π W.a₄ W'.a₄ ∧ Rl v π W.a₆ W'.a₆ := by
  obtain ⟨_, hi, rfl⟩ := h
  exact ⟨⟨hi.a₁, rfl⟩, ⟨hi.a₂, rfl⟩, ⟨hi.a₃, rfl⟩, ⟨hi.a₄, rfl⟩, ⟨hi.a₆, rfl⟩⟩

theorem delta (h : Gd v π W W') : W'.Δ ≠ 0 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefs h
  have hr := h.rd
  have hD : Rl v π W.Δ W'.Δ := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  intro h0
  exact absurd h.int.Δ ((hr.ker _ hD.1).1 (hD.2.trans h0)).ne

theorem lt_sq {g : Γ} (hg : 1 < g) : g < g * g := by
  have := mul_lt_mul_of_pos_left hg (zero_lt_one.trans hg)
  rwa [mul_one] at this

theorem y_int (h : Gd v π W W') {x y : K} (he : W.toAffine.Equation x y) (hx : v x ≤ 1) :
    v y ≤ 1 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefs h
  have hr := h.rd
  have X : Rl v π x (π x) := ⟨hx, rfl⟩
  have hb : Rl v π (W.a₁ * x + W.a₃) (W'.a₁ * π x + W'.a₃) := by
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  have hc : Rl v π (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
      (π x ^ 3 + W'.a₂ * π x ^ 2 + W'.a₄ * π x + W'.a₆) := by
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  by_contra hy
  have hy := not_le.1 hy
  rw [equation_iff] at he
  have e : y * y = (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) - (W.a₁ * x + W.a₃) * y := by
    linear_combination he
  have h1 : v y * v y ≤ v y := by
    rw [← map_mul, e]
    refine (v.map_sub _ _).trans (max_le (hc.1.trans hy.le) ?_)
    rw [map_mul]; exact mul_le_of_le_one_left' hb.1
  exact absurd h1 (not_le.2 (lt_sq hy))

theorem eq_red (h : Gd v π W W') {x y : K} (he : W.toAffine.Equation x y) (hx : v x ≤ 1) :
    W'.toAffine.Nonsingular (π x) (π y) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefs h
  have hr := h.rd
  have X : Rl v π x (π x) := ⟨hx, rfl⟩
  have Y : Rl v π y (π y) := ⟨y_int h he hx, rfl⟩
  refine (W'.toAffine.equation_iff_nonsingular_of_Δ_ne_zero (delta h)).1 ?_
  rw [equation_iff] at he ⊢
  refine Rl.eq (v := v) (π := π) ?_ ?_ he
  · repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  · repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr

theorem point_some_congr₂ {F : Type} [Field F] {E : WeierstrassCurve F} {x y x' y' : F} (hx : x = x')
    (hy : y = y') {h : E.toAffine.Nonsingular x y} {h' : E.toAffine.Nonsingular x' y'} :
    (Point.some x y h : Pt E) = Point.some x' y' h' := by
  subst hx hy; rfl

theorem red_some (h : Gd v π W W') {x y : K} (hn : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) :
    red v π W W' (Point.some x y hn) = Point.some (π x) (π y) (eq_red h hn.1 hx) := by
  have e : pm W W' π (Point.some x y hn) = Point.some (π x) (π y) (eq_red h hn.1 hx) :=
    dif_pos _
  rw [← e]; exact if_pos hx

theorem red_big {x y : K} (hn : W.toAffine.Nonsingular x y) (hx : 1 < v x) :
    red v π W W' (Point.some x y hn) = 0 := if_neg (not_le.2 hx)

theorem red_zero : red v π W W' 0 = 0 := by
  have e : xc (0 : Pt W) = 0 := rfl
  have e2 : pm W W' π 0 = 0 := rfl
  simp [red, e, e2]

theorem red_zero_iff (h : Gd v π W W') (P : Pt W) : red v π W W' P = 0 ↔ E1 v P := by
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => red_zero⟩
  | some x y hn =>
    by_cases hx : v x ≤ 1
    · rw [red_some h hn hx]
      refine ⟨fun g => (nomatch g), fun g => ?_⟩
      rcases g with g | g
      · exact nomatch g
      · exact absurd hx (not_le.2 g)
    · have hx := not_le.1 hx
      exact ⟨fun _ => Or.inr hx, fun _ => red_big hn hx⟩

theorem red_neg (h : Gd v π W W') {x y : K} (hn : W.toAffine.Nonsingular x y) (hx : v x ≤ 1) :
    red v π W W' (-Point.some x y hn) = -red v π W W' (Point.some x y hn) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefs h
  have hr := h.rd
  have X : Rl v π x (π x) := ⟨hx, rfl⟩
  have Y : Rl v π y (π y) := ⟨y_int h hn.1 hx, rfl⟩
  have N : Rl v π (W.toAffine.negY x y) (W'.toAffine.negY (π x) (π y)) := by
    simp only [negY]
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  rw [Point.neg_some, red_some h _ hx, red_some h hn hx, Point.neg_some]
  exact point_some_congr₂ rfl N.2

theorem sl {F : Type} [Field F] (E : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) :
    E.toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ ∧
    E.toAffine.slope x₁ x₂ y₁ y₂ * (y₁ + y₂ + E.a₁ * x₂ + E.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E.a₂ * (x₁ + x₂) + E.a₄ - E.a₁ * y₁ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ E.toAffine.negY x₁ y₂ := fun e => hxy ⟨rfl, e⟩
    have e := Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst e
    have hd : y₁ - E.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have e2 : y₁ + y₁ + E.a₁ * x₁ + E.a₃ = y₁ - E.toAffine.negY x₁ y₁ := by
      rw [negY]; ring
    rw [slope_of_Y_ne rfl hy, e2, div_mul_cancel₀ _ hd]
    exact ⟨by ring, by ring⟩
  · have he : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [equation_iff] at h₁ h₂
    rw [slope_of_X_ne hx]
    refine ⟨div_mul_cancel₀ _ he, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff he]
    linear_combination h₁ - h₂

theorem addX_big (hr : IsResidueEmbedding v π) {l x₁ x₂ : K} {x₁' x₂' : K'} (ha : Rl v π W.a₁ W'.a₁)
    (hb : Rl v π W.a₂ W'.a₂) (X₁ : Rl v π x₁ x₁') (X₂ : Rl v π x₂ x₂') (hl : 1 < v l) :
    1 < v (W.toAffine.addX x₁ x₂ l) := by
  have hc : Rl v π (W.a₂ + x₁ + x₂) (W'.a₂ + x₁' + x₂') := by
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  have e : W.toAffine.addX x₁ x₂ l = l * l + (W.a₁ * l - (W.a₂ + x₁ + x₂)) := by
    rw [addX]; ring
  have h1 : v (W.a₁ * l - (W.a₂ + x₁ + x₂)) ≤ v l := by
    refine (v.map_sub _ _).trans (max_le ?_ (hc.1.trans hl.le))
    rw [map_mul]; exact mul_le_of_le_one_left' ha.1
  have h2 : v (W.a₁ * l - (W.a₂ + x₁ + x₂)) < v (l * l) := by
    rw [map_mul]; exact h1.trans_lt (lt_sq hl)
  rw [e, Valuation.map_add_eq_of_lt_left v h2, map_mul]
  exact hl.trans (lt_sq hl)
end PointReductionHomomorphism
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace PointReductionHomomorphism
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'} {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

theorem add_int (h : Gd v π W W') {x₁ y₁ x₂ y₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx₁ : v x₁ ≤ 1) (hx₂ : v x₂ ≤ 1) :
    red v π W W' (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      red v π W W' (Point.some x₁ y₁ h₁) + red v π W W' (Point.some x₂ y₂ h₂) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefs h
  have hr := h.rd
  have X₁ : Rl v π x₁ (π x₁) := ⟨hx₁, rfl⟩
  have X₂ : Rl v π x₂ (π x₂) := ⟨hx₂, rfl⟩
  have Y₁ : Rl v π y₁ (π y₁) := ⟨y_int h h₁.1 hx₁, rfl⟩
  have Y₂ : Rl v π y₂ (π y₂) := ⟨y_int h h₂.1 hx₂, rfl⟩
  have n₁ := eq_red h h₁.1 hx₁
  have n₂ := eq_red h h₂.1 hx₂
  have E : Rl v π (x₁ - x₂) (π x₁ - π x₂) := Rl.sub hr X₁ X₂
  have S : Rl v π (y₁ - y₂) (π y₁ - π y₂) := Rl.sub hr Y₁ Y₂
  have D : Rl v π (y₁ + y₂ + W.a₁ * x₂ + W.a₃) (π y₁ + π y₂ + W'.a₁ * π x₂ + W'.a₃) := by
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  have N : Rl v π (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
      (π x₁ ^ 2 + π x₁ * π x₂ + π x₂ ^ 2 + W'.a₂ * (π x₁ + π x₂) + W'.a₄ - W'.a₁ * π y₁) := by
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  have G : Rl v π (W.toAffine.negY x₂ y₂) (W'.toAffine.negY (π x₂) (π y₂)) := by
    simp only [negY]
    repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
  rw [red_some h h₁ hx₁, red_some h h₂ hx₂]
  by_cases c : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq c.1 c.2, red_zero,
      Point.add_of_Y_eq (Rl.eq X₁ X₂ c.1) (Rl.eq Y₁ G c.2)]
  rw [Point.add_some c]
  have L := sl W h₁.1 h₂.1 c
  by_cases c' : π x₁ = π x₂ ∧ π y₁ = W'.toAffine.negY (π x₂) (π y₂)
  · rw [Point.add_of_Y_eq c'.1 c'.2]
    refine red_big _ (addX_big hr a1 a2 X₁ X₂ ?_)
    by_contra hl
    have Lr : Rl v π (W.toAffine.slope x₁ x₂ y₁ y₂) (π (W.toAffine.slope x₁ x₂ y₁ y₂)) :=
      ⟨not_lt.1 hl, rfl⟩
    have e1 := Rl.eq (Lr.mul hr E) S L.1
    have e2 := Rl.eq (Lr.mul hr D) N L.2
    have hx := c'.1
    have hd : π y₁ + π y₂ + W'.a₁ * π x₂ + W'.a₃ = 0 := by
      have := c'.2
      rw [negY] at this
      linear_combination this
    rw [hx, sub_self, mul_zero] at e1
    have hy := sub_eq_zero.1 e1.symm
    rw [hd, mul_zero, ← hx] at e2
    rw [← hx, ← hy] at hd
    rw [nonsingular_iff] at n₁
    rcases n₁.2 with g | g
    · exact g (by linear_combination e2)
    · exact g (by linear_combination hd)
  · have L' := sl W' n₁.1 n₂.1 c'
    have Lr : Rl v π (W.toAffine.slope x₁ x₂ y₁ y₂)
        (W'.toAffine.slope (π x₁) (π x₂) (π y₁) (π y₂)) := by
      by_cases hx : π x₁ = π x₂
      · refine Rl.of_mul hr D (fun z => c' ⟨hx, ?_⟩) N L.2 L'.2
        rw [negY]; linear_combination z
      · exact Rl.of_mul hr E (sub_ne_zero.2 hx) S L.1 L'.1
    have AX : Rl v π (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W'.toAffine.addX (π x₁) (π x₂) (W'.toAffine.slope (π x₁) (π x₂) (π y₁) (π y₂))) := by
      simp only [addX]
      repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
    have AY : Rl v π (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W'.toAffine.addY (π x₁) (π x₂) (π y₁)
          (W'.toAffine.slope (π x₁) (π x₂) (π y₁) (π y₂))) := by
      simp only [addY, negY, negAddY, addX]
      repeat' first | assumption | apply Rl.ofNat hr | apply Rl.add hr | apply Rl.sub hr | apply Rl.mul hr | apply Rl.neg hr | apply Rl.pow hr
    rw [red_some h _ AX.1, Point.add_some c']
    exact point_some_congr₂ AX.2 AY.2

theorem not_E1 {P : Pt W} (hP : ¬E1 v P) :
    ∃ x y, ∃ hn : W.toAffine.Nonsingular x y, P = Point.some x y hn ∧ v x ≤ 1 := by
  cases P with
  | zero => exact absurd (Or.inl rfl) hP
  | some x y hn => exact ⟨x, y, hn, rfl, not_lt.1 fun g => hP (Or.inr g)⟩

theorem add_ne (h : Gd v π W W') {P Q : Pt W} (hP : ¬E1 v P) (hQ : ¬E1 v Q) :
    red v π W W' (P + Q) = red v π W W' P + red v π W W' Q := by
  obtain ⟨x₁, y₁, h₁, rfl, hx₁⟩ := not_E1 hP
  obtain ⟨x₂, y₂, h₂, rfl, hx₂⟩ := not_E1 hQ
  exact add_int h h₁ h₂ hx₁ hx₂

theorem neg_ne (h : Gd v π W W') {P : Pt W} (hP : ¬E1 v P) :
    red v π W W' (-P) = -red v π W W' P := by
  obtain ⟨x, y, hn, rfl, hx⟩ := not_E1 hP
  exact red_neg h hn hx

theorem mixed (hF : T.FormalGroupFirstOrder) (h : Gd v π W W') {P Q : Pt W} (hP : ¬E1 v P) (hQ : E1 v Q) :
    red v π W W' (P + Q) = red v π W W' P + red v π W W' Q := by
  have hi := h.int
  have nR : ¬E1 v (P + Q) := fun g => hP (by
    have := (hF K Γ v W (P + Q) (-Q) hi g (hF K Γ v W Q Q hi hQ hQ).2.1).1
    rwa [add_neg_cancel_right] at this)
  have nN : ¬E1 v (-P) := fun g => hP (by
    have := (hF K Γ v W (-P) (-P) hi g g).2.1
    rwa [neg_neg] at this)
  have e : P + Q + -P = Q := by abel
  have := add_ne h nR nN
  rw [e, (red_zero_iff h Q).2 hQ, neg_ne h hP] at this
  rw [(red_zero_iff h Q).2 hQ, add_zero]
  exact add_neg_eq_zero.1 this.symm

theorem red_add (hF : T.FormalGroupFirstOrder) (h : Gd v π W W') (P Q : Pt W) :
    red v π W W' (P + Q) = red v π W W' P + red v π W W' Q := by
  by_cases hP : E1 v P <;> by_cases hQ : E1 v Q
  · have := (hF K Γ v W P Q h.int hP hQ).1
    rw [(red_zero_iff h _).2 this, (red_zero_iff h _).2 hP, (red_zero_iff h _).2 hQ, add_zero]
  · rw [add_comm P, add_comm (red v π W W' P)]; exact mixed hF h hQ hP
  · exact mixed hF h hP hQ
  · exact add_ne h hP hQ

theorem surj (h : Gd v π W W') [IsAlgClosed K] (hs : ∀ z, ∃ x, v x ≤ 1 ∧ π x = z) :
    Function.Surjective (red v π W W') := by
  intro Q
  cases Q with
  | zero => exact ⟨0, red_zero⟩
  | some x' y' hn =>
    obtain ⟨x, hx, rfl⟩ := hs x'
    have hΔ : W.Δ ≠ 0 := fun z => by
      have := h.int.Δ
      rw [z, map_zero] at this
      exact zero_ne_one this
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X +
        Polynomial.C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) : Polynomial K)
      (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
    have he : W.toAffine.Equation x y := by
      rw [equation_iff]
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hy
      linear_combination hy
    have hm := (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 he
    rcases Y_eq_of_X_eq hn.1 (eq_red h he hx).1 rfl with e | e
    · exact ⟨_, (red_some h hm hx).trans (point_some_congr₂ rfl e.symm)⟩
    · refine ⟨-Point.some x y hm, ?_⟩
      rw [red_neg h hm hx, red_some h hm hx, Point.neg_some]
      exact point_some_congr₂ rfl e.symm
end PointReductionHomomorphism

theorem t_red (hF : T.FormalGroupFirstOrder) : T.ReductionIsHom := by
  intro K K' _ _ Γ _ v π W W' h
  refine ⟨PointReductionHomomorphism.delta h, PointReductionHomomorphism.red_add hF h, PointReductionHomomorphism.red_zero_iff h, fun x y hn hx => ?_,
    fun _ hs => PointReductionHomomorphism.surj h hs⟩
  exact ⟨PointReductionHomomorphism.y_int h hn.1 hx, PointReductionHomomorphism.eq_red h hn.1 hx, PointReductionHomomorphism.red_some h hn hx⟩
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace EndomorphismDegreeForm

abbrev Z0 := WithZero (Multiplicative ℤ)

theorem seq_const (s : ℤ → ℤ) (h0 : ∀ n, 0 ≤ s n) (h : ∀ n, s (n + 1) + s (n - 1) = 2 * s n) :
    s 1 = s 0 := by
  have hD : ∀ n : ℤ, s (n + 1) - s n = s 1 - s 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := h (i + 1)
      rw [show (i : ℤ) + 1 - 1 = i by ring] at this
      linarith
    | pred i ih =>
      have := h (-(i : ℤ))
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring]
      linarith
  have hs : ∀ n : ℤ, s n = s 0 + n * (s 1 - s 0) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => have := hD i; linarith
    | pred i ih =>
      have := hD (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
      linarith
  set d := s 1 - s 0 with hd
  have a0 := h0 0
  rcases lt_trichotomy d 0 with hn | hz | hp
  · have := h0 (s 0 + 1)
    rw [hs] at this
    nlinarith
  · linarith
  · have := h0 (-(s 0 + 1))
    rw [hs] at this
    nlinarith

theorem quad_rad {A : Type} [AddCommGroup A] (q : A → ℤ) (h0 : ∀ a, 0 ≤ q a)
    (hq : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (c : A) (hc : q c = 0) (a : A) :
    q (a + c) = q a := by
  have := seq_const (fun n => q (a + n • c)) (fun n => h0 _) (fun n => by
    have := hq (a + n • c) c
    rw [hc] at this
    have e1 : a + n • c + c = a + (n + 1) • c := by rw [add_zsmul, one_zsmul, add_assoc]
    have e2 : a + n • c - c = a + (n - 1) • c := by rw [sub_zsmul, one_zsmul]; abel
    rw [e1, e2] at this
    simpa using this)
  simpa using this

theorem pair_le {ι : Type} (f : ι → ℤ) (hf : (Function.support f).Finite) (h0 : ∀ i, 0 ≤ f i)
    {i k : ι} (hik : i ≠ k) : f i + f k ≤ ∑ᶠ i, f i := by
  have hs : Function.support f ⊆ ↑(hf.toFinset ∪ {i, k}) := by
    intro x hx; simp only [Finset.coe_union, Set.mem_union]; left; simpa using hx
  rw [finsum_eq_sum_of_support_subset f hs, ← Finset.sum_pair hik]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; simp only [Finset.mem_union]; exact Or.inr hx)
    (fun _ _ _ => h0 _)

theorem uniq {ι : Type} (f : ι → ℤ) (hf : (Function.support f).Finite) (h0 : ∀ i, 0 ≤ f i)
    (h2 : ∑ᶠ i, f i = 2) (hg : ∀ i, f i ≠ 0 → 2 ≤ f i) : ∃ i, f i = 2 ∧ ∀ k, k ≠ i → f k = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [finsum_eq_zero_of_forall_eq_zero hc] at h2
    omega
  have h1 := single_le_finsum i hf h0
  have h3 := hg i hi
  refine ⟨i, by omega, fun k hk => ?_⟩
  by_contra hc
  have := hg k hc
  have := pair_le f hf h0 hk.symm
  omega

theorem log_pos {X : Z0} (h : 1 < X) : 0 < WithZero.log X := by
  have h0 : X ≠ 0 := (zero_lt_one.trans h).ne'
  simpa using (WithZero.log_lt_log one_ne_zero h0).2 h

theorem log_nonneg {X : Z0} (h : 1 ≤ X) : 0 ≤ WithZero.log X := by
  have h0 : X ≠ 0 := (zero_lt_one.trans_le h).ne'
  simpa using (WithZero.log_le_log one_ne_zero h0).2 h

theorem two_le_log {L : Type} [Field L] (v : Valuation L Z0) (W : WeierstrassCurve L) (hI : IsIntegralUnitDiscriminant v W)
    {x y : L} (he : W.toAffine.Equation x y) (hx : 1 < v x) : 2 ≤ WithZero.log (v x) := by
  have hX0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  rw [equation_iff] at he
  have key : y * (y + (W.a₁ * x + W.a₃)) = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    linear_combination he
  have hxx : v x ≤ v x ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left' hx.le
  have h1x : (1 : Z0) ≤ v x ^ 2 := hx.le.trans hxx
  have hr : v (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ v x ^ 2 := by
    refine v.map_add_le (v.map_add_le ?_ ?_) (hI.a₆.trans h1x)
    · rw [map_mul, map_pow]; exact mul_le_of_le_one_left' hI.a₂
    · rw [map_mul]; exact (mul_le_of_le_one_left' hI.a₄).trans hxx
  have hlt : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hv3 : v (x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = v x ^ 3 := by
    rw [Valuation.map_add_eq_of_lt_left v (by rw [map_pow]; exact hr.trans_lt hlt), map_pow]
  have hs : v (W.a₁ * x + W.a₃) ≤ v x := by
    refine v.map_add_le ?_ (hI.a₃.trans hx.le)
    rw [map_mul]; exact mul_le_of_le_one_left' hI.a₁
  rw [← key, map_mul] at hv3
  by_cases hY : v y ≤ v x
  · exfalso
    have : v (y + (W.a₁ * x + W.a₃)) ≤ v x := v.map_add_le hY hs
    have h2 : v y * v (y + (W.a₁ * x + W.a₃)) ≤ v x ^ 2 := by
      rw [pow_two]; exact mul_le_mul' hY this
    rw [hv3] at h2
    exact absurd hlt (not_lt.2 h2)
  · push Not at hY
    rw [Valuation.map_add_eq_of_lt_left v (hs.trans_lt hY)] at hv3
    have hY0 : v y ≠ 0 := (zero_lt_one.trans (hx.trans hY)).ne'
    have := congrArg WithZero.log hv3
    rw [WithZero.log_mul hY0 hY0, WithZero.log_pow] at this
    have hp := log_pos hx
    simp only [nsmul_eq_mul] at this
    push_cast at this
    omega

end EndomorphismDegreeForm
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace EndomorphismDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K} (D : CurveFunctionField W)

abbrev lg (φ : Pt (W.map D.j)) (i : D.ι) : ℤ := WithZero.log (LocalNaiveHeight (D.v i) φ)

theorem one_le_Hv {L : Type} [Field L] (v : Valuation L Z0) {W : WeierstrassCurve L} (P : Pt W) :
    1 ≤ LocalNaiveHeight v P := le_max_left _ _

theorem posLog_valuation_xCoord_nonneg (φ : Pt (W.map D.j)) (i : D.ι) : 0 ≤ lg D φ i := log_nonneg (one_le_Hv _ _)

theorem posLog_valuation_xCoord_eq_zero {φ : Pt (W.map D.j)} {i : D.ι} (h : ¬ 1 < D.v i (xc φ)) : lg D φ i = 0 := by
  have : LocalNaiveHeight (D.v i) φ = 1 := max_eq_left (not_lt.1 h)
  simp [lg, this]

theorem posLog_valuation_xCoord_support_finite (φ : Pt (W.map D.j)) : (Function.support (lg D φ)).Finite := by
  by_cases h : xc φ = 0
  · refine Set.finite_empty.subset fun i hi => hi (posLog_valuation_xCoord_eq_zero D ?_)
    simp [h]
  · refine (D.fin _ h).subset fun i hi hv => hi (posLog_valuation_xCoord_eq_zero D ?_)
    simp [hv]

theorem gd (hΔ : W.Δ ≠ 0) (i : D.ι) : Gd (D.v i) (D.π i) (W.map D.j) W where
  rd := D.rd i
  int :=
    { a₁ := (D.cst i _).1, a₂ := (D.cst i _).1, a₃ := (D.cst i _).1, a₄ := (D.cst i _).1
      a₆ := (D.cst i _).1
      Δ := by
        rw [W.map_Δ]
        have h1 := D.cst i W.Δ
        refine le_antisymm h1.1 (not_lt.1 fun h => hΔ ?_)
        rw [← h1.2]
        exact ((D.rd i).ker _ h1.1).2 h }
  eq := by
    show W = ⟨D.π i (D.j W.a₁), D.π i (D.j W.a₂), D.π i (D.j W.a₃), D.π i (D.j W.a₄), D.π i (D.j W.a₆)⟩
    simp only [(D.cst i _).2]

theorem c_some {a b : K} (h : W.toAffine.Nonsingular a b) :
    D.c (.some a b h) = .some (D.j a) (D.j b) ((map_nonsingular _ D.j.injective a b).2 h) := by
  simp only [CurveFunctionField.c, pm]
  rw [dif_pos]

theorem ev_c (hR : T.ReductionIsHom) (hΔ : W.Δ ≠ 0) (i : D.ι) (R : Pt W) : D.ev i (D.c R) = R := by
  rcases R with _ | ⟨a, b, h⟩
  · show red _ _ _ _ (pm W _ D.j .zero) = _
    simp [red, pm, xc]
    rfl
  · rw [c_some]
    obtain ⟨-, h', e⟩ := (hR D.L K Z0 (D.v i) (D.π i) (W.map D.j) W (gd D hΔ i)).2.2.2.1 (D.j a) (D.j b)
      ((map_nonsingular _ D.j.injective a b).2 h) (D.cst i a).1
    simp only [CurveFunctionField.ev]
    rw [e]
    simp only [(D.cst i _).2]

theorem ev_zero_iff (hR : T.ReductionIsHom) (hΔ : W.Δ ≠ 0) (i : D.ι) {φ : Pt (W.map D.j)} (hφ : φ ≠ 0) :
    D.ev i φ = 0 ↔ 1 < D.v i (xc φ) := by
  have := (hR D.L K Z0 (D.v i) (D.π i) (W.map D.j) W (gd D hΔ i)).2.2.1 φ
  simpa [CurveFunctionField.ev, E1, hφ] using this

theorem two_le_posLog_valuation_xCoord (hΔ : W.Δ ≠ 0) (i : D.ι) {φ : Pt (W.map D.j)} (h : 1 < D.v i (xc φ)) : 2 ≤ lg D φ i := by
  have e : LocalNaiveHeight (D.v i) φ = D.v i (xc φ) := max_eq_right h.le
  rw [lg, e]
  rcases φ with _ | ⟨x, y, hn⟩
  · simp [xc] at h
  · exact two_le_log _ _ (gd D hΔ i).int hn.1 h

theorem two_le_lg_iff_one_lt_valuation_xc (hΔ : W.Δ ≠ 0) (i : D.ι) (φ : Pt (W.map D.j)) : 2 ≤ lg D φ i ↔ 1 < D.v i (xc φ) := by
  refine ⟨fun h => ?_, two_le_posLog_valuation_xCoord D hΔ i⟩
  by_contra hc
  rw [posLog_valuation_xCoord_eq_zero D hc] at h
  omega

theorem nonempty_ι : Nonempty D.ι := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  have := D.two
  rw [finsum_of_isEmpty] at this
  omega

theorem const_of (f : D.L) (hf : ∀ i, D.v i f ≤ 1) : ∃ a, f = D.j a := by
  obtain ⟨i₀⟩ := nonempty_ι D
  refine ⟨D.π i₀ f, ?_⟩
  by_contra hne
  set a := D.π i₀ f with ha
  have hne' : f - D.j a ≠ 0 := sub_ne_zero.2 hne
  have h1 : ∀ i, D.v i (f - D.j a) ≤ 1 := fun i => (D.v i).map_sub_le (hf i) (D.cst i a).1
  have hπ : D.π i₀ (f - D.j a) = 0 := by
    have := (D.rd i₀).add _ _ (h1 i₀) (D.cst i₀ a).1
    rw [sub_add_cancel, (D.cst i₀ a).2, ← ha] at this
    simpa using this.symm
  have hlt := ((D.rd i₀).ker _ (h1 i₀)).1 hπ
  have h0 : ∀ i, D.v i (f - D.j a) ≠ 0 := fun i => (D.v i).ne_zero_iff.2 hne'
  have hnn : ∀ i, 0 ≤ -WithZero.log (D.v i (f - D.j a)) := fun i => by
    have := (WithZero.log_le_log (h0 i) one_ne_zero).2 (h1 i)
    simp only [WithZero.log_one] at this
    omega
  have hs : (Function.support fun i => -WithZero.log (D.v i (f - D.j a))).Finite :=
    (D.fin _ hne').subset fun i hi hv => hi (by simp [hv])
  have h2 := single_le_finsum i₀ hs hnn
  rw [finsum_neg_distrib, D.prod _ hne'] at h2
  have := (WithZero.log_lt_log (h0 i₀) one_ne_zero).2 hlt
  simp only [WithZero.log_one] at this
  omega

end EndomorphismDegreeForm
end EllipticTateModule
end
end
