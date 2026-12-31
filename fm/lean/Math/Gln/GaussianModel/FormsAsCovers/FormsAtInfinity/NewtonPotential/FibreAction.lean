import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.HomotopyOperators

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Matrix

variable {n : ℕ} {x : Point n} (e e' : Bool)

lemma mul_wedgeOp (c : Coef n) (h) : Commute (mul c) (wedgeOp e h) :=
  FormOperator.ext fun W x _ => by simp [wedgeOp_apply, smul_sum, smul_comm (c x)]

lemma mul_contractOp (c : Coef n) (h) : Commute (mul c) (contractOp e h) :=
  FormOperator.ext fun W x _ => by simp [contractOp_apply, smul_sum, smul_comm (c x)]

lemma ac_apply {A B C : FormOperator n} (h : ac A B = C) (W) : A (B W) = C W - B (A W) := eq_sub_of_add_eq congr($h W)

lemma shear_wedgeOp {a b : Fin n → Coef n} {h k : Period n → Coef n}
    (s : ∀ x ∈ dom n, ∀ l, k l x = h l x + (if e = e' then ∑ j, h (.inr j) x * b j x else 0) * Sum.elim a 0 l x) :
    SemiconjBy (shear e a b).1 (wedgeOp e' h) (wedgeOp e' k) := by
  have c : wedgeOp e' k = wedgeOp e' h + wedgeOp e (Sum.elim a 0) * ac (wedgeOp e' h) (contractOp e (Sum.elim 0 b)) := by
    rw [ac_wedgeOp_contractOp]
    refine FormOperator.ext fun W x hx => ?_
    split_ifs at s ⊢ with p
    · simp only [LinearMap.add_apply, Module.End.mul_apply, Forms.add_apply, wedgeOp_apply, ← sum_add_distrib, s x hx, p]
      refine sum_congr rfl fun l _ => ?_
      simp [-map_sum]; module
    · simp [wedgeOp_apply, s x hx]
  have z (W) : wedgeOp e (Sum.elim a 0) (wedgeOp e (Sum.elim a 0) W) = 0 := congr($(wedgeOp_sq e _) W)
  have t (W) : contractOp e (Sum.elim 0 b) (wedgeOp e (Sum.elim a 0) W) =
      -wedgeOp e (Sum.elim a 0) (contractOp e (Sum.elim 0 b) W) := (neg_eq_iff_eq_neg.2 congr($(tilt_eq e a b) W)).symm
  rw [c]
  refine LinearMap.ext fun W => ?_
  simp [shear, tilt, ac, ac_apply (ac_wedgeOp e' e h (Sum.elim a 0)), t, z]

lemma shear_contractOp {a b : Fin n → Coef n} {h k : Period n → Coef n}
    (s : ∀ x ∈ dom n, ∀ l, k l x = h l x - (if e' = e then ∑ j, a j x * h (.inl j) x else 0) * (Sum.elim 0 b l : Coef n) x) :
    SemiconjBy (shear e a b).1 (contractOp e' h) (contractOp e' k) := by
  have c : contractOp e' k = contractOp e' h - ac (wedgeOp e (Sum.elim a 0)) (contractOp e' h) * contractOp e (Sum.elim 0 b) := by
    rw [ac_wedgeOp_contractOp]
    refine FormOperator.ext fun W x hx => ?_
    split_ifs at s ⊢ with p
    · simp [contractOp_apply, s x hx, p, sub_smul, smul_sum, mul_smul, add_sub_assoc]
    · simp [contractOp_apply, s x hx]
  have z (W) : contractOp e (Sum.elim 0 b) (contractOp e (Sum.elim 0 b) W) = 0 := congr($(contractOp_sq e _) W)
  have t (W) : contractOp e (Sum.elim 0 b) (wedgeOp e (Sum.elim a 0) W) =
      -wedgeOp e (Sum.elim a 0) (contractOp e (Sum.elim 0 b) W) := (neg_eq_iff_eq_neg.2 congr($(tilt_eq e a b) W)).symm
  rw [c]
  refine LinearMap.ext fun W => ?_
  simp [shear, tilt, ac, ac_apply (ac_contractOp e e' (Sum.elim 0 b) h), t, z]; abel

lemma gauge_semiconj {A B : FormOperator n} (s : SemiconjBy (gaugeOf e).1 A B) (a : Commute (gaugeOf (!e)).1 A)
    (b : Commute (gaugeOf (!e)).1 B) : SemiconjBy gauge.1 A B := by
  cases e; exacts [s.mul_left a, SemiconjBy.mul_left b s]

lemma commute_lefschetz {A : FormOperator n} (h : ∀ e a, ac A (iota e a) = 0) : Commute A lefschetz :=
  LinearMap.ext fun W => by simp [lefschetz, ac_apply (h _ _)]

lemma commute_K₀ {A B : FormOperator n} (s : SemiconjBy gauge.1 A B) (d : A ∈ diffOps n) (m : ∀ v, Commute A (move v))
    (l : Commute A lefschetz) (R) : Commute B (K₀ R) :=
  .smul_right (Commute.symm ((s.mul_left (l.mul_right (commute_conv _ R d m)).symm).mul_left s.units_inv_symm_left)) _

theorem IsBase.commute_K₀ {h : Coef n} (b : IsBase h) (e R) : Commute (mul (h.bar e)) (K₀ R) := by
  have s (e' a b) : Commute (shear e' a b).1 (mul (h.bar e)) :=
    ((Commute.one_right _).add_right ((mul_wedgeOp _ _ _).mul_right (mul_contractOp _ _ _))).symm
  exact Newton.commute_K₀ (((s _ _ _).mul_left (s _ _ _)).mul_left ((s _ _ _).mul_left (s _ _ _))) (mul_mem_diffOps _)
    (fun v => FormOperator.ext fun W x hx => by simp [b.shift v hx])
    (.sum_right _ _ _ fun a _ => (mul_contractOp _ _ _).mul_right (mul_contractOp _ _ _)) R

lemma sum_dualP (hx : x ∈ dom n) : ∑ i, dualP i x * x.2.1 i = 1 := by
  have l : (len x.2.1 : ℂ) ≠ 0 := by simpa using (len_pos hx.1).ne'
  simp [dualP, mul_assoc, ← mul_sum, ← len_sq, l]

def detDyCoef (a : Period n) : Coef n := detCoef * Sum.elim βC (fun k => ∑ i, invEntryCoef k i * pC i) a

lemma detDyCoef_inr (k : Fin n) (x) : detDyCoef (.inr k) x = detAt x * ((Matrix.of x.1)⁻¹ *ᵥ x.2.1) k := by
  simp [detDyCoef, mulVec, dotProduct]

lemma sum_detDyCoef_mul_timesG (hx : x ∈ dom n) (s : Fin n → Coef n) :
    ∑ k, detDyCoef (.inr k) x * timesG s k x = detAt x * ∑ i, s i x * x.2.1 i := by
  have : ((fun i => s i x) ᵥ* Matrix.of x.1) ⬝ᵥ ((Matrix.of x.1)⁻¹ *ᵥ x.2.1) = ∑ i, s i x * x.2.1 i := by
    rw [← dotProduct_mulVec, mulVec_mulVec, mul_inv hx, one_mulVec]; rfl
  rw [← this, dotProduct, mul_sum]
  exact sum_congr rfl fun k _ => by simp only [detDyCoef_inr, timesG, vecMul, dotProduct]; simp; ring

theorem dyWedgeOperator_K₀ (R) : Commute (dyWedgeOperator e) (K₀ R : FormOperator n) := by
  let h : Period n → Coef n := Sum.elim 0 fun k => detDyCoef (.inr k)
  have o (h : Period n → Coef n) : Commute (gaugeOf (!e)).1 (wedgeOp e h) :=
    Commute.mul_left (shear_wedgeOp _ _ (by simp)) (shear_wedgeOp _ _ (by simp))
  refine commute_K₀ (A := wedgeOp e h) (B := wedgeOp e detDyCoef) (gauge_semiconj e
    (.mul_left (y := wedgeOp e h) (shear_wedgeOp e e fun x hx l => ?_) (shear_wedgeOp e e fun x hx l => ?_)) (o _) (o _))
    (sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _)) (fun v => FormOperator.ext fun W x _ => ?_)
    (commute_lefschetz fun e' a => ?_) R
  · cases l <;> simp [h, sum_detDyCoef_mul_timesG hx, sum_dualP hx]; rfl
  · simp [h, sum_detDyCoef_mul_timesG hx, sub_mul, mul_assoc, ← mul_sum, sum_dualP hx, ← yAt_eq]
  · simp only [Module.End.mul_apply, wedgeOp_apply, move_apply, Fintype.sum_sum_type, h, Sum.elim_inr, detDyCoef_inr,
      shift_inv, shift_p, ← mulVec_mulVec, sub_mulVec, nil_mulVec]
    simp
  · rw [iota, ac_wedgeOp_contractOp, ite_eq_right_iff]
    refine fun _ => (mul_congr fun x hx => ?_).trans (map_zero _)
    simp [-map_sum, h, show row a = timesG (ellCoef a) from rfl, sum_detDyCoef_mul_timesG hx, ell_dot]

lemma det_add_outer (hx : x ∈ dom n) (c r : Fin n → ℂ) :
    (Matrix.of x.1 + vecMulVec c r).det = detAt x * (1 + r ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ c) := by
  rw [← det_one_add_replicateCol_mul_replicateRow (ι := Unit), ← vecMulVec_eq, detAt, ← det_mul, mul_add, mul_vecMulVec,
    mulVec_mulVec, mul_inv hx]
  simp

lemma detDyCoef_inl (i : Fin n) (x) : detDyCoef (.inl i) x = detAt x * (x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ Pi.single i 1) := by
  rw [dotProduct_mulVec]; simp [detDyCoef, βC_apply]

lemma wirtinger_det_dir (hx : x ∈ dom n) (a) : wirtingerDeriv e (detCoef : Coef n) x (dir a) = if e then 0 else 0 * detDyCoef a x :=
  wirtinger_of_affine_on_line (detCoef.smooth.diff hx) (fun t => by cases a <;> simp [detAt, dir]) e

lemma wirtinger_det_slide (hx : x ∈ dom n) (a) : wirtingerDeriv e (detCoef : Coef n) x (slide x a) = if e then 0 else 1 * detDyCoef a x := by
  refine wirtinger_of_affine_on_line (detCoef.smooth.diff hx) (fun t => ?_) e
  rcases a with i | k
  · refine Eq.trans (congrArg det ?_) ((det_add_outer hx (t • Pi.single i 1) x.2.2).trans ?_)
    · ext; simp [slide, vecMulVec_apply, mul_assoc]
    · simp only [detDyCoef_inl, mulVec_smul, dotProduct_smul, smul_eq_mul, detCoef_apply]; ring
  · refine Eq.trans (congrArg det ?_) ((det_add_outer hx x.2.1 (t • Pi.single k 1)).trans ?_)
    · ext; simp [slide, vecMulVec_apply]
    · simp [detDyCoef_inr]; ring

lemma wirtinger_det_mul_y_dir (hx : x ∈ dom n) (a) : wirtingerDeriv e (detCoef * yC : Coef n) x (dir a) = if e then 0 else 1 * detDyCoef a x := by
  have y (x : Point n) : yAt x = x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1 := by
    rw [yAt_eq, dotProduct_mulVec]; simp only [βC_apply]; rfl
  refine wirtinger_of_affine_on_line ((detCoef * yC).smooth.diff hx) (fun t => ?_) e
  cases a <;> simp [y, dir, detAt, detDyCoef_inl, detDyCoef_inr, mulVec_add, mulVec_smul] <;> ring

lemma wirtinger_det_mul_y_slide (hx : x ∈ dom n) (a) : wirtingerDeriv e (detCoef * yC : Coef n) x (slide x a) = if e then 0 else 0 * detDyCoef a x := by
  let Y (x : Point n) := (Matrix.of x.1 + vecMulVec x.2.1 x.2.2).det - (Matrix.of x.1).det
  have y (x) (hx : x ∈ dom n) : Y x = (detCoef * yC : Coef n) x := by
    simp only [Y, det_add_outer hx, dotProduct_mulVec, Coef.mul_apply, yC_apply_eq_yAt, yAt_eq, βC_apply, detCoef_apply]
    simp only [detAt, dotProduct]; ring
  rw [← wirtinger_congr_dom y hx]
  refine wirtinger_of_affine_on_line (((detCoef * yC).smooth.congr y).diff hx) (fun t => ?_) e
  rcases a with i | k
  · have : Y (x + t • slide x (.inl i)) = (Matrix.of x.1 + vecMulVec (t • Pi.single i 1 + x.2.1) x.2.2).det -
        (Matrix.of x.1 + vecMulVec (t • Pi.single i 1) x.2.2).det := by
      refine congrArg₂ (det · - det ·) ?_ ?_ <;> ext <;> simp [slide, vecMulVec_apply, add_mul, mul_assoc, add_assoc]
    simp only [this]; simp only [Y, det_add_outer hx, mulVec_add, dotProduct_add, smul_eq_mul, detAt]; ring
  · have : Y (x + t • slide x (.inr k)) = (Matrix.of x.1 + vecMulVec x.2.1 (t • Pi.single k 1 + x.2.2)).det -
        (Matrix.of x.1 + vecMulVec x.2.1 (t • Pi.single k 1)).det := by
      refine congrArg₂ (det · - det ·) ?_ ?_ <;> ext <;> simp [slide, vecMulVec_apply, mul_add, mul_left_comm, add_assoc]
    simp only [this]; simp only [Y, det_add_outer hx, add_dotProduct, smul_eq_mul, detAt]; ring

lemma differential_mul₂ {X : Period n → SmoothVectorField n} {h : Coef n} {c : ℂ}
    (k : ∀ e, ∀ x ∈ dom n, ∀ a, wirtingerDeriv e h x (X a x) = if e then 0 else c * detDyCoef a x) (W : Forms n) :
    dd e X (mul (h.bar e') W) = mul (h.bar e') (dd e X W) + (if e = e' then tw e c else 0) • dyWedgeOperator e W :=
  Forms.ext fun x hx => by
    have l (a) : wirtingerDeriv e (mul (h.bar e') W) x (X a x) = tw e' (h x) • wirtingerDeriv e W x (X a x) +
        tw e' (if e != e' then 0 else c * detDyCoef a x) • W x := by
      rw [← k _ x hx, ← wirtinger_tw]; exact wirtingerDeriv_smul ((h.bar e').smooth.diff hx) (W.smooth.diff hx) e _
    rw [show dyWedgeOperator e = wedgeOp e (detDyCoef (n := n)) from rfl, differential_apply₂ _ _ _ hx]
    simp only [l]
    by_cases p : e = e' <;> simp [differential_apply₂ _ _ _ hx, wedgeOp_apply, p, sum_add_distrib, smul_sum, mul_smul, -Fintype.sum_sum_type]

variable (W : Forms n)

lemma del_det : del e (mul (detCoef.bar e') W) = mul (detCoef.bar e') (del e W) :=
  (differential_mul₂ e e' (X := fun a => constV (dir a)) (fun e _ => wirtinger_det_dir e) W).trans (by simp [del_eq])

lemma theta_y : theta e (mul ((detCoef * yC).bar e') W) = mul ((detCoef * yC).bar e') (theta e W) :=
  (differential_mul₂ e e' (X := slideVectorField) (fun e _ => wirtinger_det_mul_y_slide e) W).trans (by simp [theta_eq])

lemma theta_det : theta e (mul (detCoef.bar e') W) = mul (detCoef.bar e') (theta e W) + if e = e' then dyWedgeOperator e W else 0 :=
  (differential_mul₂ e e' (X := slideVectorField) (fun e _ => wirtinger_det_slide e) W).trans (by simp [theta_eq])

lemma del_y : del e (mul ((detCoef * yC).bar e') W) = mul ((detCoef * yC).bar e') (del e W) + if e = e' then dyWedgeOperator e W else 0 :=
  (differential_mul₂ e e' (X := fun a => constV (dir a)) (fun e _ => wirtinger_det_mul_y_dir e) W).trans (by simp [del_eq])

lemma del_dyWedgeOperator : del e (dyWedgeOperator e' W) = -dyWedgeOperator e' (del e W) := by
  have k (W : Forms n) : dyWedgeOperator e' W = theta e' (mul (detCoef.bar e') W) - mul (detCoef.bar e') (theta e' W) := by simp [theta_det]
  simp [k, del_det, ac_apply (ac_del_theta e e')]; abel

lemma theta_dyWedgeOperator : theta e (dyWedgeOperator e' W) = -dyWedgeOperator e' (theta e W) := by
  have k (W : Forms n) : dyWedgeOperator e' W = del e' (mul ((detCoef * yC).bar e') W) - mul ((detCoef * yC).bar e') (del e' W) := by simp [del_y]
  simp [k, theta_y, ac_apply ((ac_comm _ _).trans (ac_del_theta e' e))]; abel

variable {b c : ℂ} {W}

lemma IsEqn.mem {B : FormOperator n} (h : IsEqn b c B) (V) : B V ∈ ideal n b c := Submodule.subset_span ⟨B, V, h, rfl⟩

lemma keeps_ideal {T : FormOperator n} (h : ∀ B V, IsEqn b c B → T (B V) ∈ ideal n b c) (w : W ∈ ideal n b c) : T W ∈ ideal n b c :=
  Submodule.span_le (p := (ideal n b c).comap T).2 (by rintro _ ⟨B, V, k, rfl⟩; exact h B V k) w

lemma mul_sub_const (h : Coef n) (c : ℂ) : mul ((h - algebraMap ℂ (Coef n) c).bar e) = mul (h.bar e) - tw e c • 1 :=
  FormOperator.ext fun W x _ => by simp [sub_smul]

lemma del_ideal (w : W ∈ ideal n b c) : del e W ∈ ideal n b c := keeps_ideal (fun B V h => by
  have m := h.mem (del e V)
  cases h with
  | det e' => simpa [mul_sub_const, del_det] using m
  | y e' =>
    convert add_mem m (Submodule.smul_mem _ (if e = e' then 1 else 0) ((IsEqn.dy e).mem V)) using 1
    simp [mul_sub_const, del_y, add_sub_right_comm]
  | dy e' => simpa [del_dyWedgeOperator] using m) w

lemma theta_ideal (w : W ∈ ideal n b c) : theta e W ∈ ideal n b c := keeps_ideal (fun B V h => by
  have m := h.mem (theta e V)
  cases h with
  | y e' => simpa [mul_sub_const, theta_y] using m
  | det e' =>
    convert add_mem m (Submodule.smul_mem _ (if e = e' then 1 else 0) ((IsEqn.dy e).mem V)) using 1
    simp [mul_sub_const, theta_det, add_sub_right_comm]
  | dy e' => simpa [theta_dyWedgeOperator] using m) w

theorem d₁_ideal (w : W ∈ ideal n b c) : d₁ W ∈ ideal n b c := add_mem (del_ideal _ w) (theta_ideal _ w)
theorem d₂_ideal (w : W ∈ ideal n b c) : d₂ W ∈ ideal n b c := sub_mem (del_ideal _ w) (theta_ideal _ w)

theorem IsEqn.commute_K₀ {B : FormOperator n} (h : IsEqn b c B) (R) : Commute B (K₀ R) := by
  cases h with
  | det e => rw [mul_sub_const]; exact (isBase_detCoef.commute_K₀ e R).sub_left ((Commute.one_left _).smul_left _)
  | y e =>
    rw [mul_sub_const]
    exact (IsBase.commute_K₀ ⟨fun z => z.2.1 * z.2.2, fun _ _ _ => by fun_prop, fun _ _ => by simp [baseOf]⟩ e R).sub_left
      ((Commute.one_left _).smul_left _)
  | dy e => exact dyWedgeOperator_K₀ e R

theorem K₀_ideal (R) (w : W ∈ ideal n b c) : K₀ R W ∈ ideal n b c :=
  keeps_ideal (fun B V h => by rw [← Module.End.mul_apply, ← (h.commute_K₀ R).eq]; exact h.mem _) w

theorem made_ideal {B : FormOperator n} (m : B ∈ made n) (w : W ∈ ideal n b c) : B W ∈ ideal n b c :=
  made_keeps (M := ideal n b c) (fun _ w => d₁_ideal (d₂_ideal w)) (fun R _ w => K₀_ideal R w) (fun R _ w => by
    simp only [hat, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply]
    exact sub_mem (add_mem (sub_mem (d₁_ideal (d₂_ideal (K₀_ideal R w))) (d₁_ideal (K₀_ideal R (d₂_ideal w))))
      (d₂_ideal (K₀_ideal R (d₁_ideal w)))) (K₀_ideal R (d₂_ideal (d₁_ideal w)))) m W w

theorem Z_fibre (p : d₁ W ∈ ideal n b c) (q : d₂ W ∈ ideal n b c) (j : ℕ) :
    Z j W - (W - d₁ (d₂ (K 1 W))) ∈ ideal n b c := by
  have k {B} (m : B ∈ made n) : (d₁ * B * d₂ + (B * d₂ - d₂ * B) * d₁ : FormOperator n) W ∈ ideal n b c := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply]
    exact add_mem (d₁_ideal (made_ideal m q)) (sub_mem (made_ideal m (d₂_ideal p)) (d₂_ideal (made_ideal m p)))
  induction j with
  | zero =>
    convert k (K_made 1) using 1
    rw [show Z 0 = (1 - hat (K 1) : FormOperator n) by simp [Z, hat_K]]; simp [hat]; abel
  | succ j i => convert add_mem i (k (S_made (2 ^ j))) using 1; rw [← Z_succ]; simp

end FormsAsCovers.Infinity.Newton
