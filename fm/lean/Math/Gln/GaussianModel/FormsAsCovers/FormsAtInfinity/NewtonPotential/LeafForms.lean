import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} {x : Point n} {W : Forms n}

def scaleF (f : Idx n → ℂ) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) := .pi fun s => (∏ a ∈ s, f a) • .proj s

lemma scaleF_apply (f : Idx n → ℂ) (w s) : scaleF f w s = (∏ a ∈ s, f a) * w s := rfl

lemma scaleF_wedge (f : Idx n → ℂ) (a w) : scaleF f (wedge a w) = f a • wedge a (scaleF f w) := by
  ext s; by_cases h : a ∈ s <;> simp [scaleF_apply, ExteriorFockSpace.wedge_apply, h]
  rw [← mul_prod_erase s f h]; ring

lemma contract_scaleF (f : Idx n → ℂ) (a w) : contract a (scaleF f w) = f a • scaleF f (contract a w) := by
  ext s; by_cases h : a ∈ s <;> simp [scaleF_apply, ExteriorFockSpace.contract_apply, h]
  ring

structure Scaling where
  c : ℂ
  d : ℂ
  t : Bool → ℂ
  norm : ‖c‖ * ‖d‖ = 1
  ne : ∀ e, t e ≠ 0
  eq : t true = t false * (c * d)

namespace Scaling

variable (σ : Scaling)

lemma c_ne : σ.c ≠ 0 := fun h => by simpa [h] using σ.norm
lemma d_ne : σ.d ≠ 0 := fun h => by simpa [h] using σ.norm
lemma mem (hx : x ∈ dom n) : rescale σ.c σ.d x ∈ dom n := ⟨smul_ne_zero σ.c_ne hx.1, hx.2⟩

def on : Period n → ℂ := Sum.elim (fun _ => σ.c) fun _ => σ.d

lemma on_ne (a : Period n) : σ.on a ≠ 0 := by cases a; exacts [σ.c_ne, σ.d_ne]

def factor : Idx n → ℂ := Sum.elim (fun a => σ.t false * σ.on a) fun a => σ.t true * conj (σ.on a)

lemma factor_idx (e) (a : Period n) : σ.factor (idx e a) = σ.t e * tw e (σ.on a) := by cases e <;> rfl

def eig (n : ℕ) (l : ℂ) : Submodule ℂ (Forms n) where
  carrier := {W | ∀ x ∈ dom n, scaleF σ.factor (W (rescale σ.c σ.d x)) = l • W x}
  zero_mem' _ _ := by simp
  add_mem' a b x hx := by simp [a x hx, b x hx]
  smul_mem' c _ a x hx := by simp [a x hx, smul_comm c]

def scales (n : ℕ) (k : ℂ) : Submodule ℂ (FormOperator n) where
  carrier := {B | ∀ l, ∀ W ∈ σ.eig n l, B W ∈ σ.eig n (k * l)}
  zero_mem' _ _ _ := zero_mem _
  add_mem' a b l W w := add_mem (a l W w) (b l W w)
  smul_mem' c _ a l W w := Submodule.smul_mem _ c (a l W w)

lemma one : 1 ∈ σ.scales n 1 := fun l W w => by rwa [one_mul]

lemma mul {A B : FormOperator n} {k l m : ℂ} (a : A ∈ σ.scales n k) (b : B ∈ σ.scales n l) (e : k * l = m := by simp) :
    A * B ∈ σ.scales n m := fun _ W w => by rw [← e, mul_assoc]; exact a _ _ (b _ W w)

lemma dd (e) {X : Period n → SmoothVectorField n} (k : ℂ)
    (h : ∀ a x, σ.on a • X a (rescale σ.c σ.d x) = k • rescale σ.c σ.d (X a x)) :
    dd e X ∈ σ.scales n (σ.t e * tw e k) := fun l W w x hx => by
  have r : Differentiable ℝ (rescale (n := n) σ.c σ.d) := by unfold rescale; fun_prop
  have d := W.smooth.diff (σ.mem hx)
  have a (u) : scaleF σ.factor (wirtingerDeriv e W (rescale σ.c σ.d x) (rescale σ.c σ.d u)) = l • wirtingerDeriv e W x u := by
    rw [← wirtinger_eq_of_eq_on_line (v := u) (d.comp x (r x)) d (fun t => by simp [rescale, smul_comm t]),
      ← wirtinger_clm_comp _ (d.comp x (r x)), ← wirtinger_const_smul (W.smooth.diff hx)]
    exact wirtinger_congr_dom w hx e u
  simp only [differential_apply₂ _ _ _ hx, differential_apply₂ _ _ _ (σ.mem hx), map_sum, smul_sum, scaleF_wedge, factor_idx]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_smul, ← map_smul, ← map_smul (scaleF _), ← wirtinger_smul_right, h, wirtinger_smul_right]
  simp only [map_smul, a, mul_smul]

lemma del (e) : del e ∈ σ.scales n (σ.t e) := by
  have := σ.dd e (X := fun a : Period n => constV (dir a)) 1 fun a x => by cases a <;> simp [on, rescale, dir]
  rwa [map_one, mul_one] at this

lemma theta (e) : theta e ∈ σ.scales n (σ.t e * tw e (σ.c * σ.d)) :=
  σ.dd e (X := slideVectorField) (σ.c * σ.d) fun a x => by cases a <;> ext <;> simp [on, rescale, slide] <;> ring

lemma d₁ : d₁ ∈ σ.scales n (σ.t false) := add_mem (σ.del _) <| by
  convert σ.theta (n := n) true using 2
  rw [σ.eq, mul_assoc, tw_true, Complex.mul_conj', norm_mul, σ.norm]; simp

lemma d₂ : d₂ ∈ σ.scales n (σ.t true) := sub_mem (σ.del _) (σ.eq ▸ σ.theta false)

lemma wedgeOp (e) {h : Fin n → Coef n} (k : ℂ) (s : ∀ i x, h i (rescale σ.c σ.d x) = k * h i x) :
    wedgeOp e (Sum.elim h 0) ∈ σ.scales n (σ.t e * tw e (σ.c * k)) := fun l W w x hx => by
  simp only [wedgeOp_apply, map_sum, map_smul, scaleF_wedge, w x hx, smul_sum, factor_idx]
  refine sum_congr rfl fun a _ => ?_
  cases a <;> simp [s, on]; module

lemma contractOp (e) {h : Fin n → Coef n} (k : ℂ) (s : ∀ i x, h i (rescale σ.c σ.d x) = k * h i x) :
    contractOp e (Sum.elim 0 (timesG h)) ∈ σ.scales n (tw e (k / σ.d) / σ.t e) := fun l W w x hx => by
  have c (a : Period n) (w) : scaleF σ.factor (contract (idx e a) w) =
      (σ.t e * tw e (σ.on a))⁻¹ • contract (idx e a) (scaleF σ.factor w) := by
    rw [contract_scaleF, factor_idx, inv_smul_smul₀ (by simp [σ.ne, σ.on_ne])]
  have t (i) : timesG h i (rescale σ.c σ.d x) = k * timesG h i x := by
    simp only [timesG, Coef.sum_apply, Coef.mul_apply, s, mul_sum, mul_assoc]; rfl
  simp only [contractOp_apply, map_sum, map_smul, c, w x hx, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  cases a <;> simp [t, on]; module

lemma rlen (p : Fin n → ℂ) : (len (σ.c • p) : ℂ) = ‖σ.c‖ * len p := by simp [len, mul_pow, ← mul_sum]

lemma conj_c : conj σ.c = (‖σ.c‖ : ℂ) ^ 2 / σ.c := by rw [← Complex.conj_mul']; simp [σ.c_ne]

lemma ell (p : Fin n → ℂ) (a j) : ell (σ.c • p) a j = (‖σ.c‖ : ℂ)⁻¹ * ell p a j := by
  have := σ.c_ne; have : (‖σ.c‖ : ℂ) ≠ 0 := by simpa
  simp only [Newton.ell, σ.rlen, Pi.smul_apply, smul_eq_mul, map_mul, σ.conj_c, _root_.mul_inv]
  generalize (len p : ℂ)⁻¹ = r; field_simp

lemma beta (i : Fin n) (x) : βC i (rescale σ.c σ.d x) = σ.d * βC i x := by simp [βC, rescale, mul_sum, mul_assoc]

lemma dualP (i : Fin n) (x) : dualP i (rescale σ.c σ.d x) = σ.c⁻¹ * dualP i x := by
  have := σ.c_ne; have : (‖σ.c‖ : ℂ) ≠ 0 := by simpa
  simp only [Newton.dualP, Coef.mul_apply, Coef.pow_apply, reciprocalLengthCoef_apply, Coef.bar_apply, pCoord_apply, rescale, σ.rlen,
    Pi.smul_apply, smul_eq_mul, tw_true, map_mul, σ.conj_c, _root_.mul_inv]
  generalize (len x.2.1 : ℂ)⁻¹ = r; field_simp

lemma conv {Ω : Type} [MeasurableSpace Ω] {k : Kernel n Ω} (r : k.IsRound) (R) : conv k R ∈ σ.scales n 1 := by
  intro l W w x hx
  have := σ.c_ne; have := σ.d_ne
  let u : Flat n := Sum.elim (fun _ => σ.c / ‖σ.c‖) fun _ => (‖σ.c‖ * σ.d)⁻¹
  have s (v : Flat n) : shift v (rescale σ.c σ.d x) = rescale σ.c σ.d (shift (u * v) x) := by
    ext <;> simp [shift, rescale, frameAt, gen, proj, σ.ell, u, mul_sum, sum_mul] <;>
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by field_simp
  rw [conv_apply _ _ _ hx, conv_apply _ _ _ (σ.mem hx), ← ContinuousLinearMap.integral_comp_comm _ (conv_integrable _ _ _ (σ.mem hx)),
    ← r u (by simp [u, σ.c_ne, σ.norm, -mul_inv_rev]) _ (contDiff_along W R hx).continuous, one_mul, ← integral_smul]
  simp only [map_smul, s, w _ ((shift_mem _ x).2 hx), mul_smul_comm, smul_comm l]

lemma K₀ (R) : K₀ R ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := by
  have c := σ.c_ne; have d := σ.d_ne; have t := σ.ne
  have a (e) : tilt e βC (timesG Newton.dualP) ∈ σ.scales n 1 := σ.mul (σ.wedgeOp e _ σ.beta) (σ.contractOp e _ σ.dualP) (by
    have := t e; have : tw e σ.c ≠ 0 := by simpa
    have : tw e σ.d ≠ 0 := by simpa
    simp only [map_mul, map_div₀, map_inv₀]; field_simp)
  have y (x : Point n) : yAt (rescale σ.c σ.d x) = σ.c * σ.d * yAt x := by
    simp only [yAt_eq, σ.beta, mul_sum]; exact sum_congr rfl fun _ _ => by simp only [rescale, Pi.smul_apply, smul_eq_mul]; ring
  have b (e) : tilt e Newton.dualP (timesG fun j => βC j - yC * Newton.dualP j) ∈ σ.scales n 1 :=
    σ.mul (σ.wedgeOp e _ σ.dualP) (σ.contractOp e σ.d fun i x => by
      simp only [Coef.sub_apply, Coef.mul_apply, yC_apply_eq_yAt, y, σ.beta, σ.dualP]; field_simp) (by simp [c, d, t])
  have g (e) : (gaugeOf e).1 ∈ σ.scales n 1 := σ.mul (add_mem σ.one (a e)) (add_mem σ.one (b e))
  have h (e) : (gaugeOf e)⁻¹.1 ∈ σ.scales n 1 := σ.mul (sub_mem σ.one (b e)) (sub_mem σ.one (a e))
  have l : lefschetz ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := sum_mem fun a _ =>
    σ.mul (σ.contractOp false (h := ellCoef a) _ fun j x => σ.ell _ a j) (σ.contractOp true (h := ellCoef a) _ fun j x => σ.ell _ a j) (by
      rw [div_mul_div_comm, tw_true, tw_false, Complex.mul_conj', div_eq_mul_inv _ σ.d, ← _root_.mul_inv, norm_inv, norm_mul]
      simp [σ.norm])
  exact Submodule.smul_mem _ _ (σ.mul (σ.mul (σ.mul (g false) (g true) rfl)
    (σ.mul l (σ.conv (exists_green n).choose_spec.choose_spec.1 R) rfl) rfl) (σ.mul (h true) (h false) rfl))

lemma hat {A : FormOperator n} (k : A ∈ σ.scales n (σ.t false * σ.t true)⁻¹) : hat A ∈ σ.scales n 1 := by
  have := σ.ne false; have := σ.ne true
  exact sub_mem (add_mem (sub_mem (σ.mul (σ.mul σ.d₁ σ.d₂ rfl) k (by field_simp)) (σ.mul (σ.mul σ.d₁ k rfl) σ.d₂ (by field_simp)))
    (σ.mul (σ.mul σ.d₂ k rfl) σ.d₁ (by field_simp))) (σ.mul (σ.mul k σ.d₂ rfl) σ.d₁ (by field_simp))

lemma step (R) (i : ℕ) : (1 - Newton.hat (Newton.K₀ R)) ^ i ∈ σ.scales n 1 := by
  induction i with
  | zero => exact σ.one
  | succ i h => rw [pow_succ]; exact σ.mul h (sub_mem σ.one (σ.hat (σ.K₀ R)))

lemma P (R) : P R ∈ σ.scales n 1 := σ.step R _
lemma K (R) : K R ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := σ.mul (σ.K₀ R) (sum_mem fun i _ => σ.step R i)
lemma S (R) : S R ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := sub_mem (σ.mul (σ.P _) (σ.K _)) (σ.mul (σ.K _) (σ.P _))
lemma Z (j) : Z j ∈ σ.scales n 1 := add_mem (σ.P _)
  (σ.mul (σ.mul σ.d₁ σ.d₂ rfl) (sum_mem fun _ _ => σ.S _) (mul_inv_cancel₀ (mul_ne_zero (σ.ne _) (σ.ne _))))

end Scaling

def double : Scaling := ⟨1, 1, fun _ => 2, by simp, by simp, by simp⟩

def IsDegree (k : ℕ) (W : Forms n) : Prop := ∀ x, HasDegree k (W x)

lemma isDegree_iff {k} : IsDegree k W ↔ W ∈ double.eig n (2 ^ k) := by
  have f : (double.factor : Idx n → ℂ) = fun _ => 2 := by ext ((a | a) | a | a) <;> simp [Scaling.factor, Scaling.on, double]
  have e (x : Point n) : HasDegree k (W x) ↔ scaleF double.factor (W (rescale double.c double.d x)) = (2 : ℂ) ^ k • W x := by
    have i (a : ℕ) : (2 : ℂ) ^ a = 2 ^ k ↔ a = k := by norm_cast; simp
    rw [f]; simp [HasDegree, funext_iff, scaleF_apply, rescale, double, i, or_iff_not_imp_left]
  refine ⟨fun h x _ => (e x).1 (h x), fun h x => ?_⟩
  by_cases hx : x ∈ dom n
  exacts [(e x).2 (h x hx), fun _ _ => by rw [W.apply_of_notMem hx]; rfl]

namespace IsDegree

variable {k : ℕ}

lemma op {B : FormOperator n} {l} {m} (h : IsDegree k W) (b : B ∈ double.scales n l) (e : l * 2 ^ k = 2 ^ m) : IsDegree m (B W) :=
  isDegree_iff.2 (e ▸ b _ W (isDegree_iff.1 h))

theorem d₁ (h : IsDegree k W) : IsDegree (k + 1) (d₁ W) := h.op double.d₁ (pow_succ' _ _).symm
theorem d₂ (h : IsDegree k W) : IsDegree (k + 1) (d₂ W) := h.op double.d₂ (pow_succ' _ _).symm
theorem K₀ (h : IsDegree (k + 2) W) (R) : IsDegree k (K₀ R W) := h.op (double.K₀ R) (by simp only [double]; ring)
theorem K (h : IsDegree (k + 2) W) (R) : IsDegree k (K R W) := h.op (double.K R) (by simp only [double]; ring)
theorem S (h : IsDegree (k + 2) W) (R) : IsDegree k (S R W) := h.op (double.S R) (by simp only [double]; ring)
theorem hat (h : IsDegree k W) (R) : IsDegree k (hat (Newton.K₀ R) W) := h.op (double.hat (double.K₀ R)) (one_mul _)
theorem P (h : IsDegree k W) (R) : IsDegree k (P R W) := h.op (double.P R) (one_mul _)
theorem Z (h : IsDegree k W) (j) : IsDegree k (Z j W) := h.op (double.Z j) (one_mul _)

end IsDegree

end FormsAsCovers.Infinity.Newton
