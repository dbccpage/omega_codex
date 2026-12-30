import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.NormsAreLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

namespace FormsAsCovers.Infinity.Norm.Setup

open Tests Sheaves Filter Topology Fibre
open MvPolynomial (X)

variable {P : Type} {Y : Space P} (F : Setup Y) (l : Filter P)

def co : F.coords →ₗ[ℝ] F.Local l where
  toFun f := F.cls l (X (F.z * f.1))
  map_add' f g := by rw [← cls_add f.2.one g.2.one, ← mul_add]; rfl
  map_smul' c f := by rw [← cls_smul f.2.one, ← mul_smul_comm]; rfl

theorem co_apply (f : F.coords) : F.cls l (X (F.z * f.1)) = F.co l f := rfl

@[simp] theorem co_one : F.co l 1 = 0 :=
  cls_null (X_mem (1 : F.coords).2.one) (Space.cls_eq_zero.1 (by simpa using Space.cls_flat F.flat_z F.dom.div))

variable {F l} {f g : F.coords} {t : ℝ} {φ φ' φ'' : ℝ → ℝ}

theorem co_congr (e : f.1 =ᶠ[l] g.1) : F.co l f = F.co l g := (flat_zero (e.mono fun p e => by simp [e])).cls_eq f.2.one g.2.one

theorem semi_comp (h : Tendsto f.1 l (𝓝 t)) (k : Twice φ φ' φ'') (z : φ t = 0 ∧ φ' t = 0 ∧ φ'' t = 0) :
    F.Semi l (F.z * fun p => φ (f.1 p)) := by
  obtain ⟨K, -, r⟩ := Coord.exists_on f.2
  refine semi_of_mul K fun c p => ?_
  obtain ⟨a, b, m, s⟩ := ((k.size.tendsto t).eventually_le_const (u := c) (by simpa [z])).exists_Ioo_subset
  exact ⟨_, h (Ioo_mem_nhds m.1 m.2), r k _ Set.ordConnected_Ioo c p.le s⟩

theorem co_comp (h : Tendsto f.1 l (𝓝 t)) (k : Twice φ φ' φ'') (e : ∀ p, g.1 p = φ (f.1 p)) :
    F.co l g = φ' t • F.co l f + (φ'' t / 2) • F.co l ((f - t • 1) ^ 2) := by
  have s := twice_id.sub (twice_const t)
  have r := ((k.sub (twice_const (φ t))).sub ((twice_const (φ' t)).mul s)).sub ((twice_const (φ'' t / 2)).mul (s.mul s))
  let u := g - φ t • 1 - φ' t • (f - t • 1) - (φ'' t / 2) • (f - t • 1) ^ 2
  have : F.co l u = 0 := Flat.cls ⟨(semi_comp h r (by norm_num)).congr (.of_forall fun p => by simp [u, e, sq]),
    (semi_comp h r.neg (by norm_num)).congr (.of_forall fun p => by simp [u, e]; ring)⟩ u.2.one
  simpa [u, sub_sub, sub_eq_zero] using this

theorem semi_sq (h : Tendsto f.1 l (𝓝 0)) : F.Semi l (F.z * f.1 ^ 2) := by
  obtain ⟨B, p, b⟩ := f.2.bdd
  obtain ⟨K, -, r⟩ := exists_sq p b f.2.one
  exact semi_of_mul K fun c p => ⟨_, h.abs.eventually_le_const (by simpa), r c p.le⟩

theorem co_mul (h : Tendsto f.1 l (𝓝 0)) (k : Tendsto g.1 l (𝓝 0)) (s : F.Semi l (-(F.z * f.1 ^ 2))) : F.co l (g * f) = 0 := by
  have r (g : F.coords) (k : Tendsto g.1 l (𝓝 0)) : F.Semi l (F.z * (g.1 * f.1)) := by
    obtain ⟨R, -, d⟩ := g.2.two
    refine semi_of_mul (R / 2 + 2) fun δ p => ?_
    have q : 0 ≤ (2 * δ)⁻¹ := by positivity
    have a := (semi_sq (l := l) (f := δ • g + f) (by simpa using! (k.const_mul δ).add h)).smul q δ p
    have b : F.Above l (|δ / 2| * R) (-((δ / 2) • (F.z * g.1 ^ 2))) := ⟨_, univ_mem, on_of_mem (d.smul _).2⟩
    refine ((a.add b).add (s.smul q δ p)).congr (.of_forall fun x => ?_) (by rw [abs_of_pos (half_pos p)]; linarith)
    simp; field_simp; ring
  exact Flat.cls ⟨r g k, by simpa using r (-g) (by simpa using! k.neg)⟩ (g * f).2.one

theorem tendsto_sq {T : Sheaves P} (h : ThickAlong F.z T) {D : ℕ → P → ℝ} {R Z b χ M} (d : ∀ k, T.Dom R (D k)) (p : ∀ k, 0 ≤ D k)
    (le : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, D k ≤ δ • F.z) (t : T.IsTest (T.LiesOn Z) b χ) (m : T.LiesOn Z M) (z : T.LiesOn F.z M) :
    Tendsto (fun k => T.op (X (D k) ^ 2) χ M) atTop (𝓝 0) := by
  have q := thick_liesOn (T := T) Z
  have mass : Tendsto (fun k => T.mass (T.cone (D k) M)) atTop (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    let ⟨δ, a, r⟩ := h M z R ε e
    (le δ a).mono fun k l => by simpa [abs_of_nonneg (T.mass_nonneg _)] using r _ (d k) (p k) l
  refine squeeze_zero_norm (fun k => ?_) (mul_zero (_ : ℝ) ▸ mass.const_mul (T.price (R ⊔ 1) * T.price (R ⊔ 1) * b))
  have n := normLE_todd_log le_sup_right ((d k).mono (le_sup_left (b := 1)))
  have e : T.Eff (D k) := ⟨(d k).div, p k⟩
  have s := n.1.mul n.2 q t
  convert! s.le (q.cone e m) using 2
  rw [← q.act_cone s.1 e m, sq, map_mul, op_X]
  nth_rw 1 [log]
  simp only [map_mul, Module.End.mul_apply]

theorem bound_sq (f : F.coords) : F.Bound .univ (3 * X (F.z * (f ^ 2).1) ^ 2 - 4 * X (F.z * f.1) * X (F.z * (f ^ 3).1)) 0 := by
  set N : Poly P := 3 * X (F.z * (f ^ 2).1) ^ 2 - 4 * X (F.z * f.1) * X (F.z * (f ^ 3).1)
  let δ (k : ℕ) : ℝ := 1 / (k + 1)
  have pos (k) : 0 < δ k := Nat.one_div_pos_of_nat
  have one (k) : δ k ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have lim : Tendsto (δ · ^ 2) atTop (𝓝 0) := by simpa [δ] using! (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto δ _ _).pow 2
  clear_value δ
  have tw (a k) : Twice (fun x => δ k ^ 2 * (1 + (x / δ k + a).sin)) (fun x => δ k * (x / δ k + a).cos) fun x => -(x / δ k + a).sin := by
    have d (x) := ((hasDerivAt_id' x).div_const (δ k)).add_const a
    have := (pos k).ne'
    exact ⟨fun x => (((d x).sin.const_add 1).const_mul _).congr_deriv (by field_simp),
      fun x => ((d x).cos.const_mul _).congr_deriv (by field_simp), by fun_prop⟩
  let g (a k) : F.coords := ⟨_, Coord.comp f.2 (tw a k)⟩
  have null (k) : F.Bound .univ (N - (12 : ℝ) • (X (F.z * (g 0 k).1) ^ 2 + X (F.z * (g (.pi / 2) k).1) ^ 2 - δ k ^ 2 • X (F.z * f.1) ^ 2)) 0 := by
    have m (f : F.coords) := X_mem f.2.one
    refine bound_of_local (sub_mem (sub_mem (mul_mem (ofNat_mem ..) (pow_mem (m _) _)) (mul_mem (mul_mem (ofNat_mem ..) (m _)) (m _)))
      (F.polys.smul_mem (sub_mem (add_mem (pow_mem (m _) _) (pow_mem (m _) _)) (F.polys.smul_mem (pow_mem (m _) _) _)) _)) fun Z U => ?_
    obtain ⟨t, h⟩ := exists_tendsto (Z := Z) f.2 U
    simp only [N, map_sub, map_mul, map_pow, map_add, map_smul, map_ofNat, co_apply]
    rw [co_comp (g := f ^ 2) h (twice_id.mul twice_id) fun _ => sq _, co_comp (g := f ^ 3) h ((twice_id.mul twice_id).mul twice_id) fun _ => pow_three' _,
      co_comp (g := g 0 k) h (tw 0 k) fun _ => rfl, co_comp (g := g _ k) h (tw (.pi / 2) k) fun _ => rfl]
    generalize F.co _ f = a, F.co _ ((f - t • 1) ^ 2) = q
    have e (n : ℕ) [n.AtLeastTwo] (x : F.Local (F.near Z U)) : OfNat.ofNat n * x = (OfNat.ofNat n : ℝ) • x := by rw [Algebra.smul_def, map_ofNat]
    simp only [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, add_zero, sq (M := F.Local _), mul_add (R := F.Local _), add_mul (R := F.Local _),
      smul_mul_assoc, mul_smul_comm, mul_comm q a]
    have := Real.sin_sq_add_cos_sq (t / δ k)
    match_scalars <;> grind
  obtain ⟨B, -, K, -, dom⟩ := Coord.exists_dom f.2
  have range (x : ℝ) : 0 ≤ 1 + x.sin ∧ 1 + x.sin ≤ 2 := by constructor <;> linarith [x.neg_one_le_sin, x.sin_le_one]
  have dom (a k) : F.Dom (K * 2) (F.z * (g a k).1) := dom (tw a k) 2 zero_le_two fun x _ => by
    simp only [max_le_iff, abs_mul, abs_neg, abs_pow, abs_of_pos (pos k), abs_of_nonneg (range _).1]
    exact ⟨(mul_le_of_le_one_left (range _).1 (pow_le_one₀ (pos k).le (one k))).trans (range _).2,
      (mul_le_one₀ (one k) (abs_nonneg _) (Real.abs_cos_le_one _)).trans one_le_two, (Real.abs_sin_le_one _).trans one_le_two⟩
  have ev (a) := F.rich (eventually_countable_forall.2 fun k => Space.Dominates.eventually ((dom a k).mono (le_abs_self _)))
  refine ⟨le_rfl, fun D d le => ?_⟩
  filter_upwards [F.fits, ev 0, ev (.pi / 2), eventually_countable_forall.2 fun k => (null k).2 D d le] with T fit e₁ e₂ null b χ t
  refine ⟨(thick_liesOn D).additive_op t.1 N, by simp, fun {M} m => ?_⟩
  have s {a} (e : ∀ k (R : ℝ), R • T.H - |K * 2| • F.H ∈ T.Nef → T.Dom R (F.z * (g a k).1)) :=
    tendsto_sq fit.thick (fun k => e k (|K * 2| * F.R) (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (abs_nonneg _) fit.nef))
      (fun k p => mul_nonneg (F.nonneg p) (mul_nonneg (sq_nonneg _) (range _).1)) (fun ε e => (lim.eventually_le_const (half_pos e)).mono fun k h p =>
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul h (range _).2 (range _).1 (half_pos e).le).trans (by linarith)) (F.nonneg p)))
      t m (m.mono fun p m => (le p m).1)
  have := (((s e₁).add (s e₂)).sub (lim.mul_const (T.op (X (F.z * f.1) ^ 2) χ M))).const_mul 12
  have e := tendsto_nhds_unique (tendsto_const_nhds (x := T.op N χ M)) (this.congr fun k => by
    have := (null k b χ t).le m
    simp only [map_sub, map_smul, map_add, zero_mul, abs_nonpos_iff] at this
    exact (sub_eq_zero.1 this).symm)
  simp [e]

theorem co_sq (h : Tendsto f.1 l (𝓝 0)) : F.co l (f * f) ^ 2 = 0 := by
  have m (f : F.coords) := X_mem f.2.one
  have e := norm_le_zero_iff.1 (norm_cls_le (l := l) (sub_mem (mul_mem (ofNat_mem ..) (pow_mem (m _) _))
    (mul_mem (mul_mem (ofNat_mem ..) (m _)) (m _))) univ_mem (bound_sq f))
  have c : F.co l (f ^ 3) = 0 := by simpa using co_comp (g := f ^ 3) h ((twice_id.mul twice_id).mul twice_id) fun _ => pow_three' _
  simp only [map_sub, map_mul, map_pow, map_ofNat, co_apply, c, mul_zero, sub_zero] at e
  exact smul_right_injective _ (three_ne_zero (α := ℝ)) (by simpa only [Algebra.smul_def, map_ofNat, mul_zero, sq f] using e)

theorem co_mixed (h : Tendsto f.1 l (𝓝 0)) (k : Tendsto g.1 l (𝓝 0)) : F.co l (g * f) * F.co l (f * f) = 0 := by
  have r (n : ℤ) : (F.co l (f * f) + 2 * n * F.co l (g * f) + n ^ 2 * F.co l (g * g)) ^ 2 = 0 := by
    have := co_sq (l := l) (f := f + n • g) (by simpa using! h.add (k.const_mul (n : ℝ)))
    rw [show (f + n • g) * (f + n • g) = f * f + (2 * n) • (g * f) + n ^ 2 • (g * g) by simp only [zsmul_eq_mul]; push_cast; ring] at this
    simp only [map_add, map_zsmul] at this
    simpa using this
  refine smul_right_injective _ (r := (48 : ℝ)) (by simp) ?_
  simp only [Algebra.smul_def, map_ofNat]
  linear_combination (norm := (push_cast; ring)) 8 * (r 1 - r (-1)) - (r 2 - r (-2))

end FormsAsCovers.Infinity.Norm.Setup
