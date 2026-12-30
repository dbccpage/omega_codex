import Gln.GaussianModel.Arakelov.Hodge.Comparison
import Gln.GaussianModel.Arakelov.Hodge.ChernForms.Main
import Gln.GaussianModel.Varieties.PointCounts.Main
import Gln.GaussianModel.QuaternionForms.LocalFactors.UnitaryDecomposition

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil ComplexConjugate Super Arakelov.Statement Setting Ground Function
open Complex (I)

theorem character_eq (χ : ℂˣ →* ℂ) (c : Continuous χ) (inj : Injective χ) (norm : ∀ z, ‖χ z‖ = ‖z.1‖) (bar : ∀ z, χ (star z) = conj (χ z)) :
    (∀ z, χ z = z) ∨ ∀ z, χ z = conj z.1 := by
  obtain ⟨m, e⟩ := QuaternionForms.Factors.circle_char ((χ.comp Circle.toUnits).codRestrict (Submonoid.unitSphere ℂ) fun z => by simp [Submonoid.unitSphere, norm])
    ((c.comp (Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val)).subtype_mk _)
  replace e (z : Circle) : χ z.toUnits = (z ^ m : Circle) := congrArg Subtype.val (e z)
  have root {t : ℝ} (h : Circle.exp (m * t) = 1) : Circle.exp t = 1 :=
    Circle.ext congr($(inj (a₁ := (Circle.exp t).toUnits) (a₂ := 1) (by rw [e, ← Circle.exp_intCast_mul, h]; simp)).1)
  have nz : (m : ℝ) ≠ 0 := fun z => Circle.exp_pi_ne_one (root (by simp [z]))
  obtain ⟨n, k⟩ := Circle.exp_eq_one.1 (root (t := 2 * Real.pi / m) (by rw [mul_div_cancel₀ _ nz]; simp))
  have polar (z : ℂˣ) : ∃ (r : ℝ) (u : Circle), z.1 = r * u ∧ χ z = r * (u ^ m : Circle) := by
    refine ⟨_, .exp _, z.1.norm_mul_exp_arg_mul_I.symm, ?_⟩
    let w : ℂˣ := .mk0 √‖z.1‖ (by simp)
    refine (congrArg χ (show z = w * star w * (Circle.exp z.1.arg).toUnits by ext; simp [w, ← Complex.ofReal_mul])).trans ?_
    rw [map_mul, map_mul, bar, Complex.mul_conj', norm, e]; simp [w, ← Complex.ofReal_pow]
  refine (Int.eq_one_or_neg_one_of_mul_eq_one (u := m) (v := n) (by field_simp at k; exact_mod_cast k.symm)).imp ?_ ?_ <;> rintro rfl z <;> obtain ⟨r, u, a, b⟩ := polar z
  · simp [a, b]
  · simp [a, b, Complex.inv_eq_conj]

variable [Ground] {v : L.Place} {h : ℂˣ →ₜ* Z} {j : Z}

theorem mem_deg {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z) {X n z} {x : T.H X} {c : ℂ} (l : 1 < modulus z) (e : T.act z x = c • x) (k : ‖c‖ ^ 2 = modulus z ^ n) : x ∈ T.deg X n := by
  classical
  refine DirectSum.sum_support_decompose (T.deg X) x ▸ sum_mem fun m s => ?_
  have := (⟨(T.act z).toRingHom, T.act_mem X _ z _⟩ : T.deg X →+*ᵍ T.deg X).map_directSumDecompose (x := x) (i := m)
  replace : T.act z (DirectSum.decompose (T.deg X) x m).1 = c • (DirectSum.decompose (T.deg X) x m).1 :=
    this.trans (congrArg (fun x => (DirectSum.decompose (T.deg X) x m).1) e |>.trans (by rw [DirectSum.decompose_smul]; rfl))
  obtain ⟨_, f, u⟩ := T.unitary X m
  specialize u z _ (DirectSum.decompose (T.deg X) x m).2
  rw [this, map_smul, norm_smul, mul_pow, k] at u
  exact (pow_right_strictMono₀ l).injective (mul_right_cancel₀ (by simpa using s) u) ▸ SetLike.coe_mem _

theorem act_mul {W : Obj} (a b : Z) (x : (super germs).H W) : acts.act a (acts.act b x) = acts.act (a * b) x := by rw [map_mul]; rfl

theorem act_ne {W : Obj} (z : Z) {x : (super germs).H W} (n : x ≠ 0) : acts.act z x ≠ 0 := fun e => n (by simpa [act_mul] using congrArg (acts.act z⁻¹) e)

variable [Algebra Qbar ℂ] {C : Currents germs} [C.Supports] (s : Classes C) (w : IsWeil v h j)
  (circle : ∀ z, ∀ t : ℚ, modulus (h z) = t → C.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id) (turn : C.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => flip a)

include w in
theorem modulus_turn : modulus j = 1 := (pow_eq_one_iff_of_nonneg (acts.symm j).pos.le two_ne_zero).1 (by rw [sq, ← map_mul, w.sq, w.modulus_eq]; simp)

include w circle in
theorem exists_character (z) : ∃ c : ℂ, ‖c‖ = ‖z.1‖ ∧ ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a → acts.act (h z) (s.on W p q a) = (c ^ p * conj c ^ q) • s.on W p q a := by
  have nz : (‖z.1‖ : ℂ) ≠ 0 := by simp
  obtain ⟨u, n, e⟩ := s.exists_circle acts (z := h z) nz fun W _ p a k => ext_dual fun x => by
    let f (t : ℝ) : ℂˣ := .mk0 (Real.exp t * z) (by simp)
    have c : Continuous f := Units.isEmbedding_val₀.continuous_iff.2 (show Continuous fun t : ℝ => Real.exp t * z.1 by fun_prop)
    rw [show z = f 0 by simp [f], mul_smul_comm, map_smul]
    refine congrFun (Continuous.ext_on (s := {t | ∃ q : ℚ, modulus (h (f t)) = q}) (g := fun t => (‖(f t).1‖ : ℂ) ^ (p + p) • (x * C.cls W a).chi)
      (dense_of_exists_between fun a b l => ?_) ((acts.continuous (C.cls W a) (H.chi ∘ₗ .mulLeft ℂ x)).comp (h.continuous.comp c)) (by fun_prop) fun t ⟨q, e⟩ => ?_) 0
    · simp only [w.modulus_eq]
      obtain ⟨q, m⟩ := exists_rat_btwn (show ‖(f a).1‖ ^ 2 < ‖(f b).1‖ ^ 2 by simp only [f, Units.val_mk0, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]; gcongr; simp)
      exact (intermediate_value_Ioo (f := fun t => ‖(f t).1‖ ^ 2) l.le (by fun_prop) m).imp fun t h => ⟨⟨q, h.2⟩, h.1⟩
    · have := Classes.act_cls acts (C := C) (z := h (f t)) (u := modulus (h (f t))) (ψ := fun _ => id) (by convert! circle _ q e) k
      change (x * acts.act (h (f t)) _).chi = _
      rw [this, w.modulus_eq]; simp [← two_mul, pow_mul]
  obtain ⟨X, g, c, t, ne : s.on _ 1 0 g ≠ 0, -⟩ := s.exists_odd
  obtain ⟨κ, nk, bar⟩ := s.exists_conj
  have k : Pure 1 0 g := ⟨c, t⟩
  have := acts.act_conj (h z) (s.on _ 0 1 g.bar)
  rw [e k.bar, map_smul, map_smulₛₗ, bar k, map_smul, e k, smul_comm] at this
  replace : conj u = u⁻¹ := inv_eq_iff_eq_inv.1 (by simpa using (smul_left_injective ℂ (smul_ne_zero (zpow_ne_zero _ nk) ne) this).symm)
  refine ⟨‖z.1‖ * u, by simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 (by simpa [sq, n] using congr(‖u * $this‖)), fun k => (e k).trans ?_⟩
  congr 1; simp [this, zpow_sub₀ n]; ring

include w turn in
theorem exists_rescale : ∃ u ≠ (0 : ℂ), ∀ {W : Obj} [W.HasMovingFactors] {p q a}, Pure p q a →
    acts.act j (u ^ (p - q : ℤ) • s.on W p q a) = I ^ (p + q) • u ^ (q - p : ℤ) • s.on W q p (flip a) ∧
      (Even (p + q) → (u ^ (p - q : ℤ) • s.on W p q a).par.conj = I ^ (p - q : ℤ) • u ^ (q - p : ℤ) • s.on W q p a.bar) := by
  obtain ⟨X, g, c, t, ne : s.on _ 1 0 g ≠ 0, -⟩ := s.exists_odd
  obtain ⟨κ, nk, bar⟩ := s.exists_conj
  obtain ⟨u, n, e⟩ := s.exists_flip acts (z := j) (by convert! turn; exact modulus_turn w)
  replace e {W : Obj} [W.HasMovingFactors] {p q} {a : Form W.S} (k : Pure p q a) := (eq_inv_smul_iff₀ (zpow_ne_zero _ n)).2 (e k)
  have k : Pure 1 0 g := ⟨c, t⟩
  have key := acts.act_conj j (s.on _ 0 1 g.bar)
  rw [bar k, map_smul, e k, e k.bar, map_smul H.par, map_smul H.par, map_smulₛₗ H.conj, map_smulₛₗ H.conj, show flip g.bar = (flip g).bar from (IsMap.bar_pull _).symm, bar k.flip] at key
  simp only [smul_smul] at key
  replace key := smul_left_injective ℂ (right_ne_zero_of_smul (right_ne_zero_of_smul (e k ▸ act_ne j ne))) key
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_eq_mul_self u
  replace n := left_ne_zero_of_mul n
  have : conj u ≠ 0 := by simpa
  replace key : (conj u * u / κ) ^ 2 = I ^ 2 := by simp at key ⊢; field_simp at key ⊢; linear_combination key
  refine ⟨u, n, fun {W _ p q a} k => ⟨?_, fun even => ?_⟩⟩
  · rw [map_smul, e k, ← neg_sub (p : ℤ), zpow_neg, mul_zpow]; match_scalars; field_simp
  have := bar k.bar
  rw [Form.bar_bar] at this
  obtain ⟨m, e⟩ : (2 : ℤ) ∣ p - q := by obtain ⟨_, _⟩ := even; omega
  rw [map_smul, map_smulₛₗ, this, show I ^ (p - q : ℤ) = (conj u * u / κ) ^ (p - q : ℤ) by rw [e, zpow_mul, zpow_mul]; exact congrArg (· ^ m) key.symm,
    ← neg_sub (p : ℤ), zpow_neg, zpow_neg, map_zpow₀, div_zpow, mul_zpow]
  match_scalars; field_simp

set_option maxHeartbeats 800000 in
include w circle turn in
theorem exists_comparison (faithful : ∃ X, Injective fun z => acts.theorem1.act (X := X) (h z)) : letI T := acts.theorem1
    ∃ c : Comparison T, ∀ X n p q (α : DiffForm X n), IsPure p q α →
      (∀ z : ℂˣ, T.act (h z) (c.cls α) = (z ^ p * conj (z : ℂ) ^ q) • c.cls α) ∧ ∀ β : DiffForm X n,
        ((∀ x v, β x v = α (star x) (star v)) → T.act j (c.cls α) = I ^ n • c.cls β) ∧
        ((∀ x v, β x v = conj (α x v)) → Even n → T.conj (c.cls α) = I ^ (p - q : ℤ) • c.cls β) := by
  have s := Classical.arbitrary (Classes C)
  choose χ norm act using exists_character s w circle
  obtain ⟨u, nu, rules⟩ := exists_rescale s w turn
  choose Φ exact val using fun X => s.exists_sum (obj X) u
  have neutral {X p} {a : Form (obj X).S} (k : Pure p p a) : Φ X a = C.cls (obj X) a := by rw [val X k, sub_self, zpow_zero, one_smul, s.on_self k]
  have eigen (z) {X p q} {a : Form (obj X).S} (k : Pure p q a) : acts.act (h z) (Φ X a) = (χ z ^ p * conj (χ z) ^ q) • Φ X a := by rw [val X k, map_smul, act z k, smul_comm]
  replace rules {X p q} {a : Form (obj X).S} (k : Pure p q a) : acts.act j (Φ X a) = I ^ (p + q) • Φ X (flip a) ∧ (Even (p + q) → (Φ X a).par.conj = I ^ (p - q : ℤ) • Φ X a.bar) := by
    rw [val X k, val X k.flip, val X k.bar]; exact rules k
  have real : Realises acts.theorem1 Φ :=
    { mem k := mem_deg _ (z := h (.mk0 2 two_ne_zero)) (by norm_num [w.modulus_eq]) (eigen _ k) (by simp [w.modulus_eq, norm, ← pow_add, pow_right_comm _ 2])
      span X := top_unique ((s.span X).ge.trans (Submodule.span_le.2 fun _ ⟨a, p, q, k, e⟩ =>
        (Submodule.smul_mem_iff _ (zpow_ne_zero (p - q) nu)).1 (Submodule.subset_span ⟨a, p, q, k, e ▸ val X k⟩)))
      exact := exact _
      mul {X p q p' q' a b} k l := by
        refine (val X ⟨mul_mem k.1 l.1, type_mul k.2 l.2⟩).trans (.trans ?_ (congrArg₂ (· * ·) (val X k) (val X l)).symm)
        rw [Classes.on, show ((p + p' : ℕ) - (q + q' : ℕ) : ℤ) = p - q + (p' - q') by omega, s.mul (W := obj X) (mem_cycles k.1 k.2) (mem_cycles l.1 l.2), zpow_add₀ nu, ← smul_mul_smul_comm]; rfl
      pull {X Y p q a g} c k := by
        refine (val X (p := p) (q := q) ⟨c.induced.closed k.1, mem_type.2 fun z => by rw [c.scale_pull, mem_type.1 k.2, map_smul]⟩).trans (.trans ?_ (congrArg (Weil.pull germs g) (val Y k)).symm)
        rw [map_smul, Classes.on, s.morphism c (mem_cycles k.1 k.2)]; rfl
      fubini X := (neutral (pure_fubini (S := X.blocks) ())).trans C.cls_fubini }
  have point {X} (x) {α : DiffForm X 0} {a : Form (obj X).S} (r : Agrees α a) (k : Pure 0 0 a) := (neutral k).symm ▸ C.point x r (recast (mem_cycles k.1 k.2))
  obtain ⟨X, g, c, t, ne : s.on _ 1 0 g ≠ 0, -⟩ := s.exists_odd
  have k : Pure 1 0 g := ⟨c, t⟩
  have odd (z) : acts.act (h z) (s.on _ 1 0 g) = χ z • s.on _ 1 0 g := by simpa using act z k
  have comm {W} (z) (x : (super germs).H W) : acts.act (h z) (acts.act j x) = acts.act j (acts.act (h (star z)) x) := by rw [act_mul, act_mul, w.comm, star_star]
  obtain e | e := character_eq ⟨⟨χ, smul_left_injective ℂ ne (by simp [← odd])⟩, fun a b => smul_left_injective ℂ ne (by
      beta_reduce; rw [← odd, map_mul h, ← act_mul, odd, map_smul, odd, smul_smul, mul_comm])⟩
    ((exists_chi_ne ne).elim fun y n => (((acts.continuous (s.on _ 1 0 g) (H.chi ∘ₗ .mulLeft ℂ y)).comp h.continuous).div_const (y * s.on _ 1 0 g).chi).congr fun z => by
      change (y * acts.act (h z) _).chi / _ = χ z; rw [odd, mul_smul_comm, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ n])
    (fun a b (e : χ a = χ b) => faithful.elim fun X i => i (AlgHom.toLinearMap_injective (LinearMap.ext_on (s.span X) fun _ ⟨_, _, _, k, r⟩ => r ▸ (act a k).trans (e ▸ (act b k).symm))))
    norm fun z => smul_left_injective ℂ (act_ne j (smul_ne_zero (zpow_ne_zero ((1 : ℕ) - (0 : ℕ)) nu) ne)) (by
      beta_reduce; rw [← val X k]
      have := comm z (Φ X g)
      rw [eigen _ k, map_smul] at this
      conv_lhs at this => rw [(rules k).1, map_smul, eigen _ k.flip, smul_comm, ← (rules k).1]
      simpa using this.symm)
  all_goals replace e (z) : χ z = _ := e z
  · refine (real.exists_comparison (algebraMap ..) point).imp fun c cls X n p q α k => ?_
    obtain ⟨_, r⟩ := exists_same k.2.1
    obtain rfl := k.1
    rw [cls r.agrees]
    exact ⟨fun z => e z ▸ eigen z (r.pure k), fun β => ⟨fun f => cls (r.agrees.flip f) ▸ (rules (r.pure k)).1, fun f => cls (r.agrees.bar f) ▸ (rules (r.pure k)).2⟩⟩
  refine ((real.act (modulus_turn w)).exists_comparison ((starRingEnd ℂ).comp (algebraMap ..)) fun {X} x α a r k => ?_).imp fun c cls X n p q α k => ?_
  · have l := Pure.flip (V := obj X) k
    refine .trans ?_ (point x (r.flip (β := fun x => α (star x)) fun _ _ => congrArg _ (Subsingleton.elim ..)) l)
    exact congrArg (fun y => _ * H.chi (_ * y)) ((rules k).1.trans (one_smul ..))
  obtain ⟨_, r⟩ := exists_same k.2.1
  obtain rfl := k.1
  rw [cls r.agrees]
  refine ⟨fun z => (comm z _).trans ?_, fun β => ⟨fun f => cls (r.agrees.flip f) ▸ (congrArg (acts.act j) (rules (r.pure k)).1).trans (map_smul ..),
    fun f even => cls (r.agrees.bar f) ▸ (acts.act_conj j _).symm.trans ((congrArg (acts.act j) ((rules (r.pure k)).2 even)).trans (map_smul ..))⟩⟩
  refine (congrArg (acts.act j) (eigen _ (r.pure k))).trans ?_
  rw [map_smul, e, Units.coe_star, RCLike.star_def, Complex.conj_conj]; rfl

end Arakelov.Hodge
