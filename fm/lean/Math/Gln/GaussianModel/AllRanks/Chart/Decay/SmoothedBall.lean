import Gln.GaussianModel.AllRanks.Chart.Decay.DistantAtoms
import Gln.GaussianModel.AllRanks.Chart.TestFunctions
import Gln.GaussianModel.AllRanks.Chain.Blocks.Graph

noncomputable section

namespace Grand.Tube

open MeasureTheory Real AtomicBall 𝔸
open Matrix hiding vec
open Limit (big big_pos one_le_big exists_le_big_pow)
open HodgeSignConclusion (bellMass bellMass_nonneg)
open BallForms (gauss)
open scoped FourierTransform SchwartzMap

variable {n j M : ℕ} [NeZero M] {N : Window} {c : Chain n} {R a : ℝ}

theorem psi_cell {ξ u : Fin n → 𝔸} {A B : Fin n → ℤ} (a : (Window.sym M).InCell (finite ξ) fun i => A i) (b : (Window.sym M).InCell (finite u) fun i => B i) :
    psi (ξ ⬝ᵥ u) = 𝐞 (real ξ ⬝ᵥ real u - pt A ⬝ᵥ pt B / M ^ 2) := by
  have k := Window.inCell_int (N := .sym M) (n := n)
  rw [Test.psi_congr (x := u) (y := vec (real u) (ratToFinite fun i => (M : ℚ)⁻¹ * B i)) (NeZero.ne M) rfl (b.sub_mem (k B)) a.mem, dotProduct_comm,
    Test.psi_congr (x := ξ) (y := vec (real ξ) (ratToFinite fun i => (M : ℚ)⁻¹ * A i)) (NeZero.ne M) rfl (a.sub_mem (k A)) (k B).mem, psi_eq (q := ∑ i, (M : ℚ)⁻¹ * B i * ((M : ℚ)⁻¹ * A i))]
  · simp only [dotProduct, Prod.fst_sum, Finset.sum_div, Rat.cast_sum]
    congr 3 <;> ext i <;> simp <;> ring
  · simp [dotProduct, Prod.snd_sum]

omit [NeZero M] in
theorem sq_eq_zero : (M : ZMod (M ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]

theorem cast_mulVec (K : Matrix (Fin n) (Fin j) ℤ) (t : Fin j → ℤ) {L : ℕ} : K.map Int.cast *ᵥ (fun i => (t i : ZMod L)) = fun i => ((K *ᵥ t) i : ZMod L) := by
  ext; simp [mulVec, dotProduct]

theorem spaced_move {B : AtomicBall n N} (s : B.Spaced R) (r : 0 ≤ R) (h : 0 ≤ a) : (B.move a).Spaced (exp (2 * a) * R) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine AtomicBall.Embeds.spaced ⟨j, j, _, f, (move_ball f a).symm, rfl, 1, by simp, fun t => ?_⟩ r s
  simpa [BallForms.Q, FramedBall.move, BallForms.flow, exp_neg] using le_form_flow f.g f.q f.q'_nonneg (one_le_exp (x := 2 * a) (by linarith)) t

theorem exists_pow_mul_exp_decay_le (A : ℝ) (C : ℕ) : ∃ D : ℕ, ∀ {R a T : ℝ}, 0 ≤ a → 1 ≤ T →
    A * big (exp (2 * a) * R) ^ C * exp (-π * (exp (2 * a) * T) / 4) ≤ big R ^ D * exp (-T / 4) * exp (-a) := by
  obtain ⟨D, hD⟩ := exists_le_big_pow (|A| * exp ((2 * C + 1) ^ 2))
  refine ⟨D + C, fun {R a T} h o => ?_⟩
  have s := one_le_exp (x := 2 * a) (by linarith)
  have b : big (exp (2 * a) * R) ≤ exp (2 * a) * big R :=
    max_le (by nlinarith [Limit.two_le_big R]) (by rw [abs_mul, abs_exp]; gcongr; exact Limit.abs_le_big R)
  have p := big_pos R
  have q := big_pos (exp (2 * a) * R)
  calc _ ≤ |A| * (exp (2 * a) * big R) ^ C * exp (-π * (exp (2 * a) * T) / 4) := by gcongr; exact le_abs_self A
    _ = |A| * big R ^ C * exp (C * (2 * a) + -π * (exp (2 * a) * T) / 4) := by rw [exp_add, exp_nat_mul]; ring
    _ ≤ |A| * big R ^ C * exp ((2 * C + 1) ^ 2 + -T / 4 + -a) := by
      gcongr _ * exp ?_
      nlinarith [quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * a), sq_nonneg (2 * C + 1 - a / 2), mul_le_mul_of_nonneg_left o (exp_pos (2 * a)).le,
        mul_le_mul_of_nonneg_right s (zero_le_one.trans o), mul_le_mul_of_nonneg_right pi_gt_three.le (by positivity : 0 ≤ exp (2 * a) * T)]
    _ ≤ _ := by grw [pow_add, ← hD R]; simp only [exp_add]; apply le_of_eq; ring

theorem support_mirror_mirror {θ : Test (Fin n) ℝ} {ξ} (h : θ.mirror.mirror ξ ≠ 0) : θ ξ ≠ 0 ∨ θ (-ξ) ≠ 0 := by
  contrapose! h; simp [Test.mirror_mirror, h]

variable (n) in
theorem exists_wide_le : ∃ l C : ℕ, ∀ {N} {R T a : ℝ} {B : AtomicBall n N} {θ : Test (Fin n) ℝ}, B.Spaced R → N.size ≤ R → 1 ≤ T → 0 ≤ a →
    (∀ ξ, θ ξ ≠ 0 → T ≤ quad B.q' (real ξ)) → |(B.move a).mass θ.mirror| ≤ big R ^ C * exp (-T / 4) * exp (-a) * θ.gauge l := by
  obtain ⟨l₁, A₁, h₁⟩ := exists_blur_le n
  obtain ⟨l₂, A₂, o₂, h₂⟩ := exists_m_le n ((n + 2) * 2)
  obtain ⟨l, A, o, h⟩ := Test.gauge_mirror_le (Fin n) (l₁ + l₂)
  obtain ⟨C, hC⟩ := exists_sum_le n
  obtain ⟨D, hD⟩ := exists_pow_mul_exp_decay_le (max A₁ A₂ * A) C
  refine ⟨l, D, fun {N R T a B θ} s e t p k => ?_⟩
  have r := N.size.cast_nonneg.trans e
  have g := θ.gauge_nonneg l
  have y := big_pos (exp (2 * a) * R)
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  replace s := spaced_move s r p
  rw [move_ball] at s ⊢
  rw [mass_ball]
  refine (hC (K := max A₁ A₂ * (A * θ.gauge l) * exp (-π * (exp (2 * a) * T) / 4)) s
    (e.trans (le_mul_of_one_le_left r (one_le_exp (by linarith)))) fun u => ?_).2.trans (by grw [← hD p t]; apply le_of_eq; ring)
  have v := h₂ (f.move a).toBallForms ((f.move a).coord u) fun x => θ.mirror.le_seminorm l₂ (N.point (x, ((f.move a).addr u).2))
  have w := h₁ θ.mirror.toComplex _ (exp (2 * a) * T) (f.move a).q'_nonneg (fun ξ z => by
    rw [Test.transform_of_even θ.mirror_neg, Test.toComplex_apply, Complex.ofReal_ne_zero] at z
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (quad_smul ..).symm
    rcases support_mirror_mirror z with z | z <;> simpa [quad, mulVec_neg] using k _ z) ((f.move a).pos ((f.move a).coord u)) (N.lift ((f.move a).addr u).2)
  simp only [Test.toComplex_apply, integral_complex_ofReal, Complex.norm_real] at w
  have w' : |(f.move a).m ((f.move a).coord u) fun x => θ.mirror (N.point (x, ((f.move a).addr u).2))| ≤
      max A₁ A₂ * exp (-π * (exp (2 * a) * T) / 4) ^ 2 * (A * θ.gauge l) := by
    rw [BallForms.m, abs_mul, abs_exp]
    refine (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (quad_nonneg (f.move a).q_nonneg _)))).trans (w.trans ?_)
    have := θ.mirror.toComplex.gauge_nonneg l₁
    rw [sq, ← exp_add]; gcongr ?_ * exp ?_ * ?_
    exacts [le_max_left .., by linarith [(by positivity : 0 ≤ π * (exp (2 * a) * T))], (Test.gauge_toComplex_le ..).trans ((Test.gauge_mono _ (by omega)).trans (h θ))]
  have := θ.mirror.seminorm_nonneg l₂
  grw [bellMass_le_one, Test.seminorm_le_gauge, Test.gauge_mono _ (l₂.le_add_left l₁), h, le_max_right A₁ A₂] at v
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_eq_of_le (by rw [pow_mul]; ring) ((mul_le_mul v w' (abs_nonneg _) (by positivity)).trans_eq (by ring)))

theorem m_flow_bell (F : BallForms n j) (t a) :
    (F.flow a).m t (fun u => exp (-π * ‖u‖ ^ 2 / exp (2 * a))) = exp (-π * quad F.Q t / exp (2 * a)) * bellMass F.q' := by
  change exp (-π * quad (exp (-2 * a) • F.q) t) * ∫ v, exp (-π * ‖.toLp 2 (F.g *ᵥ t) + v‖ ^ 2 / exp (2 * a)) ∂gauss (exp (2 * a) • F.q') = _
  rw [neg_mul 2, exp_neg, show exp (2 * a) = exp a ^ 2 by rw [← exp_nat_mul]; rfl, quad_smul]
  have p := exp_pos a
  generalize exp a = σ at p
  obtain ⟨ξ, a, b⟩ := exists_quad_form F.g F.q F.q'_nonneg t
  have e := Entry.integral_gauss_add F.q'_nonneg (f := fun v => exp (-π * ‖.toLp 2 ξ + σ • v‖ ^ 2 / σ ^ 2)) (by fun_prop) (σ⁻¹ • ξ)
  have s (v : Euc (Fin n)) : .toLp 2 (F.g *ᵥ t) + σ • v = .toLp 2 ξ + σ • (v + .toLp 2 (F.q' *ᵥ (σ⁻¹ • ξ))) := by
    rw [a, mulVec_smul, WithLp.toLp_smul, smul_add, smul_inv_smul₀ p.ne', WithLp.toLp_add]; abel
  rw [Entry.integral_gauss_smul F.q'_nonneg (by fun_prop), BallForms.Q, b]
  simp only [s, e]
  simp only [bellMass, ← integral_const_mul, ← exp_add]
  congr! 3 with v
  simp only [Entry.norm_sq_eq_dot, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_smul,
    smul_eq_mul, quad, dotProduct_comm v.ofLp ξ]
  field_simp; ring

variable (n M) in
theorem exists_bell {s : ℝ} (o : 1 ≤ s) (A : Fin n → ℤ) : ∃ (Γ : Test (Fin n) ℝ) (κ : ℝ), Γ.level ∣ M ∧ κ ∈ Set.Icc 0 1 ∧ (∀ ξ, 0 ≤ Γ ξ) ∧
    (∀ ξ, ((Window.sym M).InCell (finite ξ) fun i => A i) → Γ ξ = exp (-(π * s) * ‖real ξ‖ ^ 2)) ∧ ∀ u (B : Fin n → ℤ),
      Γ.mirror ((Window.sym M).point (u, fun i => B i)) = κ * cos (2 * π * (pt A ⬝ᵥ pt B / M ^ 2)) * exp (-π * ‖u‖ ^ 2 / s) := by
  obtain ⟨G, hG⟩ := Chain.Blocks.exists_gaussian (κ := Fin n) (b := π * s) (by positivity)
  have m := NeZero.ne (M : ℚ)
  have c := Window.inCell_lift (N := .sym M) fun i => (A i : ZMod _)
  refine ⟨Test.cell G ((Window.sym M).lift fun i => A i) M, ((M : ℝ) ^ n)⁻¹ * s⁻¹ ^ (n / 2 : ℝ), Test.level_cell_dvd _ c.mem dvd_rfl,
    ⟨by positivity, (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos M))))).trans
      (rpow_le_one (by positivity) (inv_le_one_of_one_le₀ o) (by positivity))⟩,
    fun ξ => by rw [Test.cell_apply _ _ m, hG]; positivity, fun ξ h => by rw [Test.cell_of_mem _ m h, hG], fun u B => ?_⟩
  have d := Window.inCell_lift (N := .sym M) fun i => (B i : ZMod _)
  have e (y) : (Test.cell G y M).toComplex = Test.cell (G.postcompCLM Complex.ofRealCLM) y M := by
    ext; simp only [Test.toComplex_apply, Test.cell_apply _ _ m]; split_ifs <;> simp
  have f : 𝓕 (G.postcompCLM Complex.ofRealCLM) u = (s⁻¹ ^ (n / 2 : ℝ) * exp (-π * ‖u‖ ^ 2 / s) : ℝ) := by
    have z : (s : ℂ) ≠ 0 := by norm_cast; positivity
    rw [SchwartzMap.fourier_coe, show ⇑(G.postcompCLM Complex.ofRealCLM) = fun v => Complex.exp (-(π * s : ℝ) * ‖v‖ ^ 2) by ext; simp [hG],
      fourier_gaussian_innerProductSpace (by rw [Complex.ofReal_re]; positivity), Complex.ofReal_mul (s⁻¹ ^ _), Complex.ofReal_cpow (by positivity)]
    push_cast; congr 2 <;> first | (simp; done) | field_simp
  rw [Test.mirror_apply, e, Test.cell_eq_translate, Test.transform_translate, Test.transform_cell, Test.modulate_apply, Test.smul_apply,
    Test.cell_of_mem _ (inv_ne_zero m) (by rw [sub_zero]; exact d.mem), neg_dotProduct, AddChar.map_neg_eq_inv, 
    psi_cell (ξ := vec 0 ((Window.sym M).lift fun i => A i)) (u := (Window.sym M).point (u, fun i => B i)) c d,
    ← AddChar.map_neg_eq_inv, Window.point, real_vec, real_vec, f, Complex.real_smul, ← Complex.ofReal_mul, smul_eq_mul, Complex.re_mul_ofReal,
    fourierChar_apply, Complex.exp_ofReal_mul_I_re]
  simp; ring

theorem abs_mass_mirror_le {θ Γ : Test (Fin n) ℝ} (h : ∀ ξ, |θ ξ| ≤ Γ ξ) (t) : |c.mass M t θ.mirror| ≤ c.mass M t Γ.mirror := by
  rw [abs_le, neg_le_iff_add_nonneg, ← sub_nonneg (b := c.mass M t _), ← map_add, ← map_sub]
  constructor <;> refine c.mass_nonneg_of_mirror M t fun ξ => ?_ <;> simp only [map_add, map_sub, Test.add_apply, Test.sub_apply, Test.mirror_mirror] <;>
    linarith [abs_le.1 (h ξ), abs_le.1 (h (-ξ))]

variable (n) in
theorem exists_short_le : ∃ C : ℕ, ∀ {M} [NeZero M] {R T K a t : ℝ} {c : Chain n} {j} {f : FramedBall n (.sym M) j} {θ : Test (Fin n) ℝ} {v y},
    c.ball _ t = f.ball → 0 < c.z → f.tors = ⊥ → f.ball.Spaced R → (Window.sym M).size ≤ R → 1 ≤ T → 0 ≤ a → M ^ 2 * T * quad f.Q (pt v) ≤ 1 →
    y ⬝ᵥ f.cell *ᵥ (fun i => (v i : ZMod _)) ≠ 0 → (∀ ξ, |θ ξ| ≤ K) → (∀ ξ, θ ξ ≠ 0 → 4 * ‖real ξ‖ ^ 2 ≤ T ∧ (Window.sym M).InCell (finite ξ) y) →
    |c.mass M (t + c.z * a) θ.mirror| ≤ big R ^ C * exp (-T / 4) * exp (-a) * K := by
  obtain ⟨C, hC⟩ := exists_sum_le n
  obtain ⟨D, hD⟩ := exists_pow_mul_exp_decay_le (2 ^ n * exp ((n + 2 : ℕ) ^ 2)) (C + (n + 2))
  refine ⟨D, fun {M _ R T K a t c j f θ v y} e z tors s l o p short osc b supp => ?_⟩
  have K0 := (abs_nonneg _).trans (b 0)
  have σ := one_le_exp (x := 2 * a) (by linarith)
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  obtain ⟨A, rfl⟩ : ∃ A : Fin n → ℤ, (fun i => (A i : ZMod _)) = y := ⟨fun i => (y i).cast, funext fun _ => ZMod.intCast_zmod_cast _⟩
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin n) (Fin j) ℤ, f.cell = L.map Int.cast := ⟨f.cell.map ZMod.cast, Matrix.ext fun _ _ => (ZMod.intCast_zmod_cast _).symm⟩
  obtain ⟨Γ, κ, d, κ1, pos, val, dual⟩ := exists_bell n M σ A
  refine (abs_mass_mirror_le (Γ := (K * exp (π * (exp (2 * a) * T) / 4)) • Γ) (fun ξ => ?_) _).trans ?_
  · rcases eq_or_ne (θ ξ) 0 with w | w
    · rw [w, abs_zero]; exact mul_nonneg (by positivity) (pos ξ)
    rw [Test.smul_apply, val ξ (supp ξ w).2, smul_eq_mul, mul_assoc, ← exp_add]
    exact (b ξ).trans (le_mul_of_one_le_right K0 (one_le_exp (by linarith [mul_le_mul_of_nonneg_left (supp ξ w).1 (by positivity : 0 ≤ π * exp (2 * a))])))
  let Q := (M ^ 2 * exp (2 * a))⁻¹ • f.Q
  let x := (M ^ 2 : ℝ)⁻¹ • (pt A ᵥ* ofInt L)
  have hx (m) : x ⬝ᵥ pt m = pt A ⬝ᵥ pt (L *ᵥ m) / M ^ 2 := by rw [smul_dotProduct, ← dotProduct_mulVec, ofInt_mulVec, smul_eq_mul, inv_mul_eq_div]
  have hQ (u : f.Atom) : quad Q (pt u.1) = quad f.Q (f.coord u) / exp (2 * a) := by rw [quad_smul, coord_eq, quad_smul_vec]; field_simp
  have sum (F : (Fin j → ℤ) → ℝ) : ∑' u : f.Atom, F u.1 = ∑' m, F m :=
    Function.Injective.tsum_eq (fun u w h => Prod.ext h (Subtype.ext ((tors.le u.2.2).trans (tors.le w.2.2).symm))) fun m _ => ⟨(m, 0), rfl⟩
  have key : c.mass M (t + c.z * a) Γ.mirror = κ * bellMass f.q' * ∑' m, cos (2 * π * (x ⬝ᵥ pt m)) * exp (-π * quad Q (pt m)) := by
    have d := Γ.level_mirror_dvd.trans d
    rw [c.mass_eq_ball (.sym M) (mem_times_of_pos z ..) (Window.fits_of_level d d), ← move_ball_eq, e, move_ball, mass_ball, ← sum, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    have : ((f.move a).addr u).2 = fun i => ((L *ᵥ u.1) i : ZMod _) := by
      rw [FramedBall.addr_snd, show u.2.1 = 0 from tors.le u.2.2, add_zero, ← cast_mulVec, ← hL]; rfl
    simp only [this, dual, BallForms.m, integral_const_mul, mul_left_comm (exp _)]
    refine (congrArg _ (m_flow_bell f.toBallForms (f.coord u) a)).trans ?_
    rw [hx, hQ u, mul_div_assoc (-π)]; ring
  have th := theta_cos_le (Q := Q) (f.Q_posDef.smul (by positivity)) (x := x) (t := v) (T := exp (2 * a) * T) (fun w => osc (by simp [w, ← Pi.zero_def])) fun k => by
    have : (1 : ℝ) ≤ (pt A ⬝ᵥ pt (L *ᵥ v) + k * M ^ 2) ^ 2 := by
      have : A ⬝ᵥ L *ᵥ v + k * (M ^ 2 : ℕ) ≠ 0 := fun w => osc (by
        rw [hL, cast_mulVec]; simpa [sq_eq_zero, dotProduct] using congrArg (Int.cast : ℤ → ZMod (M ^ 2)) w)
      simp only [dotProduct, pt_apply]; exact_mod_cast sq_pos_of_ne_zero this
    rw [hx, quad_smul, div_add' _ _ _ (by positivity), div_pow]
    grw [← this, ← short]; apply le_of_eq; field_simp
  have r : 1 ≤ R := (Nat.one_le_cast.2 (NeZero.pos (Window.sym M).size)).trans l
  have up : ∑' m, exp (-π * quad Q (pt m)) ≤ big R ^ C * (exp (2 * a) ^ (n + 2) * exp ((n + 2 : ℕ) ^ 2)) := by
    refine sum _ ▸ le_of_abs_le (hC s l fun u => ?_).2
    have q := quad_nonneg f.Q_posDef.posSemidef (f.coord u)
    grw [← HodgeSignConclusion.pow_le_exp (n + 2) (x := √(quad f.Q (f.coord u)) / exp (2 * a)) (by positivity), ← mul_assoc, ← mul_pow, abs_exp, hQ, div_pow, sq_sqrt q, neg_mul]
    gcongr ?_ ^ _ * exp (-?_)
    · rw [mul_add, mul_div_cancel₀ _ (exp_pos _).ne']; linarith
    · exact le_trans (by gcongr; exact le_self_pow₀ σ two_ne_zero) (le_mul_of_one_le_left (by positivity) (by linarith [pi_gt_three]))
  have y := big_pos R
  have y' := big_pos (exp (2 * a) * R)
  have y₁ : big R ≤ big (exp (2 * a) * R) := max_le_max le_rfl (abs_le_abs_of_nonneg (by linarith) (by nlinarith))
  have y₂ : exp (2 * a) ≤ big (exp (2 * a) * R) := le_trans (by nlinarith) (Limit.le_big _)
  have : c.mass M (t + c.z * a) Γ.mirror ≤ 1 * (2 ^ n * exp (-π * (exp (2 * a) * T) / 2) *
      (big (exp (2 * a) * R) ^ C * (big (exp (2 * a) * R) ^ (n + 2) * exp ((n + 2 : ℕ) ^ 2)))) :=
    key ▸ mul_le_mul_of_nonneg ((mul_le_of_le_one_left bellMass_nonneg κ1.2).trans (bellMass_le_one _))
      (th.trans (by grw [up, Fintype.card_fin]; gcongr; exacts [one_le_two, f.rank_le])) (mul_nonneg κ1.1 bellMass_nonneg) (by positivity)
  grw [map_smul, map_smul, smul_eq_mul, this, ← hD p o,
    show -π * (exp (2 * a) * T) / 4 = π * (exp (2 * a) * T) / 4 + -π * (exp (2 * a) * T) / 2 by ring, exp_add]
  apply le_of_eq; ring

end Grand.Tube
