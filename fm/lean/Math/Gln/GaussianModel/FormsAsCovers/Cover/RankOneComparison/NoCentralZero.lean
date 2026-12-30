import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ThetaProfileExamples
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Kernels
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Grand FormsAsCovers.Graph.Base Filter Topology Set
open scoped Classical

def beta (s : ℂ) : ℂ := ∑' k : ℕ, (((4 * k + 1 : ℝ) : ℂ) ^ (-s) - ((4 * k + 3 : ℝ) : ℂ) ^ (-s))

theorem norm_beta_le {s : ℂ} {r : ℝ} (p : 0 < r) (l : r ≤ s.re) (k : ℕ) :
    ‖((4 * k + 1 : ℝ) : ℂ) ^ (-s) - ((4 * k + 3 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-r - 1) * 2 := by
  have k0 := k.cast_nonneg (α := ℝ)
  rw [norm_sub_rev]
  refine (norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x : ℝ => (x : ℂ) ^ (-s)) (a := 4 * k + 1) (b := 4 * k + 3) (C := ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-r - 1))
    (fun x m => (hasDerivAt_ofReal_cpow_const (by linarith [m.1]) (neg_ne_zero.2 (by rintro rfl; exact p.not_ge l))).hasDerivWithinAt)
    (fun x m => ?_) _ ⟨by linarith, le_rfl⟩).trans_eq (by ring)
  rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [m.1])]
  gcongr _ * ?_
  exact (Real.rpow_le_rpow_of_exponent_le (z := -r - 1) (by linarith [m.1]) (by simpa)).trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith [m.1]) (by linarith))

theorem summable_beta {r : ℝ} (p : 0 < r) (c : ℝ) : Summable fun k : ℕ => c * ((k + 1 : ℕ) : ℝ) ^ (-r - 1) * 2 :=
  (((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left c).mul_right 2

theorem differentiableOn_beta : DifferentiableOn ℂ beta {s | 0 < s.re} := fun s (p : 0 < s.re) => by
  have o : IsOpen {z : ℂ | s.re / 2 < z.re ∧ ‖z‖ < ‖s‖ + 1} := (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  have d {x : ℝ} (p : 0 < x) : Differentiable ℂ fun s : ℂ => (x : ℂ) ^ (-s) := differentiable_neg.const_cpow (.inl (mod_cast p.ne'))
  exact ((Complex.differentiableOn_tsum_of_summable_norm (summable_beta (half_pos p) (‖s‖ + 1)) (fun k => ((d (by positivity)).sub (d (by positivity))).differentiableOn) o
    fun k z m => (norm_beta_le (half_pos p) m.1.le k).trans (by grw [m.2])).differentiableAt (o.mem_nhds ⟨by linarith, by simp⟩)).differentiableWithinAt

theorem beta_ne_zero : beta (1 / 2) ≠ 0 := by
  have s := Complex.hasSum_re ((summable_beta one_half_pos _).of_norm_bounded (norm_beta_le (s := 1 / 2) one_half_pos (by simp))).hasSum
  have p (k : ℕ) : 0 < (((4 * k + 1 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) - ((4 * k + 3 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ)).re := by
    rw [show (-(1 / 2) : ℂ) = (-(1 / 2) : ℝ) by simp, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by simp))
  exact fun z => (hasSum_lt (f := fun _ => 0) (p · |>.le) (p 0) hasSum_zero s).ne' (congrArg Complex.re z)

abbrev chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem hasProd_beta {s : ℂ} (l : 1 < s.re) : HasProd (fun p : Nat.Primes => (1 - chi p * (p : ℂ) ^ (-s))⁻¹) (beta s) := by
  convert chi.LSeries_eulerProduct_hasProd l
  refine (((Nat.divModEquiv 4).symm.hasSum_iff.2 (chi.LSeriesSummable_of_one_lt_re l).hasSum).prod_fiberwise fun k => ?_).tsum_eq
  convert hasSum_fintype _ using 1
  simp [Fin.sum_univ_four, LSeries.term, show (4 : ZMod 4) = 0 from rfl, Complex.cpow_neg, mul_comm, neg_div, sub_eq_add_neg]
  all_goals infer_instance

theorem ne_zero_of_isLFunction {U : ℕ → Matrix (Fin 1) (Fin 1) ℂ} {N r F} (h : Statement.IsLFunction U N r F) (e : ∀ p, p.Prime → N ≤ p → U p 0 0 = chi p) :
    F (1 / 2) ≠ 0 := by
  have o : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt (by fun_prop) (by fun_prop)
  have ne {s : ℂ} (l : 0 < s.re) {p : ℕ} (prime : p.Prime) : 1 - chi p * (p : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.2 fun e => by
    refine (congrArg norm e).not_gt ?_
    grw [norm_mul, chi.norm_le_one, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos prime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast prime.one_lt) (by simpa)
  have d : DifferentiableOn ℂ (fun s => beta s * (∏ p ∈ N.primesBelow, (1 - chi p * (p : ℂ) ^ (-s))) * (s - 1) ^ r) {s | 0 < s.re} :=
    (differentiableOn_beta.mul (.fun_finsetProd fun p m => (((differentiable_neg.const_cpow
      (.inl (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primesBelow m).ne_zero))).const_mul _).const_sub _).differentiableOn)).mul (by fun_prop)
  rw [(h.holomorphic.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (d.analyticOnNhd o) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) _ (by simp)]
  · exact mul_ne_zero (mul_ne_zero beta_ne_zero (Finset.prod_ne_zero_iff.2 fun p m => ne (by simp) (Nat.prime_of_mem_primesBelow m))) (pow_ne_zero _ (by norm_num))
  filter_upwards [(Complex.continuous_re.tendsto 2).eventually_const_lt (u := 1) (by simp)] with s l
  rw [← div_eq_iff (pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; simp at l)))]
  have a := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime ∧ N ≤ p}) (f := fun p : ℕ => (1 - (p : ℂ) ^ (-s) • U p).det⁻¹)).1 (h.hasProd s l)
  have b := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime}) (f := fun p : ℕ => (1 - chi p * (p : ℂ) ^ (-s))⁻¹)).1 (hasProd_beta l)
  refine a.unique ((b.mul (hasProd_subtype_iff_mulIndicator.1 (N.primesBelow.hasProd fun p : ℕ => 1 - chi p * (p : ℂ) ^ (-s)))).congr_fun fun p => ?_)
  generalize chi = χ at e ne
  by_cases prime : p.Prime
  · obtain k | k := lt_or_ge p N
    · simp [Nat.mem_primesBelow, prime, k, ne (one_pos.trans l) prime]
    · simp [Nat.mem_primesBelow, prime, k, e p prime k, mul_comm]
  simp [Nat.mem_primesBelow, prime]

variable {Z : GaussianFoundations.Flow}

structure IsHalf (S : Subgroup Z) : Prop where
  clopen : IsClopen (S : Set Z)
  mul {u v} : u ∉ S → v ∉ S → u * v ∈ S

def lift (S : Subgroup Z) : (ℝ → ℝ) →ₗ[ℝ] Z → ℝ where
  toFun f u := if u ∈ S then f (-Z.pos u) else 0
  map_add' _ _ := funext fun u => by by_cases m : u ∈ S <;> simp [m]
  map_smul' _ _ := funext fun u => by simp

theorem lift_apply (S : Subgroup Z) (f u) : lift S f u = if u ∈ S then f (-Z.pos u) else 0 := rfl

namespace IsHalf
variable {S : Subgroup Z} (h : IsHalf S)

def sign : Z →ₜ* ℂ := ⟨⟨⟨fun u => if u ∈ S then 1 else -1, by simp⟩, fun u v => by
  by_cases x : u ∈ S <;> by_cases y : v ∈ S <;> simp [x, y, mul_mem_cancel_left, mul_mem_cancel_right, h.mul]⟩,
    Continuous.if (p := (· ∈ S)) (fun _ m => (h.1.frontier_eq.le m).elim) continuous_const continuous_const⟩

theorem sign_apply (u) : h.sign u = if u ∈ S then 1 else -1 := rfl

@[simp] theorem sign_real (t) : h.sign (Z.real t) = 1 := by simp [sign_apply, real_mem h.1]

theorem hat_lift {σ : URep Z} (i : σ.Irreducible) (a : σ.char ≠ 1) (b : σ.char ≠ h.sign) (s f) : σ.hat s (lift S f) = 0 := by
  have sq (u) : h.sign u * h.sign u = 1 := by rw [sign_apply]; split <;> simp
  let τ : URep Z :=
    { ι := σ.ι
      hom := ⟨⟨fun u => h.sign u • σ.hom u, by simp⟩, by simp [smul_smul, mul_comm]⟩
      continuous := (map_continuous h.sign).smul σ.continuous
      unitary u := by by_cases x : u ∈ S <;> simp [sign_apply, x, σ.unitary]
      real t := by simp [σ.real] }
  have z := URep.Irreducible.mean_one (σ := τ) ⟨i.1, fun M c => i.2 M fun u => by simpa [τ, smul_smul, sq] using (c u).smul_right (h.sign u)⟩
    (fun e => b (funext fun u => by simpa [τ, URep.char, ← mul_assoc, sq] using congr(h.sign u * $e u))) 2⁻¹
  rw [show lift S f = fun u => f (-Z.pos u) * if u ∈ S then 1 else 0 by ext; simp [lift_apply],
    σ.hat_pos_mul s (fun t => f (-t)) fun t u => by simp only [mul_mem_cancel_left (real_mem h.1 t)]]
  refine smul_eq_zero_of_right _ (Matrix.ext fun j k => Eq.trans ?_ ((congrArg₂ (· + ·) (congrFun₂ z j k) (congrFun₂ (i.mean_one a 2⁻¹) j k)).trans (add_zero 0)))
  have int (ρ : URep Z) (j k) : MeasureTheory.Integrable (fun g : Z.ker => 2⁻¹ * ρ.hom g j k) (haar Z) :=
    (((ρ.continuous.matrix_elem j k).comp continuous_subtype_val).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine .trans ?_ (MeasureTheory.integral_add (int τ j k) (int σ j k))
  rw [σ.mean_apply]; congr 1; ext g
  by_cases x : g.1 ∈ S <;> simp [τ, sign_apply, x]; ring

end IsHalf

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {N : Integers.Cover (thetaCode L) Z} {n : ℕ} [HasField n]
  [Graph.IsGauss (Fld n)] (le : legField L n ≤ N.field)

theorem isHalf : IsHalf (fixing le) := ⟨isClopen_fixing le, fun x y => by simpa using mul_mem_fixing le x (inv_mem_iff.not.2 y)⟩

theorem exists_spectrum (R : Realisation N L') (lie : Z.Lie) : ∃ S : Spectrum Z, S.Gives R.curve.square.energy ∧ S.m 1 0 = 0 ∧ S.m (isHalf le).sign 0 = 0 := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  obtain ⟨κ, S, h⟩ := Powers.Cover.exists_solved R
  have one : S.m 1 0 = 0 := by simp [S.zeta, Riemann.centre]
  have phase (u) : (isHalf le).sign (Z.phase u) = (isHalf le).sign u := by conv_rhs => rw [← Z.real_mul_phase u, map_mul, IsHalf.sign_real, one_mul]
  refine ⟨S, h.gives, one, ?_⟩
  by_cases d : fdeg n = 1
  · obtain ⟨k, j, e⟩ := exists_layer n
    convert one; ext u
    obtain ⟨f, m, -⟩ := exists_keeps le e (Z.pos_phase u)
    rw [← phase, IsHalf.sign_apply, ite_eq_left (m.1 fun c => ?_)]; rfl
    obtain ⟨q, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 d).2 c
    simp
  by_contra ne
  have key : ∀ᶠ p : ℕ in atTop, ∃ θ : Z, p.Prime → (isHalf le).sign θ = chi p ∧ Z.pos θ = Real.log p ∧ ∀ j : ℕ, 0 < j → .ofReal (Real.log p) ≤ κ (conjugatesOf (θ ^ j)) := by
    have fin := ((exists_of_likely ((R.likely_periodic lie (Motives.GaloisCurveConstruction.arithmetic R).zeros).and
      (likely_fixes le R))).image fun p : Nat.Primes => (p : ℕ)).eventually_cofinite_notMem
    filter_upwards [Nat.cofinite_eq_atTop ▸ fin, eventually_ne_atTop 2] with p out odd
    by_cases prime : p.Prime
    swap; exact ⟨1, (prime · |>.elim)⟩
    obtain ⟨_, ⟨v, rfl, e⟩, fix⟩ := not_not.1 fun m => out ⟨⟨p, prime⟩, m, rfl⟩
    have s : R.curve.periods (R.curve.place v.place) = _ := v.stab_eq
    refine ⟨v.period, fun _ => ⟨?_, e, fun j q => e ▸ h.frobenius v.pos (s ▸ Cross.orbits_point (R.curve.place v.place) (s ▸ Z.hasLength_zpowers v.pos)) q⟩⟩
    replace fix : v.period ∈ fixing le ↔ p % 4 = 1 := (fix _ (v.stab_eq ▸ Subgroup.mem_zpowers _) e).trans (or_iff_right d)
    rw [IsHalf.sign_apply, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]
    simp [fix, prime.eq_two_or_odd.resolve_left odd]
  obtain ⟨θ, key⟩ := key.choice
  obtain ⟨M, key⟩ := eventually_atTop.1 key
  let π : Z.ker →ₜ* Matrix (Fin 1) (Fin 1) ℂ := ⟨⟨⟨fun g => (isHalf le).sign g • 1, by simp⟩, by simp [smul_smul, mul_comm]⟩,
    ((map_continuous (isHalf le).sign).comp continuous_subtype_val).smul continuous_const⟩
  have val (u) : π (toKer Z u) 0 0 = (isHalf le).sign u := (mul_one _).trans (phase u)
  have char : (fun z => (π (toKer Z z)).trace) = (isHalf le).sign := funext fun u => by rw [Matrix.trace_fin_one, val]
  obtain ⟨F, f, order⟩ := order_eq_m h.crosses h.gives h.integral (N := M) (θ := θ) (fun p prime l => (key p l prime).2) π (char ▸ S.irr ne)
  refine ne_zero_of_isLFunction f (fun p prime l => (val _).trans (key p l prime).1) (apply_eq_zero_of_analyticOrderNatAt_ne_zero fun z => ne ?_)
  rw [← char, ← order]; simpa using z

end FormsAsCovers.Cover.Link
