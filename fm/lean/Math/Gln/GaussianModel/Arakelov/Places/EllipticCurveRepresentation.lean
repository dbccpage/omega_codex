import Gln.GaussianModel.Arakelov.Places.FrobeniusDensity
import Gln.GaussianModel.Varieties.Tate.Spectrum
import Gln.GaussianModel.Varieties.Statement
import Gln.GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions
import Gln.GaussianModel.Cohomology.Motive.Main
import Gln.GaussianModel.Cohomology.Weil.Examples

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Integers Filter Topology GaussianVarieties GaussianVarieties.Statement Setting Ground Matrix NumberField
open GaussianFoundations.Motives (GalQ IsFrobenius)
open QuaternionForms (frobTrace)
open QuaternionForms.Cone (Forms.cubic Forms.trace_inert Forms.trace_split)
open scoped Matrix.Norms.Operator ComplexOrder

open MvPolynomial in
abbrev cubic : Factor where
  d := 1
  c := 1
  eqs := {(X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 3) ℤ)}
  finite := Set.finite_singleton _
  smooth := by
    have x := isHomogeneous_X (σ := Fin 3) ℤ
    rw [Set.image_singleton]
    refine GaussianCohomology.Weil.smoothEquations_hypersurface (.map (((((x 1).pow 2).mul (x 2)).add ((x 1).mul ((x 2).pow 2))).sub ((x 0).pow 3)) _) fun x _ h => ?_
    have a := h 0; have b := h 1; have c := h 2
    simp at a b c
    have : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by grind
    funext i; fin_cases i <;> simp [this]
  regular j f h := by
    rw [Set.image_singleton, Ideal.mem_span_singleton] at h ⊢
    refine (X_prime.left_dvd_or_dvd_right_of_dvd_mul h).resolve_left fun d => ?_
    have := map_dvd (eval (Function.update ![2, 1, (1 : ℚ)] j 0)) d
    fin_cases j <;> simp at this

theorem ncard_cubic (p : ℕ) [Fact p.Prime] : (cubic.points (ZMod p)).ncard = p + 1 - frobTrace Forms.cubic p := by
  have mem {x : Fin 3 → ZMod p} (n : x ≠ 0) : .mk _ x n ∈ cubic.points (ZMod p) ↔ x 1 ^ 2 * x 2 + x 1 * x 2 ^ 2 = x 0 ^ 3 := by
    obtain ⟨a, e⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod p) x n
    have := a.ne_zero
    simp [Factor.points, ← e, Units.smul_def]; grind
  have eq (x y : ZMod p) : (Forms.cubic.map (Int.castRingHom _)).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := by simp [WeierstrassCurve.Affine.equation_iff, Forms.cubic]
  let f : Option {P : ZMod p × ZMod p // P.2 ^ 2 + P.2 = P.1 ^ 3} → cubic.points (ZMod p) :=
    (·.elim ⟨.mk _ ![0, 1, 0] (by simp), (mem _).2 (by simp)⟩ fun P => ⟨.mk _ ![P.1.1, P.1.2, 1] (by simp), (mem _).2 (by simpa using P.2)⟩)
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective f ⟨?_, fun ⟨x, m⟩ => ?_⟩, Finite.card_option]
  · simp only [frobTrace, eq]; push_cast; ring
  · rintro (_ | ⟨⟨x, y⟩, _⟩) (_ | ⟨⟨x', y'⟩, _⟩) <;> simp +contextual [f, Projectivization.mk_eq_mk_iff']
  induction x using Projectivization.ind with | _ x n
  replace e := (mem n).1 m
  by_cases z : x 2 = 0
  · exact ⟨none, Subtype.ext (.symm ((Projectivization.mk_eq_mk_iff' ..).2 ⟨x 1, by ext i; fin_cases i <;> simp <;> grind⟩))⟩
  exact ⟨some ⟨(x 0 / x 2, x 1 / x 2), by grind⟩, Subtype.ext (.symm ((Projectivization.mk_eq_mk_iff' ..).2 ⟨x 2, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ z]⟩))⟩

theorem trace_ne {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) : frobTrace Forms.cubic p ≠ 0 := fun z => by
  obtain ⟨ζ, w⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar 3
  obtain ⟨a, b, p, q, -, e⟩ := Forms.trace_split w.toInteger_isPrimitiveRoot h
  obtain ⟨c, e⟩ : (3 : 𝓞 Qbar) ∣ -2 := by convert p.add q; simp [z] at e; linear_combination -e
  have : IsIntegral ℤ (-2 / 3 : ℚ) := (isIntegral_algebraMap_iff (B := Qbar)).1 (by
    replace e := congrArg (algebraMap _ Qbar) e
    rw [show algebraMap ℚ Qbar (-2 / 3) = c by simp [map_ofNat] at e ⊢; linear_combination e / 3]; exact c.isIntegral_coe)
  obtain ⟨n, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  have : 3 * n = -2 := by qify; rw [← eq_intCast (algebraMap ℤ ℚ), e]; ring
  omega

variable [Ground]

theorem likely_large {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) : ∀ᶠ x in likely Θ.primes, P x.1 :=
  likely_of_ae ((Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (h.filter_mono Nat.cofinite_eq_atTop.le)).mono fun _ h => .of_forall fun _ => h)

omit [Ground] in
theorem exists_character : ∃ (χ : GalQ →* ℂ) (ζ : Qbar) (f : Qbar → ℂ), (∀ σ, χ σ = f (σ ζ)) ∧ (∀ σ, χ σ = 1 ∨ χ σ = -1) ∧
    ∀ p σ, Nat.Coprime p 3 → IsFrobenius p σ → (χ σ = -1 ↔ p % 3 ≠ 1) := by
  classical
  obtain ⟨ζ, w⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar 3
  have root : ζ ^ 2 + ζ + 1 = 0 := by linear_combination (by simpa [Finset.sum_range_succ] using w.geom_sum_eq_zero (by simp) : 1 + ζ + ζ ^ 2 = 0)
  have two (σ : GalQ) : σ ζ = ζ ∨ σ ζ = -1 - ζ := by
    have := congrArg σ root; simp at this
    simpa only [sub_eq_zero] using mul_eq_zero.1 (by linear_combination this - root : (σ ζ - ζ) * (σ ζ - (-1 - ζ)) = 0)
  have ne : -1 - ζ ≠ ζ := fun e => three_ne_zero (α := Qbar) (by linear_combination 4 * root + (2 * ζ + 1) * e)
  refine ⟨⟨⟨fun σ => if σ ζ = ζ then 1 else -1, by simp⟩, fun σ τ => by obtain a | a := two σ <;> obtain b | b := two τ <;> simp [a, b, ne]⟩, ζ,
    fun x => if x = ζ then 1 else -1, fun _ => rfl, fun _ => ite_eq_or_eq .., fun p σ cop ⟨𝔭, prime, mem, frob⟩ => ?_⟩
  have key : (σ ζ - ζ ^ (p % 3)) ^ 2 ≠ -3 := fun e => by
    obtain ⟨a, b, k⟩ := cop.cast (R := 𝓞 Qbar)
    refine prime.one_notMem (k ▸ add_mem (𝔭.mul_mem_left _ mem) (𝔭.mul_mem_left _ ?_))
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 Qbar, x = ζ := ⟨w.toInteger, rfl⟩
    rw [← pow_eq_pow_mod _ w.1] at e
    rw [show ((3 : ℕ) : 𝓞 Qbar) = -(σ • x - x ^ p) ^ 2 from RingOfIntegers.ext (by push_cast; exact neg_eq_iff_eq_neg.1 e.symm)]
    exact neg_mem (𝔭.pow_mem_of_mem (frob x) 2 two_pos)
  change ite (σ ζ = ζ) _ _ = _ ↔ _
  obtain e | e : p % 3 = 1 ∨ p % 3 = 2 := by have := Nat.prime_three.coprime_iff_not_dvd.1 cop.symm; omega
  all_goals obtain a | a := two σ <;> rw [e, a] at key ⊢ <;> first | exact (key (by linear_combination 4 * root)).elim | norm_num [ne]
  exact key (by linear_combination (ζ ^ 2 - 3 * ζ + 3) * root)

theorem exists_sign : ∃ ε : Z →ₜ* ℂ, (∀ t, ε (t, 1) = 1) ∧ (∀ z, ε z = 1 ∨ ε z = -1) ∧
    ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes (anti z) x.2 → (ε z = -1 ↔ x.1.1 % 3 ≠ 1) := by
  obtain ⟨χ, ζ, f, e, signs, frob⟩ := exists_character
  refine ⟨⟨⟨⟨fun z => χ (Pascal.galOf (anti z)), by simp⟩, by simp [mul_comm]⟩, ?_⟩, fun _ => show χ _ = 1 by simp [anti, Pascal.galOf_flow], fun _ => signs _, ?_⟩
  · exact (((isLocallyConstant_gal ζ).comp f).continuous.comp continuous_anti).congr fun z => by simp [e, gal_eq]
  obtain ⟨θ, selects⟩ := matrices.splitting.exists_selects
  have near := (Pascal.tendsto_gal selects).eventually (p := (χ · = 1))
    (eventually_of_mem ((stabilizer_isOpen_of_isIntegral (K := ℚ) ζ).mem_nhds (one_mem _)) fun σ m => by rw [← χ.map_one, e, e]; exact congrArg f m)
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 near), likely_large (eventually_gt_atTop 3)] with x near big z mod fix
  have one := near (x, anti z) rfl ⟨mod, fix⟩
  rw [_root_.map_mul] at one
  rw [← frob _ _ ((Nat.coprime_primes x.1.2 Nat.prime_three).2 big.ne') (selects.isFrobenius x), eq_inv_of_mul_eq_one_right one, inv_eq_iff_eq_inv, inv_neg_one]; rfl

variable {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z)

theorem exists_matrices (X j) : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (T.deg X j)) (π : Z →ₜ* unitaryGroup (Fin n) ℂ),
    ∀ z, (T.on X j (anti z)).toMatrix b b = (√(modulus z) ^ j : ℂ) • (π z).1ᵀ := by
  obtain ⟨V, _, _, U, e, cont, norm, eq⟩ := EquivariantWeilCohomology.exists_unitary (G := G) T X j
  have := e.symm.finiteDimensional
  obtain ⟨n, ⟨B⟩⟩ : ∃ n, Nonempty (OrthonormalBasis (Fin n) ℂ V) := ⟨_, ⟨stdOrthonormalBasis ℂ V⟩⟩
  refine ⟨n, B.toBasis.map e, ⟨.mk' (fun z => ⟨((U (anti z)).toMatrix B.toBasis B.toBasis)ᵀ,
    transpose_mem_unitaryGroup_iff.2 ((LinearIsometry.toLinearIsometryEquiv ⟨U (anti z), norm _⟩ rfl).toMatrix_mem_unitaryGroup B B)⟩)
      fun _ _ => Subtype.ext (by simp [LinearMap.toMatrix_mul]), .subtype_mk (continuous_matrix fun a b => ?_) _⟩, fun z => ?_⟩
  · simpa [LinearMap.toMatrix_apply, B.repr_apply_apply] using continuous_const.inner (𝕜 := ℂ) ((cont (B a)).comp continuous_anti)
  replace eq v : T.on X j (anti z) (e v) = (√(modulus z) ^ j : ℂ) • e (U (anti z) v) :=
    (eq _ v).trans (congrArg (· • _) (by rw [modulus_apply, ← Real.exp_half, Complex.ofReal_exp, ← Complex.exp_nat_mul]; simp [anti]; ring_nf))
  change _ = _ • (U (anti z)).toMatrix B.toBasis B.toBasis
  ext a b; simp [LinearMap.toMatrix_apply, eq]

theorem exists_spin (two : GaussianVarieties.Statement.FrobeniusCountsPoints T) : ∃ π : Z →ₜ* unitaryGroup (Fin 2) ℂ, (∀ t, π (t, 1) = 1) ∧ (∀ z, (π z).1.det = 1) ∧
    (∀ z, T.act (X := cubic) (anti z) = 1 → modulus z = 1 ∧ π z = 1) ∧
      ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes (anti z) x.2 → (π z).1.trace = frobTrace Forms.cubic x.1 / √x.1 := by
  obtain ⟨ε, flat, signs, sign⟩ := exists_sign
  have dense {n} (π : Z →ₜ* unitaryGroup (Fin n) ℂ) {C : Set (ℂ × ℂ)} (closed : IsClosed C)
      (h : ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes (anti z) x.2 → ((π z).1.trace, ε z) ∈ C) (z) : ((π z).1.trace, ε z) ∈ C := by
    refine chebotarev (.prod (.comp ⟨Submonoid.subtype _, continuous_subtype_val⟩ π) ε) ?_ (closed.preimage (continuous_id.matrix_trace.prodMap continuous_id)) (h.mono fun x h z g a b => ?_) z
    · convert (mapClusterPt_one_atTop_pow (π (.ofAdd 1, 1))).continuousAt_comp (f := fun u => (u.1, (1 : ℂ))) (by fun_prop) using 2 with n
      · rfl
      change ((π _).1, ε _) = ((_ : unitaryGroup (Fin _) ℂ).1, 1)
      simp only [flat, ← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_one]
    convert h z a b
    refine Iff.of_eq (congrArg (· ∈ C) (Prod.ext (show (π _).1.trace = _ from ?_) (show ε _ = _ from ?_)))
    · rw [_root_.map_mul, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, ← _root_.map_mul, inv_mul_cancel_left]
    rw [_root_.map_mul, mul_comm, ← _root_.map_mul, inv_mul_cancel_left]
  obtain ⟨m, c, ρ, e₀⟩ := exists_matrices T cubic 0; obtain ⟨n, b, π, e₁⟩ := exists_matrices T cubic 1
  have count : ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes (anti z) x.2 →
      (x.1.1 + 1) * ((ρ z).1.trace - 1) = √x.1 * (π z).1.trace - frobTrace Forms.cubic x.1 := by
    filter_upwards [(likely_iff (Q := fun x => (∃ z, modulus z = x.1 ∧ Fixes z x.2) ∧ ∀ z, modulus z = x.1 → Fixes z x.2 → T.Counts cubic x.1 z)).2 (two cubic)] with x h z mod fix
    have := Fact.mk x.1.2
    replace h := h.2 (anti z) mod fix (ZMod x.1) 1 (by simp)
    have bij := T.lefschetz (X := cubic) (j := 0) (k := 1) rfl
    let l : T.deg cubic 0 ≃ₗ[ℂ] T.deg cubic 2 := .ofBijective ((LinearMap.mulLeft ℂ (T.ω ^ 1)).restrict bij.1) bij.bijective
    have : T.on cubic 2 (anti z) = (modulus z : ℂ) • l.conj (T.on cubic 0 (anti z)) := LinearMap.ext (l.surjective.forall.2 fun y => by
      simp only [LinearMap.smul_apply, LinearEquiv.conj_apply_apply, l.symm_apply_apply]; exact Subtype.ext (show T.act _ (T.ω ^ 1 * y.1) = (modulus z : ℂ) • (T.ω ^ 1 * T.act _ y.1) by simp [T.act_ω]))
    rw [← Int.cast_natCast, ncard_cubic] at h
    simp only [Finset.sum_range_succ, pow_one, mul_one, this, _root_.map_smul, LinearMap.trace_conj'] at h
    simp [LinearMap.trace_eq_matrix_trace ℂ c, LinearMap.trace_eq_matrix_trace ℂ b, e₀, e₁, mod] at h; linear_combination -h
  have hasse : ∀ᶠ x in likely Θ.primes, ‖(frobTrace Forms.cubic x.1 : ℂ)‖ ≤ 2 * √x.1 := by
    filter_upwards [likely_large (eventually_gt_atTop Forms.cubic.Δ.natAbs), likely_large (eventually_ne_atTop 2)] with x l ne
    have := Fact.mk x.1.2
    have d := Int.natCast_dvd.not.2 (Nat.not_dvd_of_pos_of_lt (by simpa using QuaternionForms.Cone.Forms.cubic_ne) l)
    rw [show frobTrace Forms.cubic x.1 = _ from (Motives.Series.trace_eq _ d).symm, Complex.norm_intCast]
    exact abs_le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by simp)]; exact mod_cast Motives.hasse x.1.2 ne d) (by positivity)
  have one z : (ρ z).1.trace = 1 := eq_of_forall_dist_le fun δ pos => dense ρ (C := {p | dist p.1 1 ≤ δ}) (isClosed_le (by fun_prop) (by fun_prop)) (by
    filter_upwards [count, hasse, likely_large ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((n + 2) / δ))] with x h a l z mod fix
    have bound : ‖(π z).1.trace‖ ≤ n := (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (π z).2 i i).trans (by simp)
    replace h := (congrArg norm (h z mod fix)).trans_le (norm_sub_le_of_le (norm_mul_le_of_le (Complex.norm_of_nonneg (Real.sqrt_nonneg _)).le bound) a)
    rw [norm_mul, ← dist_eq_norm, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one] at h
    replace l := mul_le_mul_of_nonneg_right ((div_le_iff₀' pos).1 l) (Real.sqrt_nonneg x.1)
    rw [Function.comp, mul_assoc, Real.mul_self_sqrt (by simp)] at l
    exact le_of_mul_le_mul_left (h.trans (by linarith)) x.1.1.cast_add_one_pos) z
  replace count : ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes (anti z) x.2 → (π z).1.trace = frobTrace Forms.cubic x.1 / √x.1 := count.mono fun x h z a b =>
    eq_div_of_mul_eq (by simp [x.1.2.ne_zero]) (by linear_combination (x.1.1 + 1) * one z - h z a b)
  have some (r) (cop : Nat.Coprime r 3) : ∃ (p : Nat.Primes) (z : Z), p.1 % 3 = r % 3 ∧ (π z).1.trace = frobTrace Forms.cubic p / √p ∧ (ε z = -1 ↔ p.1 % 3 ≠ 1) := by
    obtain ⟨p, ⟨prime, e⟩, h⟩ := ((Nat.frequently_atTop_prime_and_modEq three_ne_zero cop).and_eventually (eventually_prime (exists_of_likely (exists_frobenius.and (count.and sign))))).exists
    obtain ⟨v, ⟨z, mod, fix⟩, a, b⟩ := h prime
    exact ⟨⟨p, prime⟩, anti z, e, a _ mod (by simpa), b _ mod (by simpa)⟩
  obtain ⟨p, w, inert, tr, odd⟩ := some 2 rfl
  have zero t : (π (w * (t, 1))).1.trace = 0 := dense π (C := {p | p.1 * (p.2 - 1) = 0}) (isClosed_eq (by fun_prop) (by fun_prop)) (by
    filter_upwards [count, sign] with x a b z mod fix
    have := Fact.mk x.1.2
    obtain e | e := signs z; simp [e]
    simp [a z mod fix, Forms.trace_inert ((b z mod fix).1 e)]) (w * (t, 1)) |> (mul_eq_zero.1 · |>.resolve_right (by norm_num [flat, odd.2 (by omega)]))
  obtain rfl : n = 2 := by
    have le := dense π (C := {p | ‖p.1‖ ≤ 2}) (isClosed_le (by fun_prop) (by fun_prop)) (by
      filter_upwards [count, hasse] with x a b z mod fix
      rw [a z mod fix, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; exact div_le_of_le_mul₀ (by simp) (by simp) b) 1
    obtain ⟨q, z, split, e, -⟩ := some 1 rfl
    have := Fact.mk q.2; have ne := e.trans_ne (div_ne_zero (mod_cast trace_ne split) (by simp [q.2.ne_zero]))
    have unit := congrFun₂ (π (w * (1, 1))).2.1; specialize zero 1
    simp at le; interval_cases n
    · simp at ne
    · generalize (π (w * (1, 1))).1 = A at unit zero; simpa [mul_apply, (trace_fin_one A).symm.trans zero] using unit 0 0
    rfl
  have det z : (π z).1.det = 1 := by
    have alt (x y : T.deg cubic 1) : T.integral (x.1 * y.1) = -T.integral (y.1 * x.1) := by simp [T.commute x.2 y.2]
    have form (x y : T.deg cubic 1) : T.integral (x.1 * y.1) = (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) * T.integral ((b 0).1 * (b 1).1) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp [-Module.Basis.sum_repr, add_mul, mul_add, self_eq_neg.1 (alt (b _) (b _)), alt (b 1) (b 0)]; ring
    have ne := (T.hodge (X := cubic) (j := 1) (k := 0) rfl (b 0).2 (by simpa using b.ne_zero 0)
      ((T.deg_eq_bot cubic (j := 3) (by simp)).le (by simpa using SetLike.mul_mem_graded T.ω_mem (b 0).2))).ne'
    rw [pow_zero T.ω, one_mul, form _ ⟨_, (T.conj_conj (b 0).2).1⟩] at ne
    have h := (form (T.on cubic 1 (anti z) (b 0)) (T.on cubic 1 (anti z) (b 1))).symm.trans ((congrArg _ (_root_.map_mul (T.act _) ..)).symm.trans (T.integral_act ..))
    have sq : (√(modulus z) : ℂ) ^ 2 = modulus z := mod_cast Real.sq_sqrt (modulus_pos z).le
    replace h := mul_right_cancel₀ (right_ne_zero_of_mul (right_ne_zero_of_mul ne)) h
    simp [← LinearMap.toMatrix_apply, e₁, ← sq] at h
    exact mul_left_cancel₀ (sq.trans_ne (mod_cast (modulus_pos z).ne')) (by rw [det_fin_two]; linear_combination h)
  refine ⟨π, fun t => ?_, det, fun z e => ?_, count⟩
  · obtain ⟨t, rfl⟩ : ∃ s, s * s = t := ⟨.ofAdd (t.toAdd / 2), add_halves t.toAdd⟩
    have comm := congrArg (π · |>.1) (show w * (t, 1) = (t, 1) * w from Prod.ext (mul_comm ..) (by simp))
    have a := zero 1; have c := zero t; have d := det w; have d' := det (t, 1)
    rw [show ((t * t, 1) : Z) = (t, 1) * (t, 1) by simp, Subtype.ext_iff]
    simp only [_root_.map_mul, Submonoid.coe_mul, Prod.mk_one_one, _root_.map_one, mul_one, OneMemClass.coe_one] at comm a c ⊢
    generalize (π w).1 = A, (π (t, 1)).1 = U at comm a c d d'; clear * - comm a c d d'
    simp [← Matrix.ext_iff, mul_apply, det_fin_two, trace_fin_two] at *; grind
  have h := e₁ z
  rw [show T.on cubic 1 (anti z) = 1 by ext; simp [EquivariantWeilCohomology.on, e], LinearMap.toMatrix_one] at h
  have mod : modulus z = 1 := by
    have := congrArg Matrix.det h; simp [det] at this; norm_cast at this; rwa [Real.sq_sqrt (modulus_pos z).le, eq_comm] at this
  exact ⟨mod, Subtype.ext (by simpa [mod] using h.symm)⟩

end Arakelov.Places
