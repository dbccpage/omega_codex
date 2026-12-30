import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.CyclotomicIntegers
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_eq_val, PadicComplex.valuation_p]; simp

theorem exists_algebraMap_eq_of_norm_le_one₂ {x : Cfl p} (h : ‖x‖ ≤ 1) : ∃ y : Fl p, algebraMap _ _ y = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) x
  have b0 := nonZeroDivisors.ne_zero hb
  rw [norm_div, norm_algebraMap_tilt, norm_algebraMap_tilt, div_le_one (tiltNorm_pos b0)] at h
  obtain ⟨c, rfl⟩ := (tilt_dvd_iff_nF_le _ _).2 h
  exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ (by simpa using b0)]⟩

instance instCompleteSpaceCfl : CompleteSpace (Cfl p) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ‖(p : ℂ_[p])‖ ^ n) (fun n => pow_pos norm_p_padicComplex_pos n) fun u hu => ?_
  simp only [dist_eq_norm] at hu
  choose y hy using fun n => exists_algebraMap_eq_of_norm_le_one₂ (x := u n - u 0) (by simpa using (hu 0 n 0 (Nat.zero_le _) le_rfl).le)
  have key (n : ℕ) (a b : Fl p) : a ≡ b [SMOD (Ideal.span {pb p} ^ n • ⊤ : Submodule (Fl p) (Fl p))] ↔
      ‖algebraMap _ (Cfl p) a - algebraMap _ _ b‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pb_pow_dvd_iff_nF_le, ← map_sub, norm_algebraMap_tilt]
  obtain ⟨z, hz⟩ := (tilt_isAdicComplete_span_pb (p := p)).toIsPrecomplete.prec (f := y) fun {m n} h => by
    rw [key, hy, hy, sub_sub_sub_cancel_right]; exact (hu m m n le_rfl h).le
  refine ⟨u 0 + algebraMap _ _ z, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))))⟩
  rw [← sub_sub, ← hy, ← key]; exact hz n

instance instIsAlgClosedCfl : IsAlgClosed (Cfl p) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
  have hn : 0 < P.natDegree := hirr.natDegree_pos
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Fl p)) (P.coeffs : Finset (Cfl p))
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set s := algebraMap (Fl p) (Cfl p) b with hs
  have hs0 : s ≠ 0 := by simpa [hs] using hb0
  have hl : P.scaleRoots s ∈ Polynomial.lifts (algebraMap (Fl p) (Cfl p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    by_cases hc : P.coeff i = 0
    · exact ⟨0, by rw [hc, zero_mul, map_zero]⟩
    have hle := Polynomial.le_natDegree_of_ne_zero hc
    rcases hle.eq_or_lt with he | hlt
    · exact ⟨1, by rw [he, hP.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, map_one]⟩
    obtain ⟨m, hm⟩ : ∃ m, P.natDegree - i = m + 1 := ⟨P.natDegree - i - 1, by omega⟩
    obtain ⟨y, hy⟩ := hint _ (Polynomial.coeff_mem_coeffs hc)
    refine ⟨y * b ^ m, ?_⟩
    rw [map_mul, hy, hm, map_pow, Algebra.smul_def, pow_succ]
    show s * _ * s ^ m = _
    ring
  obtain ⟨Q, hQ, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    ((Polynomial.monic_scaleRoots_iff s).2 hP)
  obtain ⟨x, hx⟩ := fl1.root Q hm (by rw [hd, Polynomial.natDegree_scaleRoots]; exact hn)
  refine ⟨algebraMap (Fl p) (Cfl p) x / s, ?_⟩
  have h1 := Polynomial.scaleRoots_eval_mul P (algebraMap (Fl p) (Cfl p) x / s) s
  have h2 : (Q.map (algebraMap (Fl p) (Cfl p))).eval (algebraMap (Fl p) (Cfl p) x) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.1 hx, map_zero]
  rw [mul_div_cancel₀ _ hs0, ← hQ, h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hs0)

theorem smul_algebraMap_of_deg_eq_zero {w : Weil p} (h : deg w = 0) (x : Fl p) :
    w • algebraMap _ (Cfl p) x = algebraMap _ _ (σF (gal w) x) := by rw [weil_smul_algebraMap_tilt, h, zpow_zero]; rfl

theorem norm_smul_zero {w : Weil p} (h : deg w = 0) (x : Cfl p) : ‖w • x‖ = ‖x‖ := by simp [norm_weil_smul, h]

theorem eventually_deg : ∀ᶠ w : Weil p in 𝓝 1, deg w = 0 :=
  (degHom (p := p)).continuous.continuousAt.eventually_mem ((isOpen_discrete {1}).mem_nhds rfl)

theorem eventually_smul (x : Cfl p) {ε : ℝ} (e0 : 0 < ε) : ∀ᶠ w : Weil p in 𝓝 1, ‖w • x - x‖ < ε := by
  have k (a : Fl p) : Tendsto (fun w : Weil p => w • algebraMap _ (Cfl p) a) (𝓝 1) (𝓝 (algebraMap _ _ a)) := by
    refine Metric.tendsto_nhds.2 fun ε e0 => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (norm_p_lt (p := p))
    obtain ⟨U, hU, h⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub a n
    filter_upwards [eventually_deg, (hU.preimage gal.continuous).mem_nhds (x := 1) U.one_mem] with w a b
    rw [dist_eq_norm, smul_algebraMap_of_deg_eq_zero a, ← map_sub, norm_algebraMap_tilt]
    exact ((pb_pow_dvd_iff_nF_le _ _).1 (h _ b)).trans_lt hn
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fl p) x
  simpa only [dist_eq_norm, Pi.div_apply, smul_div₀'] using
    Metric.tendsto_nhds.1 ((k a).div (k b) (by simpa using nonZeroDivisors.ne_zero hb)) ε e0

theorem continuous_act (w : Weil p) : Continuous fun x : Cfl p => w • x := by
  have h : (0 : ℝ) < (p : ℝ) ^ deg w := by have := hp.out.pos; positivity
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa only [← smul_sub, norm_weil_smul, Real.zero_rpow h.ne'] using (tendsto_norm_sub_self x).rpow_const (.inr h.le)

instance : ContinuousSMul (Weil p) (Cfl p) := by
  have k (x : Cfl p) : Tendsto (fun z : Weil p × Cfl p => z.1 • z.2) (𝓝 (1, x)) (𝓝 x) := Metric.tendsto_nhds.2 fun ε e0 => by
    filter_upwards [prod_mem_nhds (eventually_deg.and (eventually_smul x e0)) (Metric.ball_mem_nhds x e0)] with z ⟨⟨a, b⟩, c⟩
    refine (IsUltrametricDist.dist_triangle_max _ (z.1 • x) _).trans_lt (max_lt ?_ (by rwa [dist_eq_norm]))
    rwa [dist_eq_norm, ← smul_sub, norm_smul_zero a, ← dist_eq_norm]
  refine ⟨continuous_iff_continuousAt.2 fun ⟨w, x⟩ => ?_⟩
  have c : Tendsto (fun z : Weil p × Cfl p => (w⁻¹ * z.1, z.2)) (𝓝 (w, x)) (𝓝 (1, x)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact (((continuous_act w).tendsto x).comp ((k x).comp c)).congr fun z => by simp [mul_smul]

def Inert.weil {g : PadicAbsoluteGaloisGroup₂ p} (h : Inert g) : Weil p := ⟨(g, 1), 0, 0, rfl, fun x hx => congrArg (· ^ p ^ 0) (h x hx)⟩

variable (p) in
def algClosurePrimeField : Subfield (Cfl p) where
  __ := perRing p (Cfl p)
  inv_mem' := fun _ ⟨n, n0, h⟩ => ⟨n, n0, by rw [inv_pow, h]⟩

theorem mem_fbar_iff_pow_eq {x : Cfl p} : x ∈ algClosurePrimeField p ↔ ∃ n, 0 < n ∧ x ^ p ^ n = x := Iff.rfl

omit hp in
theorem per_map {R S F : Type} [CommMonoid R] [CommMonoid S] [FunLike F R S] [MonoidHomClass F R S] (f : F) {x : R}
    (h : x ∈ per p R) : f x ∈ per p S := h.imp fun _ h => ⟨h.1, by rw [← map_pow, h.2]⟩

theorem untilt_per {r : Fl p} (h : r ∈ per p (Fl p)) : ∃ t ∈ per p (Qp p), (t : ℂ_[p]) = r.untilt := by
  obtain ⟨n, n0, hr⟩ := h
  have e : (r.untilt : ℂ_[p]) ^ p ^ n = r.untilt := by simpa using congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) hr
  obtain ⟨t, ht⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (r.untilt : ℂ_[p])) (IsAlgebraic.isIntegral
    ⟨(Polynomial.X ^ p ^ n - Polynomial.X : Polynomial (Qp p)), FiniteField.X_pow_card_pow_sub_X_ne_zero _ n0.ne' hp.out.one_lt, by simp [e]⟩)
  rw [← ht] at e
  exact ⟨t, ⟨n, n0, (algebraMap (Qp p) ℂ_[p]).injective ((map_pow _ _ _).trans e)⟩, ht⟩

theorem smul_eq_of_mem_fbar_of_deg_zero {w : Weil p} (h : deg w = 0) {x : Cfl p} (hx : x ∈ algClosurePrimeField p) : w • x = x := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_norm_le_one₂ (norm_per_le (p := p) hx)
  have hr : r ∈ per p (Fl p) := hx.imp fun n h => ⟨h.1, IsFractionRing.injective _ (Cfl p) (by rw [map_pow, h.2])⟩
  obtain ⟨a, b, e, k⟩ := w.2
  obtain rfl : a = b := by have : deg w = a - b := e; omega
  rw [smul_algebraMap_of_deg_eq_zero h]
  refine congrArg _ ((bijective_iterateFrobenius (Fl p) p a).1 (tilt_ext_untilt_rt fun n => Subtype.ext ?_))
  obtain ⟨t, t1, t2⟩ := untilt_per (per_map (rt n) hr)
  simp only [iterateFrobenius_def, map_pow, rt_galois_comm, untilt_σF]
  change σC (gal w) (rt n r).untilt ^ _ = ((rt n r).untilt : ℂ_[p]) ^ _
  rw [← t2, σC_coe]
  have := congrArg (algebraMap (Qp p) ℂ_[p]) (k t t1)
  rwa [map_pow, map_pow] at this

theorem exists_seq (a : ℕ → Qp p) (h1 : ∀ n, ‖a n‖ ≤ 1) (h : ∀ n, a (n + 1) ^ p = a n) :
    ∃ x : Fl p, ∀ n, ((rt n x).untilt : ℂ_[p]) = algebraMap _ _ (a n) :=
  (ex_seq (fun n => ⟨a n, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ((PadicComplex.norm_extends _ _).trans_le (h1 n))⟩) fun n => Subtype.ext
    ((map_pow (algebraMap (Qp p) ℂ_[p]) _ _).symm.trans (congrArg _ (h n)))).imp fun _ h n => congrArg Subtype.val (h n)

section
variable (z : P.Roots p)

def ee : AddChar ℚ_[p] (Qp p) := ⟨fun a => z.e (.ofAdd a), by simp, by simp⟩

theorem rootOfUnityChar_eq_one_iff {a : ℚ_[p]} : ee z a = 1 ↔ ‖a‖ ≤ 1 := Units.val_eq_one.trans (z.ker a)

theorem rootOfUnityChar_pow (a : ℚ_[p]) (n : ℕ) : ee z a ^ n = ee z (n * a) := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

theorem exists_prime_pow_torsion (a : ℚ_[p]) : ∃ n, ee z a ^ p ^ n = 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt)
  refine ⟨n, ?_⟩
  rw [rootOfUnityChar_pow, rootOfUnityChar_eq_one_iff]
  simpa using inv_mul_le_one_of_le₀ hn.le (by positivity)

theorem gal_rootOfUnityChar (g : PadicAbsoluteGaloisGroup₂ p) (a : ℚ_[p]) : g (ee z a) = ee z (chi g * a) := by
  obtain ⟨n, hn⟩ := exists_prime_pow_torsion z a
  refine (cyclotomicCharacter.spec p g.toRingEquiv _ hn).trans ?_
  change _ ^ ((chi g).toZModPow n).val = _
  obtain ⟨c, hc⟩ : (p : ℤ_[p]) ^ n ∣ chi g - ((chi g).toZModPow n).val := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  generalize ((chi g).toZModPow n).val = m at hc
  rw [rootOfUnityChar_pow, rootOfUnityChar_eq_one_iff] at hn
  rw [sub_eq_iff_eq_add.1 hc]
  push_cast at hn ⊢
  rw [add_mul, AddChar.map_add_eq_mul, (rootOfUnityChar_eq_one_iff z (a := _ * _ * a)).2, one_mul, rootOfUnityChar_pow]
  rw [mul_right_comm, norm_mul]
  exact mul_le_one₀ hn (norm_nonneg _) c.2

theorem isPrimitiveRoot_ee_inv_prime_pow (n : ℕ) : IsPrimitiveRoot (ee z ((p : ℚ_[p]) ^ (n + 1))⁻¹) (p ^ (n + 1)) := by
  have := hp.out.ne_zero
  refine prim_of (by simp [rootOfUnityChar_pow, this, rootOfUnityChar_eq_one_iff]) ?_
  rw [rootOfUnityChar_pow, Ne, rootOfUnityChar_eq_one_iff]
  simp [pow_succ', this, hp.out.one_lt]

theorem exists_zetaFlat (a : ℚ_[p]) : ∃ x : Fl p, ∀ n, ((rt n x).untilt : ℂ_[p]) = algebraMap _ _ (ee z (a / p ^ n)) :=
  exists_seq _ (fun n => (exists_prime_pow_torsion z _).elim fun _ h => (norm_root (NeZero.ne _) h).le) fun n => by
    have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    rw [rootOfUnityChar_pow]; congr 1; field_simp; ring

def zetaFlat : AddChar ℚ_[p] (Fl p) where
  toFun a := (exists_zetaFlat z a).choose
  map_zero_eq_one' := tilt_ext_untilt_rt fun n => Subtype.ext (((exists_zetaFlat z 0).choose_spec n).trans (by simp))
  map_add_eq_mul' a b := tilt_ext_untilt_rt fun n => Subtype.ext (by
    rw [map_mul, map_mul, MulMemClass.coe_mul, (exists_zetaFlat z a).choose_spec n, (exists_zetaFlat z b).choose_spec n,
      (exists_zetaFlat z (a + b)).choose_spec n, add_div, AddChar.map_add_eq_mul, map_mul])

theorem untilt_rt_zetaFlat (a : ℚ_[p]) (n : ℕ) : ((rt n (zetaFlat z a)).untilt : ℂ_[p]) = algebraMap _ _ (ee z (a / p ^ n)) :=
  (exists_zetaFlat z a).choose_spec n

theorem untilt_zetaFlat (a : ℚ_[p]) : ((zetaFlat z a).untilt : ℂ_[p]) = algebraMap _ _ (ee z a) := by
  simpa only [pow_zero, div_one, tiltRoot_zero] using untilt_rt_zetaFlat z a 0

def zeta : AddChar ℚ_[p] (Cfl p) := (algebraMap (Fl p) (Cfl p)).toMonoidHom.compAddChar (zetaFlat z)

theorem zeta_apply (a : ℚ_[p]) : zeta z a = algebraMap _ _ (zetaFlat z a) := rfl

theorem zeta_pow (a : ℚ_[p]) (n : ℕ) : zeta z a ^ n = zeta z (n * a) := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

@[simp] theorem norm_zeta (a : ℚ_[p]) : ‖zeta z a‖ = 1 := by
  rw [zeta_apply, norm_algebraMap_tilt, nF, untilt_zetaFlat]
  exact (PadicComplex.norm_extends _ _).trans ((exists_prime_pow_torsion z _).elim fun _ h => norm_root (NeZero.ne _) h)

theorem σF_zetaFlat (g : PadicAbsoluteGaloisGroup₂ p) (a : ℚ_[p]) : σF g (zetaFlat z a) = zetaFlat z (chi g * a) := tilt_ext_untilt_rt fun n => Subtype.ext (by
  rw [rt_galois_comm, untilt_σF, untilt_rt_zetaFlat, mul_div_assoc, ← gal_rootOfUnityChar]
  exact (congrArg (σC g) (untilt_rt_zetaFlat z a n)).trans (σC_coe _ _))

theorem smul_zeta {w : Weil p} (h : deg w = 0) (a : ℚ_[p]) : w • zeta z a = zeta z ((cyc w : ℤ_[p]) * a) := by
  rw [zeta_apply, smul_algebraMap_of_deg_eq_zero h, σF_zetaFlat]; rfl

variable (p) in
def rho : ℝ := (p : ℝ)⁻¹ ^ ((p : ℝ) / (p - 1))

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
theorem p_pos : (0 : ℝ) < p := one_pos.trans one_lt_p
theorem rho_pos : 0 < rho p := Real.rpow_pos_of_pos prime_inv_pos _
theorem rho_lt : rho p < 1 := Real.rpow_lt_one prime_inv_pos.le prime_inv_lt_one (div_pos p_pos (sub_pos.2 one_lt_p))

theorem norm_zeta_sub_one {a : ℚ_[p]} (a0 : a ≠ 0) : ‖zeta z a - 1‖ = rho p ^ ‖a‖⁻¹ := by
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have p1 := p_pos (p := p)
  let f (a : ℚ_[p]) := ‖zeta z a - 1‖ ^ ‖a‖
  suffices f a = rho p by rw [← this, Real.rpow_rpow_inv (norm_nonneg _) (norm_ne_zero_iff.2 a0)]
  have s (a : ℚ_[p]) : f (p * a) = f a := by
    have : zeta z (p * a) - 1 = (zeta z a - 1) ^ p := by rw [sub_pow_char, zeta_pow, one_pow]
    simp only [f]
    rw [this, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _), norm_mul, Padic.norm_p, mul_inv_cancel_left₀ p1.ne']
  have t (n : ℤ) : f (p ^ n * a) = f a := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← s (p ^ (n : ℤ) * a), zpow_add_one₀ p0]; congr 1; ring
    | pred n ih => rw [← ih, ← s, zpow_sub_one₀ p0]; congr 1; field_simp
  rw [← t (-a.valuation - 1)]
  have nb : ‖(p : ℚ_[p]) ^ (-a.valuation - 1) * a‖ = p := by
    rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation a0, ← zpow_add₀ p1.ne']; simp
  generalize (p : ℚ_[p]) ^ (-a.valuation - 1) * a = b at nb
  have u (c : ℚ_[p]) : (zetaFlat z c).untilt = 1 ↔ ‖c‖ ≤ 1 := by
    rw [Subtype.ext_iff, untilt_zetaFlat, OneMemClass.coe_one, map_eq_one_iff _ (RingHom.injective _), rootOfUnityChar_eq_one_iff]
  have := tiltNorm_sub_one_pow_eq_norm_p (zetaFlat z b) (by rw [← AddChar.map_nsmul_eq_pow, u]; simp [nb, hp.out.ne_zero])
    (by rw [Ne, u, nb]; exact one_lt_p.not_ge)
  rw [← norm_algebraMap_tilt, map_sub, map_one, ← zeta_apply, np] at this
  rw [rho, ← this, ← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_pred hp.out.pos,
    mul_div_cancel₀ _ (sub_pos.2 (one_lt_p (p := p))).ne', ← nb]

end
end ArtinSoluble.L.Blk.Tilt
