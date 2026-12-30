import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.LegendreRelation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.QuadraticLattices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.Jets

noncomputable section
open Filter Topology PowerSeries Function MeasureTheory
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.Kron
open Loc EllipticFunctions
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]} {φ : k → ℤ}

local instance instCountable_artinConjecture : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ)

theorem eisensteinKronecker_eq_integral (σ : k →+* ℂ) (ϕ r j) : ek σ ϕ r j = ∫ t in .Ioi 0, ∑' l, ϕ l * heatKernelTerm r j t (σ l) :=
  congrArg _ (funext fun t => tsum_congr fun l => by unfold heatKernelTerm; ring)

theorem pow_mul_ek_eq_pow_mul_ek_scaled (σ : k →+* ℂ) (ϕ r j) {q : ℕ} (q0 : q ≠ 0) : q ^ (r + 1) * ek σ ϕ r j = q ^ j * ek σ (fun l => ϕ (q * l)) r j := by
  rw [eisensteinKronecker_eq_integral, eisensteinKronecker_eq_integral]
  conv_rhs => rw [← mul_zero ((q : ℝ) ^ 2), ← (eq_inv_smul_iff₀ (by positivity)).1 (integral_comp_mul_left_Ioi _ 0 (b := (q : ℝ) ^ 2) (by positivity))]
  simp only [Complex.real_smul, ← integral_const_mul, ← tsum_mul_left]
  refine congrArg _ (funext fun t => ((Equiv.mulLeft₀ (q : k) (Nat.cast_ne_zero.2 q0)).tsum_eq _).symm.trans (tsum_congr fun l => ?_))
  simp [heatKernelTerm]; ring_nf

theorem ball_cc (n a) : IsLocallyConstant (EllipticFunctions.ball n a : Q2 p → ℂ) ∧ HasCompactSupport (EllipticFunctions.ball n a : Q2 p → ℂ) := by
  have : ProperSpace (Q2 p) := FiniteDimensional.proper ℚ_[p] (Q2 p)
  refine ⟨?_, .intro (isCompact_closedBall a ((p : ℝ)⁻¹ ^ n)) fun x h => if_neg (mt mem_closedBall_iff_norm.2 h)⟩
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mp
    (LocallyConstant.charFn ℂ (IsUltrametricDist.isClopen_closedBall a (r := (p : ℝ)⁻¹ ^ n) (by simp [hp.1.ne_zero]))).2
  simp [EllipticFunctions.ball, LocallyConstant.coe_charFn, Set.indicator, dist_eq_norm]

theorem ball_congr {a b x y : Q2 p} (h : ‖x - a - (y - b)‖ ≤ 1) : (EllipticFunctions.ball 0 a x : ℂ) = EllipticFunctions.ball 0 b y := if_congr (by
  simpa only [mem_closedBall_iff_norm', sub_zero, pow_zero] using
    Set.ext_iff.1 (IsUltrametricDist.closedBall_eq_of_mem (mem_closedBall_iff_norm.2 h)).symm 0) rfl rfl

variable (p) in
def bdd : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧ where
  carrier := {g | EllipticFunctions.Bdd g}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨max A B, SeriesBoundedBy.add (fun n => (a n).trans le_sup_left) fun n => (b n).trans le_sup_right⟩
  algebraMap_mem' c := ⟨‖c‖, fun n => by rw [← C_eq_algebraMap, coeff_C]; split_ifs <;> simp⟩

theorem expand_lead {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : S) (b : R) (e : ℕ → R) (j : ℕ) :
    ∃ g : ℕ → R, ∑ i ∈ .range (j + 1), (x + f b) ^ i * f (e i) = x ^ j * f (e j) + ∑ i ∈ .range j, x ^ i * f (g i) := by
  let P : Polynomial R := ∑ i ∈ .range (j + 1), (.X + .C b) ^ i * .C (e i)
  have := Polynomial.eval₂_eq_sum_range' f (p := P) (n := j + 1) (Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
    le_trans (by compute_degree!) (Finset.mem_range_succ_iff.1 hi))) x
  rw [Finset.sum_range_succ_comm, show P.coeff j = e j by
    simp +contextual [P, Finset.sum_range_succ, Polynomial.coeff_X_add_C_pow]
    exact Finset.sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]] at this
  exact ⟨P.coeff, by simp only [mul_comm (x ^ _), ← this]; simp [P, Polynomial.eval₂_finset_sum, Polynomial.eval₂_pow]⟩

theorem exists_series (h : IsParam Q s Ω) (hφ : IsDiv p φ) : ∃ U, IsDefinedOverWitt U ∧ SeriesBoundedBy U 1 ∧ constantCoeff U = 1 ∧ EllipticFunctions.Bdd (der 𝔈 s U * U⁻¹) ∧
    ∀ j, ∃ g : ℕ → ℂ_[p]⟦X⟧, (∀ i, EllipticFunctions.Bdd (g i)) ∧ ∀ a r, Q.val1 s Ω φ (EllipticFunctions.ball 0 a) r j =
      jet 𝔈 s (Lam 𝔈 s ^ j * (der 𝔈 s U * U⁻¹) + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i) r a := by
  obtain ⟨ϕ, hϕ, D, hD⟩ : ∃ ϕ : k → ℂ, (∀ l, ϕ l = φ l * EllipticFunctions.ball 0 0 (Q.e l)) ∧ ∃ D : Mean (Q.emb s) ϕ, ¬ p ∣ Fintype.card D.I :=
    ⟨_, fun _ => rfl, exists_mean Q s hφ (ball_cc 0 0).1 (ball_cc 0 0).2⟩
  obtain ⟨L, hL, per⟩ := hφ.tame.per
  obtain ⟨d, hd, sub⟩ := away_comm (p := p) isLattice_OK.fg hL
  have zero : ∀ l ∈ away p L, ϕ l = 0 := fun l m => by simp [hϕ, (per l m).eq, hφ.origin]
  have off : ∀ x ∈ away p L, Off (Q.emb s) ϕ (Q.emb s x) := fun x m l ne e => ne (by
    rw [← map_add, _root_.map_eq_zero, add_eq_zero_iff_neg_eq] at e; exact zero _ (e ▸ neg_mem m))
  have per' : ∀ {x : k}, IsIntegral ℤ x → Periodic ϕ (d • x) := fun {x} i l => by
    rw [hϕ, hϕ, per _ (sub x ⟨0, i.nsmul _⟩), ball_congr (le_of_eq_of_le (congrArg _ (by rw [map_add]; abel)) (norm_int Q (i.nsmul d)) :
      ‖Q.e (l + d • x) - 0 - (Q.e l - 0)‖ ≤ 1)]
  have hm := hp.1.not_dvd_mul hD hd
  have poles : ∀ {f}, (∀ z, MeromorphicAt f z) → ∀ {ζ}, Poles Q s 1 ζ → (∀ z, Off (Q.emb s) ϕ z → AnalyticAt ℂ ζ z → AnalyticAt ℂ f z) →
      Poles Q s (Fintype.card D.I * d) f := fun m ζ pζ an => ⟨hm, m, fun z n => by
    have surj := mul_left_surjective₀ ((Nat.cast_ne_zero (R := k) (n := Fintype.card D.I * d)).2 fun e => hm (e ▸ dvd_zero p))
    by_cases o : Off (Q.emb s) ϕ z
    · obtain ⟨x, e, ne⟩ := surj.exists.1 (pζ.an z (mt (an z o) n))
      exact ⟨x, by simp [e], fun n i => ne n (by rw [mul_left_comm, ← nsmul_eq_mul]; exact i.nsmul _)⟩
    · obtain ⟨x, ne, e⟩ := surj.exists.1 (show ∃ l, ϕ l ≠ 0 ∧ z + Q.emb s l = 0 by simpa [Off] using o)
      refine ⟨-x, by simp [eq_neg_of_add_eq_zero_left e], fun n i => ne (zero _ ?_)⟩
      rw [← nsmul_eq_mul, mul_smul]; exact nsmul_mem (sub x ⟨n, show IsIntegral ℤ (p ^ n • x) by simpa using i⟩) _⟩
  obtain ⟨ζ, b, qζ, hb, rζ⟩ := h.exists_zeta
  choose E wE rE using fun j => h.rep (Fintype.card D.I * d) (fun z => D.ser (ζ z) j 0 z) ⟨by
    simp only [fun z => add_zero (ζ z) ▸ D.ser_add (ζ z) 0 j 0 z]
    exact poles (fun z => .fun_sum fun i _ => ((MeromorphicAt.const _ z).fun_mul ((qζ.mero z).fun_pow i)).fun_mul (D.ser_spec ..).1) qζ.1
      fun z o a => Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_const.fun_mul (a.fun_pow i)).fun_mul (D.analyticAt_kroneckerSeries o ..),
    fun x i z => (qζ.per _ (i.nsmul (Fintype.card D.I * d)) z).mono fun w e => by
      rw [← D.ser_per ((per' i).nsmul (Fintype.card D.I)) (ζ w)]; simp [mul_assoc] at e ⊢; rw [e]⟩
  have int : ∀ l, ∃ n : ℤ, ϕ l = n := fun l => ⟨φ l * EllipticFunctions.ball 0 0 (Q.e l), by simp [hϕ, EllipticFunctions.ball]⟩
  have sp := D.Θ_spec int (zero 0 (zero_mem _))
  have qΘ : ∀ n : ℤ, IsQuasi Q s (Fintype.card D.I * d) 0 (D.Θ ^ n) := fun n => ⟨poles (fun z => (sp z).1.zpow n) qζ.1 fun z o _ =>
    (Complex.analyticAt_iff_eventually_differentiableAt.2 ((D.off_nhds o).mono fun w o => HasDerivAt.differentiableAt ((sp w).2 o))).zpow (D.Θ_ne z),
    fun x i z => (D.off_gen z).mono fun w o => by
      rw [Pi.pow_apply _ _ w, ← D.Θ_per int (zero 0 (zero_mem _)) (per' i) o]; simp [mul_assoc]⟩
  obtain ⟨U, u1, u2, u3, rU⟩ := h.exists_unit (qΘ (-1)) (by simpa using qΘ 1) (by simp [D.Θ_zero])
  have dU := rU.deriv.unique (rU.mul ((EllipticFunctions.Rep.const (-1 : ℤ)).mul (rE 0))) h.ne
    ((D.off_nhds ((Q.emb s).map_zero ▸ off 0 (zero_mem _))).mono fun w o => HasDerivAt.deriv (((sp w).2 o).zpow (D.Θ_ne w) (-1)))
  replace dU : der 𝔈 s U * U⁻¹ = Ω⁻¹ • E 0 := by
    rw [eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq (by simp [u3]), smul_mul_assoc, inv_smul_eq_iff₀ h.ne, mul_comm]; simpa using dU.symm
  refine ⟨U, u1, u2, u3, dU ▸ (bdd p).smul_mem (wE 0).bdd _, fun j => ?_⟩
  obtain ⟨c, c0, hc⟩ : ∃ c : ℂ_[p], c ≠ 0 ∧ ∀ a b, Q.per Ω a b = c ^ b / Ω ^ a :=
    ⟨Q.ι (-(2 * π * Complex.I)) / Ω, by simp [h.ne], fun a b => by unfold Quad.per; ring⟩
  rw [hc, pow_one, pow_zero, div_one] at rζ
  have rF := Finset.sum_hom_rel (r := EllipticFunctions.Rep Q s Ω) (s := .range (j + 1)) (by simpa [Pi.zero_def] using EllipticFunctions.Rep.const (Q := Q) (s := s) (Ω := Ω) 0) fun i _ _ => EllipticFunctions.Rep.add <|
    ((EllipticFunctions.Rep.const (j.choose i)).mul (Finset.prod_hom_rel (r := EllipticFunctions.Rep Q s Ω) (s := .range i)
      (by simpa [Pi.one_def] using EllipticFunctions.Rep.const (Q := Q) (s := s) (Ω := Ω) 1) fun _ _ _ => rζ.mul)).mul (rE (j - i))
  obtain ⟨g, hg⟩ := expand_lead (bdd p).val.toRingHom (Lam 𝔈 s) (c • ⟨b, hb⟩) (fun i => (j.choose i * (c ^ j / c ^ i) / Ω) • ⟨_, (wE (j - i)).bdd⟩) j
  refine ⟨fun i => g i, fun i => (g i).2, fun a r => ?_⟩
  obtain ⟨-, L', hL', jets⟩ : EllipticFunctions.Rep Q s Ω (fun w => D.ser w j 0)
      ((Ω / c ^ j) • (Lam 𝔈 s ^ j * (der 𝔈 s U * U⁻¹) + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i)) := by
    refine (congrArg₂ (EllipticFunctions.Rep Q s Ω) ?_ (.trans ?_ (congrArg ((Ω / c ^ j) • ·) (hg.trans (by simp [dU, c0]))))).mp rF
    · ext w z; simpa using (D.ser_add (w - ζ z) (ζ z) j 0 z).symm
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_const, show c⁻¹ • Lam 𝔈 s + b = c⁻¹ • (Lam 𝔈 s + c • b) by simp [c0], smul_pow]
    simp [smul_smul]
    have := h.ne
    congr 1; field_simp
  obtain ⟨_, ⟨x, m, rfl⟩, lt⟩ := (dense Q (lat_inf hL hL')).exists_dist_lt a one_pos
  have e := (jets x (away_inf m).2).2 r
  rw [D.ser_iter (off x (away_inf m).1), j_smul, neg_pow Ω, map_mul, map_pow, map_neg, map_one, mul_assoc] at e
  have sh : ∀ l, φ l * EllipticFunctions.ball 0 a (Q.e l) = ϕ (l - x) := fun l => by
    rw [hϕ, (per x (away_inf m).1).sub_eq]
    exact congrArg _ (ball_congr (le_of_eq_of_le (by rw [dist_eq_norm', map_sub]; congr 1; abel) lt.le))
  have := h.ne
  rw [Quad.val1, funext sh, eisensteinKronecker_eq_integral, D.theta_integral_translate_eq_ser, mul_left_cancel₀ (by simp) e, hc, jet, jet, show tor 𝔈 s a = tor 𝔈 s (Q.e x) from
    (lev_eq_iff ..).2 ⟨a - Q.e x, (dist_eq_norm ..).ge.trans lt.le, by rw [← add_smul, add_sub_cancel]⟩]
  field_simp; ring

theorem exists_extend {F E X : Type} [Field F] [Field E] (ι : F →+* E) (l : (X → F) →ₗ[F] F) : ∃ e : (X → E) →ₗ[E] E, ∀ f, e (ι ∘ f) = ι (l f) := by
  let _ := ι.toAlgebra
  let b := Module.Free.chooseBasis F (X → F)
  have li : LinearIndependent E fun i => ι ∘ b i := linearIndependent_iff'.2 fun S c e i hi => (Module.forall_dual_apply_eq_zero_iff F _).1 fun t =>
    linearIndependent_iff'.1 b.linearIndependent S (t ∘ c) (funext fun x => by
      have k : ∀ y a, t (y * ι a) = t y * a := fun y a => by rw [mul_comm, mul_comm (t y)]; exact t.map_smul a y
      simpa [k] using congrArg (fun f => t (f x)) e) i hi
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 li)
  let e := Finsupp.linearCombination E (fun i => ι (l (b i))) ∘ₗ g
  refine ⟨e, LinearMap.congr_fun (b.ext (f₁ := e.restrictScalars F ∘ₗ (Algebra.linearMap F E).compLeft X) (f₂ := Algebra.linearMap F E ∘ₗ l) fun i => ?_)⟩
  change e (ι ∘ b i) = ι _
  simp [e, show g (ι ∘ b i) = .single i 1 by simpa using LinearMap.congr_fun hg (.single i 1)]

variable (Q s Ω) in
theorem exists_linear (hφ : IsDiv p φ) (r j) : ∃ e : (Q2 p → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    ∀ Ψ, IsLocallyConstant Ψ → HasCompactSupport Ψ → e (Q.ι ∘ Ψ) = Q.val1 s Ω φ Ψ r j := by
  obtain ⟨A, hA⟩ : ∃ A : (Q2 p → ℂ) →ₗ[ℂ] ℝ → k → ℂ, ∀ Ψ, A Ψ = fun t l => φ l * Ψ (Q.e l) * heatKernelTerm r j t (Q.emb s l) :=
    ⟨⟨⟨fun Ψ t l => φ l * Ψ (Q.e l) * heatKernelTerm r j t (Q.emb s l), fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp; ring⟩, fun _ => rfl⟩
  have add : ∀ {Ψ Ψ'}, (∀ t > 0, Summable (A Ψ t)) → (∀ t > 0, Summable (A Ψ' t)) → ∀ t > 0,
      HasSum (A (Ψ + Ψ') t) (∑' l, A Ψ t l + ∑' l, A Ψ' t l) := fun a b t h => by rw [map_add]; exact (a t h).hasSum.add (b t h).hasSum
  let W : Submodule ℂ (Q2 p → ℂ) :=
    { carrier := {Ψ | (∀ t > 0, Summable (A Ψ t)) ∧ IntegrableOn (fun t => ∑' l, A Ψ t l) (.Ioi 0) volume}
      zero_mem' := ⟨fun _ _ => by rw [map_zero]; exact summable_zero, by simp⟩
      add_mem' a b := ⟨fun t h => (add a.1 b.1 t h).summable,
        IntegrableOn.congr_fun (Integrable.add a.2 b.2) (fun t h => (add a.1 b.1 t h).tsum_eq.symm) measurableSet_Ioi⟩
      smul_mem' c _ a := ⟨fun t h => by rw [map_smul]; exact (a.1 t h).mul_left c, by simpa [tsum_mul_left, IntegrableOn] using a.2.const_mul c⟩ }
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := W) (V' := ℂ) ⟨⟨fun Ψ => ∫ t in .Ioi 0, ∑' l, A Ψ t l, fun a b =>
    (setIntegral_congr_fun measurableSet_Ioi fun t h => (add a.2.1 b.2.1 t h).tsum_eq).trans (integral_add a.2.2 b.2.2)⟩,
    by simp [tsum_mul_left, integral_const_mul]⟩
  obtain ⟨e, he⟩ := exists_extend Q.ι l
  refine ⟨Q.per Ω (r + 1) j • e, fun Ψ a b => congrArg (Q.per Ω (r + 1) j * ·) ((he Ψ).trans (congrArg _ ?_))⟩
  obtain ⟨x, y, -⟩ := (exists_mean Q s hφ a b).choose.theta_integral_eq_regularised_sum r j
  simpa [hA, eisensteinKronecker_eq_integral] using LinearMap.congr_fun hl ⟨Ψ, by rwa [hA], by rwa [hA]⟩

theorem val1_scale (n : ℕ) (a r j) : (p : ℂ_[p]) ^ (n * (r + 1)) * Q.val1 s Ω φ (EllipticFunctions.ball n (p ^ n * a)) r j =
    (p : ℂ_[p]) ^ (n * j) * Q.val1 s Ω (fun l => φ (p ^ n * l)) (EllipticFunctions.ball 0 a) r j := by
  have := congrArg Q.ι (pow_mul_ek_eq_pow_mul_ek_scaled (Q.emb s) (fun l => φ l * EllipticFunctions.ball n ((p : Q2 p) ^ n * a) (Q.e l)) r j (NeZero.ne (p ^ n)))
  have e : ∀ x : Q2 p, (EllipticFunctions.ball (p := p) n (p ^ n * a) (p ^ n * x) : ℂ) = EllipticFunctions.ball 0 a x := fun x => if_congr (by
    have := hp.1.pos
    rw [← mul_sub, norm_mul, norm_pow, norm_nat, Padic.norm_p, mul_le_iff_le_one_right (by positivity), pow_zero]) rfl rfl
  simp only [map_mul, map_pow, map_natCast, Nat.cast_pow, ← pow_mul, e] at this
  rw [Quad.val1, Quad.val1, mul_left_comm, this, mul_left_comm]

end ArtinSoluble.L.Op.Kron
