import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.ThetaDecay
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.KuhnCycle
open Cones MeasureTheory Matrix NumberField NumberField.Units Function
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Φ : Fin (n + 1) → K →+* ℂ) (e e' : Fin (n + 1) → ℕ)

def nu (x : K) (σ : Fin (n + 1)) : ℝ := ‖Φ σ x‖ ^ 2
def em : K →+ Fin (n + 1) → ℂ := (RingHom.pi Φ).toAddMonoidHom
@[simp] theorem em_apply (x σ) : em Φ x σ = Φ σ x := rfl

theorem nu_mul (x y) : nu Φ (x * y) = nu Φ x * nu Φ y := by ext; simp [nu, mul_pow]
theorem nu_pos (x : Kˣ) : nu Φ x ∈ orth _ := fun _ => pow_pos (by simp) 2
theorem nu_tors (ζ : torsion K) : nu Φ ζ.1 = 1 := funext fun σ => (congrArg (· ^ 2) ((mem_torsion K).1 ζ.2 (.mk (Φ σ)))).trans (one_pow 2)

theorem invMon_mul (x y) : invMon Φ e e' (x * y) = invMon Φ e e' x * invMon Φ e e' y := by
  simp only [invMon, ← Finset.prod_mul_distrib, _root_.map_mul, star_mul', mul_pow, mul_div_mul_comm]

theorem thetaTerm_eq₂ (h x) : tm e (e + e' + 1) h (em Φ x) =
    invMon Φ e e' x * ∏ σ, nu Φ x σ * (Real.exp (-(nu Φ x σ * h σ)) * ((nu Φ x σ * h σ : ℝ) : ℂ) ^ e σ) := by
  rw [invMon, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  by_cases z : Φ σ x = 0; · simp [z]
  simp only [nu, em_apply, Pi.add_apply, Pi.one_apply, Complex.star_def]; push_cast
  rw [← Complex.mul_conj']; field_simp; ring

def un : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
@[simp] theorem coe_integerUnit (γ : (𝓞 K)ˣ) : (un γ : K) = γ := rfl

theorem valuation_integerUnit_eq_one (γ : (𝓞 K)ˣ) (v : Pl K) : v.valuation K γ = 1 :=
  v.valuation_eq_one_iff_notMem.2 (Ideal.notMem_of_isUnit _ γ.isUnit)

theorem exists_integerUnit_eq {x : Kˣ} (h : x ∈ UnitsAt .univ) : ∃ γ, un γ = x := by
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K) fun v : Pl K => (h v trivial).le
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K (x⁻¹).val fun v : Pl K => (inv_mem h v trivial).le
  exact ⟨.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by simp [ha, hb])), Units.ext ha⟩

theorem scale {F : Type} [RCLike F] (g : Fin n → ℝ → F) {c : Fin n → ℝ} (hc : c ∈ orth _) :
    ∫ h in orth _, ∏ σ, c σ • g σ (c σ * h σ) = ∏ σ, ∫ t in Set.Ioi 0, g σ t := by
  rw [orth_eq, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod fun σ t => c σ • g σ (c σ * t)]
  exact Finset.prod_congr rfl fun σ _ => by rw [integral_smul, integral_comp_mul_left_Ioi _ _ (hc σ), mul_zero, smul_inv_smul₀ (hc σ).ne']

variable {Φ} (hΦ : Bijective (Sum.elim Φ fun i => ComplexEmbedding.conjugate (Φ i)))
include hΦ

theorem prod_nu (x : K) : ∏ σ, nu Φ x σ = (|Algebra.norm ℚ x| : ℚ) := by
  have := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [← (RingHom.equivRatAlgHom (R := K) (S := ℂ)).prod_comp, ← hΦ.prod_comp] at this
  simpa [nu, sq, Finset.prod_mul_distrib] using this.symm

theorem mk_surj : Surjective fun σ => InfinitePlace.mk (Φ σ) := fun w => by
  obtain ⟨σ | σ, h⟩ := hΦ.2 w.embedding <;> exact ⟨σ, by simpa using congrArg InfinitePlace.mk h⟩

theorem exists_units : ∃ (η : (Fin n → ℤ) → (𝓞 K)ˣ) (u : _), (∀ a b, η (a + b) = η a * η b) ∧
    (Bijective fun a : torsion K × _ => a.1 * η a.2) ∧ LinearIndependent ℝ (vecCons 1 u) ∧ ∀ m, nu Φ (η m) = unit u m := by
  obtain rfl : n = rank K := by
    rw [Units.rank, ← Fintype.card_of_bijective ⟨fun a b h => (InfinitePlace.mk_eq_iff.1 h).elim
      (fun h => Sum.inl_injective (hΦ.1 (by exact h))) fun h => (Sum.inr_ne_inl (@hΦ.1 (.inr a) (.inl b) h)).elim, mk_surj hΦ⟩]
    simp
  have z : ∀ γ : (𝓞 K)ˣ, ∑ σ, (nu Φ γ σ).log = 0 := fun γ => by
    rw [← Real.log_prod (f := nu Φ γ) fun σ _ => (nu_pos Φ (un γ) σ).ne', prod_nu hΦ, NumberField.Units.norm]; simp
  refine ⟨fun m => ∏ j, fundSystem K j ^ m j, fun j σ => (nu Φ (fundSystem K j) σ).log, by simp [_root_.zpow_add, Finset.prod_mul_distrib],
    (bijective_iff_existsUnique _).2 fun x => by simpa only [eq_comm] using exist_unique_eq_mul_prod K x,
    linearIndependent_finCons.2 ⟨Fintype.linearIndependent_iff.2 fun c h =>
      Fintype.linearIndependent_iff.1 (isMaxRank_fundSystem K) c (funext fun w => ?_), fun h => ?_⟩, fun m => funext fun σ => ?_⟩
  · obtain ⟨σ, k⟩ := mk_surj hΦ w.1
    simpa [nu, ← k, mul_left_comm (c _), ← Finset.mul_sum] using congrFun h σ
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    have := congrArg (∑ σ, · σ) hc.symm
    simp only [Finset.sum_apply] at this
    rw [Finset.sum_comm] at this
    simp [← Finset.mul_sum, z, Nat.cast_add_one_ne_zero] at this
  · rw [Cones.unit, Real.exp_sum, nu, ← coe_integerUnit, map_prod, Units.coe_prod, map_prod, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.log_zpow, Real.exp_log (zpow_pos (by exact nu_pos Φ (un _) σ) _)]
    simp [nu, sq, mul_zpow]

variable {η : (Fin n → ℤ) → (𝓞 K)ˣ} {u : Fin n → Fin (n + 1) → ℝ} (ind : LinearIndependent ℝ (vecCons 1 u))
  (hη : ∀ m, nu Φ (η m) = unit u m) {Cn : Set (Pl K)} {φ : K × UnitsAt Cn → ℂ}
include ind hη

theorem isHecke (bij : Bijective fun a : torsion K × _ => a.1 * η a.2) {ε} (H : Unfolds u ε) (adm : Adm (em Φ) (transform Cn φ))
    (inv : ∀ (γ : (𝓞 K)ˣ) x, invMon Φ e e' γ * transform Cn φ (γ * x) = transform Cn φ x) :
    IsHecke Cn Φ e e' φ ((∏ σ, ((e σ).factorial : ℂ))⁻¹ *
      ((ε : ℤ) / Nat.card (torsion K) * kuhnInt u (theta (em Φ) e (e + e' + 1) (transform Cn φ)))) := by
  unfold IsHecke
  generalize transform Cn φ = f at *
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable Kˣ := Units.val_injective.countable
  let Q := Kˣ ⧸ UnitsAt (Set.univ : Set (Pl K))
  have : Countable Q := Quotient.countable
  obtain ⟨c, hc⟩ := adm.sum
  obtain ⟨N, hN⟩ := Finite.exists_le e'
  refine ⟨fun s => (∏ σ, (Complex.Gamma (e σ + s + 1))⁻¹) * ((ε : ℤ) / Nat.card (torsion K) *
    kuhnInt u fun h => theta (em Φ) e (e + e' + 1) f h * Complex.exp (s * (∑ σ, (h σ).log : ℝ))), ?_,
    by simp [Complex.Gamma_nat_eq_factorial], c + N, fun s hs => ?_⟩
  · have a := fun π => (adm.mellin e (e + e' + 1) (V := vertices u (0, π)) fun _ _ => Real.exp_pos _).2
    exact (Differentiable.fun_finset_prod fun σ _ => Complex.differentiable_one_div_Gamma.comp (f := fun s : ℂ => e σ + s + 1) (by fun_prop)).mul
      ((Differentiable.fun_sum fun π _ => ((a π).const_mul _).const_mul _).const_mul _)
  let b (x : K) := f x * invMon Φ e e' x * ((|Algebra.norm ℚ x| : ℚ) : ℂ) ^ (-s)
  have nm : ∀ (γ : (𝓞 K)ˣ) (x : K), |Algebra.norm ℚ (γ * x)| = |Algebra.norm ℚ x| := fun γ x => by
    rw [_root_.map_mul, abs_mul, NumberField.Units.norm, one_mul]
  have bi : ∀ (γ : (𝓞 K)ˣ) x, b (γ * x) = b x := fun γ x => by simp only [b, nm, invMon_mul]; rw [← inv γ x]; ring
  have cp : ∀ {t : ℝ}, 0 < t → ∀ s : ℂ, (t : ℂ) ^ s = Complex.exp (s * t.log) := fun h s => by
    rw [Complex.cpow_def_of_ne_zero (by simpa using h.ne'), Complex.ofReal_log h.le, mul_comm]
  have be : ∀ x : Kˣ, b x = f x * (invMon Φ e e' x * ∏ σ, Complex.exp (-s * (nu Φ x σ).log)) := fun x => by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Real.log_prod fun σ _ => (nu_pos Φ x σ).ne',
      ← cp (Finset.prod_pos fun σ _ => nu_pos Φ x σ), prod_nu hΦ, ← mul_assoc]; rfl
  have mk : ∀ γ (q : Q), QuotientGroup.mk (un γ * q.out) = q := fun γ q => by
    rw [mul_comm, QuotientGroup.mk_mul_of_mem _ (by exact fun v _ => valuation_integerUnit_eq_one γ v), QuotientGroup.out_eq']
  have sm : Summable fun q : Q => ‖b q.out‖ := by
    obtain ⟨C, C0, hC⟩ := exists_reduce ind
    choose m hm using fun q : Q => hC _ (nu_pos Φ q.out)
    let r (σ) : ℝ := e' σ - (e σ + 1 : ℕ) + -(2 * s.re)
    have c0 := c.cast_nonneg (α := ℝ)
    have hr : ∀ σ, r σ ≤ -c := fun σ => by
      simp only [r]; linarith [(Nat.cast_le (α := ℝ)).2 (hN σ), (e σ + 1).cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]
    have r0 : ∀ σ, r σ ≤ 0 := fun σ => by linarith [hr σ]
    refine (((hc (∑ σ, r σ) (by rw [Fin.sum_univ_succ]; exact add_le_of_le_of_nonpos (hr _) (Finset.sum_nonpos fun _ _ => r0 _))).div_const
      (C ^ ∑ σ, r σ)).comp_injective (Units.val_injective.comp (LeftInverse.injective fun q => mk (η (m q)) q))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun q => ?_
    have k : ∀ σ τ, nu Φ (un (η (m q)) * q.out).val σ ≤ C ^ 2 * nu Φ (un (η (m q)) * q.out).val τ := by simpa [nu_mul, hη] using hm q
    rw [← bi (η (m q)), ← coe_integerUnit, ← Units.val_mul]
    simp only [Function.comp]
    generalize un (η (m q)) * q.out = x at k
    have p : ∀ σ, 0 < ‖Φ σ x‖ := by simp
    have p' := div_pos ((p 0).trans_le (norm_le_pi_norm (em Φ x) 0)) C0
    rw [be, norm_mul, invMon, ← Finset.prod_mul_distrib, norm_prod, mul_div_assoc, ← Real.div_rpow (norm_nonneg _) C0.le, Real.rpow_sum_of_pos p']
    gcongr with σ
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (y := ‖Φ σ x‖) p' ((div_le_iff₀' C0).2 ((pi_norm_le_iff_of_nonempty _).2
      fun τ => le_of_sq_le_sq (by rw [mul_pow]; exact k τ σ) (by positivity))) (r0 σ))
    simp only [r, Real.rpow_add (p σ), Real.rpow_sub (p σ), Real.rpow_natCast]
    simp [Real.rpow_def_of_pos (p σ), Complex.norm_exp, nu]; ring
  have s0 : ∀ σ, 0 < (e σ + s + 1).re := fun σ => by have : 0 < s.re := hs.trans_le' (by positivity); simp; positivity
  let g (σ) (t : ℝ) : ℂ := Real.exp (-t) * (t : ℂ) ^ (e σ + s + 1 - 1)
  let F (x : K) (h : Fin (n + 1) → ℝ) := b x * ∏ σ, nu Φ x σ • g σ (nu Φ x σ * h σ)
  have s2 : Summable fun q : torsion K × Q => ‖b q.2.out‖ := (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun _ => sm, .of_finite⟩
  have key := H (fun q : torsion K × Q => F q.2.out) (fun q => Integrable.const_mul (by
      rw [orth_eq, volume_pi, Measure.restrict_pi_pi]
      exact Integrable.fintype_prod fun σ => Integrable.smul (nu Φ q.2.out σ) ((integrableOn_Ioi_comp_mul_left_iff (g σ) 0 (nu_pos Φ q.2.out σ)).2
        (by rw [mul_zero]; exact Complex.GammaIntegral_convergent (s0 σ)))) _)
    ((s2.mul_right (∏ σ, ∫ t in Set.Ioi 0, ‖g σ t‖)).congr fun q => by
      rw [← scale _ (nu_pos Φ q.2.out), ← integral_const_mul]
      simp only [F, norm_mul (b _), norm_prod, norm_smul, Real.norm_of_nonneg (nu_pos Φ q.2.out _).le]; rfl)
  have int : ∀ x : Kˣ, ∫ h in orth _, F x h = b x * ∏ σ, Complex.Gamma (e σ + s + 1) := fun x => by
    simp only [F, integral_const_mul, scale g (nu_pos Φ x), Complex.Gamma_eq_integral (s0 _)]; rfl
  simp only [int, tsum_mul_right, s2.of_norm.tsum_prod, tsum_const, nsmul_eq_mul] at key
  refine sm.of_norm.hasSum_iff.2 ?_
  beta_reduce
  rw [Eq.trans (a := kuhnInt u fun h => theta (em Φ) e (e + e' + 1) f h * Complex.exp (s * (∑ σ, (h σ).log : ℝ))) ?_ key, Finset.prod_inv_distrib]
  · have := Finset.univ.prod_ne_zero_iff.2 fun σ _ => Complex.Gamma_ne_zero_of_re_pos (s0 σ)
    have : (Nat.card (torsion K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> field_simp
  refine Finset.sum_congr rfl fun π _ => congrArg _ (congrArg _ (setIntegral_congr_fun measurable_orth fun t ht => ?_))
  have pos := cone_pos (V := vertices u (0, π)) (fun _ _ => Real.exp_pos _) ht
  beta_reduce
  generalize t ᵥ* vertices u (0, π) = h at pos
  have tF : ∀ x : Kˣ, f x * tm e (e + e' + 1) h (em Φ x) * Complex.exp (s * (∑ σ, (h σ).log : ℝ)) = F x h := fun x => by
    simp only [F, be, thetaTerm_eq₂, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun σ _ => ?_))
    have p := mul_pos (nu_pos Φ x σ) (pos σ)
    simp only [g, add_sub_cancel_right]
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 p.ne'), Complex.cpow_natCast, cp p, Real.log_mul (nu_pos Φ x σ).ne' (pos σ).ne',
      Complex.ofReal_add, mul_add, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.real_smul]
    field_simp
  have inj : Injective fun a : (torsion K × Q) × _ => un (K := K) (a.1.1.1 * η a.2) * a.1.2.out := by
    rintro ⟨⟨a, q⟩, m⟩ ⟨⟨a', q'⟩, m'⟩ k
    obtain rfl : q = q' := (mk _ _).symm.trans ((congrArg QuotientGroup.mk k).trans (mk _ _))
    simpa using @bij.1 (a, m) (a', m') (Units.map_injective (by exact RingOfIntegers.coe_injective) (mul_right_cancel k))
  rw [theta, ← tsum_mul_right, ← (Units.val_injective.comp inj).tsum_eq]
  · refine tsum_congr fun a => (tF _).trans ?_
    rw [Units.val_mul, coe_integerUnit]
    simp only [F, bi, Finset.prod_smul, prod_nu hΦ, nm]
    simp only [NumberField.Units.coe_mul, nu_mul, nu_tors, Pi.one_apply, one_mul, hη, Pi.mul_apply, mul_assoc, mul_left_comm (unit u _ _)]
  · intro x hx
    lift x to Kˣ using Ne.isUnit (by rintro rfl; simp [adm.zero] at hx)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (UnitsAt .univ) x
    obtain ⟨a, ha⟩ := bij.2.exists.1 (exists_integerUnit_eq (inv_mem y.2))
    exact ⟨((a.1, x), a.2), congrArg Units.val (by dsimp only; rw [ha, hy]; simp)⟩

end ArtinSoluble.C.Zeta.Flip.KuhnCycle
