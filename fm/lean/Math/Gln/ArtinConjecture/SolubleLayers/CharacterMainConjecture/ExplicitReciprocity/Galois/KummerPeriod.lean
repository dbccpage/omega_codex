import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.KummerCocyclesLattice
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDefs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineLogarithm

noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Kummer
open P PadicHodge.G PadicHodge.W
open P.LogCris (IsOneModPFlat iC lam)
variable {p : ℕ} [hp : Fact p.Prime] {z : Roots p} {H : Subgroup (Γ p)} {r : ℕ → Qp p} {κ : Γ p → ℤ_[p]}

theorem norm_int (a : ℤ_[p]) : ‖algebraMap _ (Qp p) a‖ = ‖a‖ := norm_algebraMap' (Qp p) (a : ℚ_[p])

def thC : Acris p →+* ℂ_[p] := (thD p).comp (PeriodModulesAndTowers.PeriodRingRegularity.lam p)

theorem lam_iC_eq_aD (a : Ainf p) : PeriodModulesAndTowers.PeriodRingRegularity.lam p (iC p a) = aD p a := PeriodModulesAndTowers.PeriodRingRegularity.lam_cc (ac p a)
theorem theta_teichmuller_eq_untilt (x : Fl p) : thC (iC p (tm x)) = x.untilt := by rw [thC, RingHom.comp_apply, lam_iC_eq_aD, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂]

theorem norm_theta_acris_le_one (x : Acris p) : ‖thC x‖ ≤ 1 := not_lt.1 fun l => by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖(p : ℂ_[p])‖) l
  obtain ⟨r, d, h⟩ := PeriodModulesAndTowers.PeriodRingRegularity.lam_bdd 1 (x ^ n)
  have := congrArg (‖thD p ·‖) h
  simp only [pow_one, map_mul, map_add, thetaBdR_xi, zero_mul, add_zero, map_natCast, map_pow, norm_mul, norm_pow] at this
  rw [div_lt_iff₀' (norm_pos_iff.2 (NeZero.ne _))] at hn
  exact hn.not_ge (this.trans_le (by rw [thetaBdR_ainfToBdRPlus]; exact nOC _))

theorem tendsto_theta_lam {x : Fl p} (h : IsOneModPFlat x) : Tendsto (fun n => ((x.untilt : ℂ_[p]) ^ p ^ n - 1) / p ^ n) atTop (𝓝 (thC (lam x))) := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast toPadicComplex₂, norm_toCp_eq]; exact Log.norm_p_lt
  refine (tendsto_add_atTop_iff_nat 2).1 (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1)))
  obtain ⟨d, hd⟩ := h.ex n
  have := congrArg thC hd
  simp only [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, map_one, theta_teichmuller_eq_untilt, map_natCast] at this
  have p0 : (p : ℂ_[p]) ^ (n + 2) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine le_of_eq_of_le (congrArg _ ?_) (Phase.nmul (norm_theta_acris_le_one ((p : Acris p) * d)) (norm_pow (p : ℂ_[p]) n).le)
  rw [div_sub' p0, div_eq_iff p0, map_mul, map_natCast]; linear_combination this

theorem lam_φ {x : Fl p} (h : IsOneModPFlat x) : φB (cB (lam x)) = p * cB (lam x) := by
  have := h.ex.map (extA good_φ)
  rw [map_pow, ainfExtension_algebraMap_of_good, frobenius_teichmuller_ainf] at this
  refine (extendBcris_acrisToBcris _ _).trans ((congrArg cB (((h.pow p).eq this).symm.trans (P.LogCris.lam_pow h p))).trans ?_)
  rw [map_mul, map_natCast]

theorem exists_tilt (h : ∀ n, r (n + 1) ^ p = r n) (h0 : ‖r 0‖ = 1) : ∃ x : Fl p, ∀ n, ((rt n x).untilt : ℂ_[p]) = r n := by
  have : ∀ n, toPadicComplex₂ (r n) ∈ PadicComplexInt p := fun n => (mem_padicComplexInt_iff_norm_le_one₃ _).2 <| by
    rw [norm_toCp_eq, ← pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ n)), ← norm_pow, root_pow h, h0]
  exact (ex_seq (fun n => ⟨_, this n⟩) fun n => Subtype.ext ((map_pow toPadicComplex₂ _ _).symm.trans (congrArg _ (h n)))).imp
    fun x h n => congrArg Subtype.val (h n)

variable (z) in
theorem zeta_spec (n : ℕ) : ((rt n (ExponentialPeriods.zeta z)).untilt : ℂ_[p]) = z.ζ n := by
  obtain ⟨x, hx⟩ := exists_tilt (isKummerCocycle_rootOfUnity (H := ⊤) z).root (by simp [ζ_zero])
  obtain ⟨e, ⟨h, k⟩, eq⟩ : ∃ e : ℕ → Fl p, ((∀ n, e (n + 1) ^ p = e n) ∧ ∀ n, ((e n).untilt : ℂ_[p]) = z.ζ n) ∧ e 0 = ExponentialPeriods.zeta z :=
    ⟨_, forall_and.1 (Classical.epsilon_spec (p := fun e : ℕ → Fl p => ∀ n, e (n + 1) ^ p = e n ∧ ((e n).untilt : ℂ_[p]) = z.ζ n)
      ⟨(rt · x), fun n => ⟨tiltRoot_succ_pow n x, hx n⟩⟩), rfl⟩
  have : e n ^ p ^ n = e 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, h, ih]
  rw [← eq, ← this, tiltRoot_apply_pow, k]

variable (z) in
theorem zeta_one : (ExponentialPeriods.zeta z).untilt = 1 := Subtype.ext ((zeta_spec z 0).trans (by rw [ζ_zero]; rfl))

variable (z) in
theorem mu_associated : Associated (aD p (tm (ExponentialPeriods.zeta z) - 1)) (xiBdRPlus p) := by
  have e : rt 1 (ExponentialPeriods.zeta z) ^ p = ExponentialPeriods.zeta z := tiltRoot_succ_pow 0 _
  have n : ((rt 1 (ExponentialPeriods.zeta z)).untilt : ℂ_[p]) ≠ 1 := fun e =>
    (prim z 1).ne_one (by simpa using hp.1.one_lt) (toPadicComplex₂.injective ((zeta_spec z 1).symm.trans e))
  rw [← e, ← tm_sub_one_mul_xt, map_mul]
  refine (associated_unit_mul_left _ _ ((PadicHodge.G.D_unit _).2 ?_)).trans ((associated_xt_xi (by rw [e, zeta_one]) fun e => n (congrArg Subtype.val e)).map (aD p))
  rwa [map_sub, map_sub, map_one, map_one, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, sub_ne_zero]

theorem IsKummerCocycle₂.sm (h : IsKummerCocycle₂ z H r κ) {x : Fl p} (hx : (x.untilt : ℂ_[p]) = r 0) : IsOneModPFlat x := by
  refine P.LogCris.small_iff_norm_sub_one_le.2 (Phase.nle (untilt_sub x 1) ?_)
  rw [map_one, hx]; exact le_of_lt (nr_iff.2 h.near)

theorem IsKummerCocycle₂.lam_σ (h : IsKummerCocycle₂ z H r κ) {x : Fl p} (hx : ∀ n, ((rt n x).untilt : ℂ_[p]) = r n) {g : Γ p} (hg : g ∈ H) :
    σB g (cB (lam x)) = cB (lam x) + algebraMap _ _ (κ g) * cB (lam (ExponentialPeriods.zeta z)) := by
  have sm : IsOneModPFlat x := h.sm (hx 0)
  obtain ⟨e, he⟩ := (fl1.dvd x (σF g x)).2 (tiltNorm_galois₃ g x).le
  have k : ∀ k, (rt k e).untilt = (rt k (ExponentialPeriods.zeta z)).untilt ^ (PadicInt.toZModPow k (κ g)).val := fun k => Subtype.ext <| by
    have r0 : r k ≠ 0 := fun e => by
      have := h.near.trans Log.norm_p_lt
      rw [← root_pow h.root k, e, zero_pow (NeZero.ne _)] at this; simp at this
    have := congrArg (fun y => ((rt k y).untilt : ℂ_[p])) he
    simp only [rt_galois_comm, untilt_σF, map_mul] at this
    change σC g (rt k x).untilt = ((rt k x).untilt : ℂ_[p]) * (rt k e).untilt at this
    rw [hx, σC_coe, h.gal g hg, E_eq, mul_comm, PadicComplex.coe_eq, map_mul, map_pow] at this
    rw [SubmonoidClass.coe_pow, zeta_spec]
    exact mul_left_cancel₀ ((map_ne_zero toPadicComplex₂).2 r0) this.symm
  have := P.LogCris.lam_σ sm g
  rw [he, P.LogCris.lam_mul sm (P.LogCris.small_of_untilt_eq_one (by simpa only [tiltRoot_zero, zeta_one, one_pow] using k 0)), P.LogCris.lam_eq (zeta_one z) _ k] at this
  refine (extendBcris_acrisToBcris _ _).trans ((congrArg cB this).trans ?_)
  rw [map_add, map_mul]; rfl

variable (z) in
theorem exists_ratio : ∃ w : BdRPlus p, ‖thD p w‖ = 1 ∧ aD p (tm (ExponentialPeriods.zeta z) - 1) = w * PeriodModulesAndTowers.PeriodRingRegularity.lam p (lam (ExponentialPeriods.zeta z)) := by
  have sm := P.LogCris.small_of_untilt_eq_one (zeta_one z); have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨L, _, h, ⟨u, rfl⟩, e⟩ := P.LogCris.exL sm.dvd
  rw [← mul_geom_sum, mul_assoc] at e
  have u1 : ‖thC u.1‖ = 1 := le_antisymm (norm_theta_acris_le_one _) <| by
    simpa only [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one] using mul_le_of_le_one_right (norm_nonneg (thC u.1)) (norm_theta_acris_le_one u⁻¹.1)
  have S1 : ‖thC ((∑ i ∈ .range (p ^ 2), iC p (tm (ExponentialPeriods.zeta z)) ^ i) * u.1)‖ = ‖(p : ℂ_[p]) ^ 2‖ := by
    simp only [RingHom.map_mul, map_sum, RingHom.map_pow, theta_teichmuller_eq_untilt, zeta_one, norm_mul, u1]; simp
  generalize (∑ i ∈ .range (p ^ 2), iC p (tm (ExponentialPeriods.zeta z)) ^ i) * u = S at e S1
  have p0 : ‖(p : ℂ_[p]) ^ 2‖ ≠ 0 := norm_ne_zero_iff.2 (pow_ne_zero _ (NeZero.ne _))
  obtain ⟨w, hw⟩ := ((D_unit (PeriodModulesAndTowers.PeriodRingRegularity.lam p S)).2 (norm_ne_zero_iff.1 (S1.trans_ne p0))).dvd (a := (p : BdRPlus p) ^ 2)
  refine ⟨w, ?_, ((isUnit_p_bdRPlus (p := p)).pow 2).mul_left_cancel ?_⟩
  · have := congrArg (‖thD p ·‖) hw
    simp only [map_mul, norm_mul, map_pow, map_natCast] at this
    exact (mul_eq_left₀ (S1.trans_ne p0)).1 (S1.trans this).symm
  have := congrArg (PeriodModulesAndTowers.PeriodRingRegularity.lam p) e
  simp only [map_mul, map_pow, map_natCast, map_sub, map_one, lam_iC_eq_aD, sm.eq h] at this ⊢
  linear_combination (aD p (tm (ExponentialPeriods.zeta z)) - 1) * hw - w * this

variable (z) in
theorem exists_period : ∃ Ω : ℂ_[p], ‖Ω‖ = 1 ∧ ∀ {H r κ}, IsKummerCocycle₂ z H r κ →
    ∃ b ∈ BcrisFrobeniusInvariants p, ExponentialPeriods.Lead z 1 b (Ω * toPadicComplex₂ (padicLogarithm (r 0))) ∧ ∀ g ∈ H, cyc g • σD g b = b + κ g • 1 := by
  obtain ⟨w, w1, hw⟩ := exists_ratio z
  refine ⟨_, w1, fun {H r κ} h => ?_⟩
  obtain ⟨x, hx⟩ := exists_tilt h.root (Log.norm_eq_one (h.near.trans Log.norm_p_lt))
  have sm : IsOneModPFlat x := h.sm (hx 0)
  have t : IsUnit (cB (lam (ExponentialPeriods.zeta z))) := P.LogCris.lam_unit (zeta_one z) fun e => (prim z 1).ne_one (by simpa using hp.1.one_lt) <|
    toPadicComplex₂.injective ((zeta_spec z 1).symm.trans (by rw [e, map_one, map_one]; rfl))
  obtain ⟨b, hb⟩ := t.dvd (a := cB (lam x))
  refine ⟨_, Cris.mem_bcrisFrobeniusInvariants_iff.2 ⟨b, (t.map φB).mul_left_cancel ?_, rfl⟩, ⟨w * PeriodModulesAndTowers.PeriodRingRegularity.lam p (lam x), ?_, ?_⟩, fun g hg => ?_⟩
  · rw [← map_mul, ← hb, lam_φ sm, lam_φ (P.LogCris.small_of_untilt_eq_one (zeta_one z)), hb, mul_assoc]
  · have := congrArg (Cris.incl p) hb
    rw [map_mul, Cris.incl_acris_image_eq, Cris.incl_acris_image_eq] at this
    rw [pow_one, ExponentialPeriods.mu, hw, map_mul, map_mul, mul_assoc]; exact congrArg _ this.symm
  · have := tendsto_theta_lam sm
    rw [show (x.untilt : ℂ_[p]) = toPadicComplex₂ (r 0) from hx 0] at this
    rw [map_mul, toCp_padicLog_eq_lg (nr_iff.2 h.near)]
    have it : ∀ (u : ℂ_[p]) n, (fun z => (1 + z) ^ p - 1)^[n] (u - 1) = u ^ p ^ n - 1 := fun u n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, add_sub_cancel, ← pow_mul, pow_succ]
    simp only [ClassFieldsTheory.LA.lg, ClassFieldsTheory.LA.kg, it]
    exact congrArg _ this.limUnder_eq.symm
  · have e := congrArg (σB g) hb
    rw [map_mul, h.lam_σ hx hg, (isKummerCocycle_rootOfUnity z).lam_σ (zeta_spec z) hg, map_sub, map_one, hb] at e
    have : algebraMap _ _ (cyc g) * σB g b = b + algebraMap _ _ (κ g) := t.mul_left_cancel (by linear_combination -e)
    simpa only [map_mul, map_add, AlgHom.commutes, Cris.incl_σ, Algebra.smul_def, mul_one] using congrArg (Cris.incl p) this

theorem isExpAt {n : ℕ} {r : Fin n → ℕ → Qp p} {κ : Fin n → Γ p → ℤ_[p]} (h : ∀ j, IsKummerCocycle₂ z H (r j) (κ j)) {μ : Γ p → (Qp p)ˣ} {s : Γ p}
    (e : ∀ g ∈ H, (μ g : Qp p) = epsL g) (w : P.wt μ s = 1) (a : Fin n → Qp p) (h1 : ∑ j, s (padicLogarithm (r j 0)) * a j = 1)
    (h0 : ∀ g ∉ H, ∑ j, s (g (padicLogarithm (r j 0))) * a j = 0) :
    ∃ Ω, ‖Ω‖ = 1 ∧ IsExpAt z H μ s (fun g => ∑ j, a j * algebraMap _ _ (κ j g)) Ω := by
  obtain ⟨Ω, Ω1, per⟩ := exists_period z
  have : ∀ j, IsKummerCocycle₂ z (H.map (MulAut.conj s).toMonoidHom) (s ∘ r j) fun g => cyc s * κ j (s⁻¹ * g * s) := fun j => by
    refine ⟨fun n => by simp only [Function.comp_apply, ← map_pow, (h j).root], ?_, ?_⟩
    · rw [Function.comp_apply, ← map_one s, ← map_sub]; exact (spectralNorm_eq_of_equiv s _).symm.trans_lt (h j).near
    · rintro _ ⟨g, hg, rfl⟩ n
      simp [mul_assoc, (h j).gal g hg, gal_E]
  choose b be ld gal using fun j => per (this j)
  choose y hy th using ld
  have lead : ∀ a : Fin n → Qp p, ExponentialPeriods.Lead z 1 (∑ j, ExponentialPeriods.alg (a j) * b j) (Ω * toPadicComplex₂ (∑ j, s (padicLogarithm (r j 0)) * a j)) := fun a => by
    refine ⟨∑ j, fD p (a j) * y j, ?_, ?_⟩ <;> simp only [map_sum, Finset.mul_sum, map_mul] <;> refine Finset.sum_congr rfl fun j _ => ?_
    · rw [mul_left_comm, hy]; rfl
    · rw [th, thetaBdR_algClosureToBdRPlus, Function.comp_apply, padicLogarithm_galois (Log.norm_eq_one ((h j).near.trans Log.norm_p_lt)), PadicComplex.coe_eq]; ring
  obtain ⟨v, hv⟩ : ∃ v : ℤ_[p]ˣ, cyc s * v = 1 := ⟨_, Units.mul_inv _⟩
  have n1 : ‖Ω * toPadicComplex₂ (algebraMap _ _ v.1)‖ = 1 := by rw [norm_mul, Ω1, norm_toCp_eq, norm_int, PadicInt.norm_units, one_mul]
  refine ⟨_, n1, 1, n, fun j => a j * algebraMap _ _ v.1, b, one_pos, by simpa using w, be, ?_, norm_pos_iff.1 (n1 ▸ one_pos), fun g hg => ?_, fun g hg => ?_⟩
  · simpa only [← mul_assoc, ← Finset.sum_mul, h1, one_mul] using lead fun j => a j * algebraMap _ _ v.1
  · obtain ⟨y, hy, th⟩ := lead fun j => (s * g * s⁻¹) (a j * algebraMap _ _ v.1)
    have : ∑ j, s (padicLogarithm (r j 0)) * (s * g * s⁻¹) (a j) = 0 := by simpa using congrArg (s * g * s⁻¹) (h0 g⁻¹ (by simpa using hg))
    simp only [map_mul (s * g * s⁻¹), ← mul_assoc, ← Finset.sum_mul, this, zero_mul, map_zero, mul_zero] at th
    obtain ⟨y, rfl⟩ := (mu_associated z).dvd.trans ((thetaBdR_eq_zero_iff_xi_dvd y).1 th)
    have := D_loc (p := p)
    rw [pow_one, RingHom.map_mul] at hy
    exact ⟨y, (((mu_associated z).map (algebraMap _ (BdR p))).symm.isUnit (IsLocalization.Away.algebraMap_isUnit _)).mul_left_cancel hy.symm⟩
  · rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have cj : cyc g = cyc (s * g * s⁻¹) := by
      let f : Γ p →* ℤ_[p]ˣ := (cyclotomicCharacter (Qp p) p).comp (.mk' (·.toRingEquiv) fun _ _ => rfl)
      exact congrArg Units.val (show f g = f (s * g * s⁻¹) by simp)
    rw [e g hg, show (epsL g : Qp p) = algebraMap _ _ (cyc g) from rfl, ← Algebra.smul_def, TensorProduct.smul_tmul,
      cj, gal j (s * g * s⁻¹) ⟨g, hg, rfl⟩, TensorProduct.tmul_add, add_sub_cancel_left, ← TensorProduct.smul_tmul,
      show s⁻¹ * (s * g * s⁻¹) * s = g by group]
    have := congrArg (algebraMap _ (Qp p)) hv
    simp only [Algebra.smul_def, map_mul, map_one] at this ⊢
    exact congrArg (· ⊗ₜ[ℤ_[p]] (1 : BdR p)) (by linear_combination a j * algebraMap _ (Qp p) (κ j g) * this)

end ArtinSoluble.C.Rec.Kummer
