import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.KummerPeriod
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (z : Roots p) {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {s g : Γ p} {c h : Γ p → Qp p}
  {j : ℕ} {Ω v : ℂ_[p]} {x : BdR p} {a : Qp p}

theorem exists_rat (h : ∀ g, σC g Ω = Ω) : ∃ q : ℚ_[p], toPadicComplex₂ (algebraMap _ _ q) = Ω := by
  obtain ⟨a, rfl⟩ := exists_toCp_eq_of_eventually_fixed (.of_forall h)
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) a).2 fun g => toPadicComplex₂.injective (by rw [← galois_toCp_comm, h])
  exact ⟨q, rfl⟩

open C.Rec.Kummer C.Rec.ReciprocityPeriods in
theorem exists_ω : ∃ q : ℚ_[p], q ≠ 0 ∧ HasLeadingTerm₂ 1 (C.ExponentialPeriods.mu z) (toPadicComplex₂ (algebraMap _ _ q)) := by
  obtain ⟨u, hu⟩ := PadicHodge.Z.associated_tBdRPlus_xi.trans (mu_associated z).symm
  have l : HasLeadingTerm₂ 1 (C.ExponentialPeriods.mu z) (thD p u) := ⟨u, by rw [tt_one, ← map_mul, hu]; rfl, rfl⟩
  have d : PadicHodge.G.xiBdRPlus p ^ 2 ∣ PeriodModulesAndTowers.PeriodRingRegularity.lam p (LogCris.lam (C.ExponentialPeriods.zeta z)) - aD p (tm (C.ExponentialPeriods.zeta z) - 1) := C.Rec.ReciprocityPeriods.dvd_of_mem fun n => by
    obtain ⟨c, e⟩ := (LogCris.small_of_untilt_eq_one (zeta_one z)).ex (n + 1)
    obtain ⟨r, d, b⟩ := PeriodModulesAndTowers.PeriodRingRegularity.lam_bdd 2 c
    obtain ⟨v, hv⟩ := (mu_associated z).symm.dvd
    obtain ⟨k, hk⟩ := sq_dvd_add_pow_sub_sub (PadicHodge.G.xiBdRPlus p * v) 1 (p ^ 2 * p ^ (n + 1))
    have e := congrArg (PeriodModulesAndTowers.PeriodRingRegularity.lam p) e
    rw [hv]
    rw [map_sub, map_one, sub_eq_iff_eq_add'] at hv
    simp only [RingHom.map_sub, RingHom.map_pow, RingHom.map_mul, map_natCast, RingHom.map_one, lam_iC_eq_aD, hv, ← pow_mul, one_pow,
      Nat.cast_mul, Nat.cast_pow] at e hk
    refine U_cancel (m' := n + 5) ⟨-r, (p : BdRPlus p) ^ 2 * v ^ 2 * k - p ^ (2 * n + 5) * d, ?_⟩
    rw [map_neg]
    linear_combination (p : BdRPlus p) ^ 2 * (hk - e) - (p : BdRPlus p) ^ (2 * n + 5) * b
  have t : HasLeadingTerm₂ 1 (Cris.incl p (PadicHodge.W.cB (LogCris.lam (C.ExponentialPeriods.zeta z)))) (thD p u) :=
    l.congr (mem_of_eq (fil_of_dvd d) (by rw [Cris.incl_acris_image_eq, map_sub (PadicHodge.W.dD p)]; rfl)) (by simp)
  obtain ⟨q, e⟩ := exists_rat (Ω := thD p u) fun g => by
    have := t.σ g
    rw [← Cris.incl_σ, (isKummerCocycle_rootOfUnity (H := ⊤) z).lam_σ (zeta_spec z) trivial, map_sub, map_one, sub_one_mul, add_sub_cancel, map_mul,
      AlgHom.commutes, ← al_algebraMap_padicInt, zpow_one] at this
    exact mul_left_cancel₀ ((map_ne_zero _).2 (Units.ne_zero _)) (this.unique (t.smul _))
  exact ⟨q, fun h => (PadicHodge.G.D_unit _).1 u.isUnit (by simp [← e, h]), e ▸ l⟩

def om : ℚ_[p] := (exists_ω z).choose
def omC : ℂ_[p] := toPadicComplex₂ (algebraMap _ _ (om z))
theorem om_ne_zero₂ : om z ≠ 0 := (exists_ω z).choose_spec.1
theorem omC_ne_zero : omC z ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 (om_ne_zero₂ z))

theorem lead_iff : C.ExponentialPeriods.Lead z j x Ω ↔ HasLeadingTerm₂ (-j) x (Ω / omC z ^ j) := by
  have l : HasLeadingTerm₂ j (C.ExponentialPeriods.mu z ^ j) (omC z ^ j) := by
    induction j with
    | zero => simpa using leadingTerm_tt_one (p := p) 0
    | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul (exists_ω z).choose_spec.2
  have n := pow_ne_zero j (omC_ne_zero z)
  obtain ⟨y, e, i⟩ := l.inv n
  rw [show C.ExponentialPeriods.Lead z j x Ω ↔ HasLeadingTerm₂ 0 (C.ExponentialPeriods.mu z ^ j * x) Ω by simp only [HasLeadingTerm₂, tt_zero, one_mul]; rfl]
  exact ⟨fun h => by simpa only [add_zero, ← mul_assoc, e, one_mul, inv_mul_eq_div] using i.mul h,
    fun h => by simpa only [add_neg_cancel, mul_div_cancel₀ _ n] using l.mul h⟩

theorem alg_eq : C.ExponentialPeriods.alg (p := p) = al := rfl

theorem isExpAt_iff : C.IsExpAt z H χ s c Ω ↔ ∃ (k : ℕ) (b : BdRScalarExtension p), wt χ s = k ∧ Pole H χ s (-k) b c (Ω / omC z ^ k) := by
  have K : ∀ {n} (a : Fin n → Qp p) (y : Fin n → BdR p) b, ga s b = ∑ i, a i ⊗ₜ y i → ∑ i, al (a i) * y i = cp s b ∧
      ((∀ g ∉ H, ∑ i, al ((s * g * s⁻¹) (a i)) * y i ∈ Bplus p) ↔ ∀ t, s⁻¹ * t ∉ H → cp t b ∈ Fil p 0) ∧
      ∀ g, ∑ i, ((χ g * a i) ⊗ₜ σD (s * g * s⁻¹) (y i) - a i ⊗ₜ y i) = (c g ⊗ₜ 1 : BdRScalarExtension p) ↔
        ∀ t, al (χ g : Qp p) * cp (t * g) b - cp t b = al (c g) := by
    intro n a y b e
    have E : ∀ t, cp t b = ∑ i, al (a i) * σD (t * s⁻¹) (y i) := fun t => by simpa using congrArg (cp (t * s⁻¹)) e
    refine ⟨by simp [E], ?_, fun g => ?_⟩
    · rw [iff_comm, ((mul_left_surjective s).comp inv_surjective).forall]
      simp only [Function.comp_apply, inv_mul_cancel_left, inv_mem_iff, mem_Bplus, E]
      refine forall₂_congr fun g _ => ?_
      rw [show s * g⁻¹ * s⁻¹ = (s * g * s⁻¹)⁻¹ by group]
      generalize s * g * s⁻¹ = δ
      exact ⟨fun h => by simpa using fil_σ δ h, fun h => by simpa using fil_σ δ⁻¹ h⟩
    · rw [show ∀ x y : BdRScalarExtension p, x = y ↔ ∀ t, cp (t * s⁻¹) x = cp (t * s⁻¹) y from fun x y =>
        ⟨fun h _ => h ▸ rfl, fun h => component_ext ((mul_right_surjective _).forall.2 h)⟩]
      simp [E, ← PadicHodge.W.sD_mul, mul_assoc, Finset.mul_sum]
  simp only [C.IsExpAt, lead_iff, alg_eq]
  constructor
  · rintro ⟨k, n, a, y, k0, w, m, l, ne, o, e⟩
    obtain ⟨k1, k2, k3⟩ := K a y (ga s⁻¹ (∑ i, a i ⊗ₜ y i)) (by simp)
    exact ⟨k, _, w, ⟨ga_mem_ee _ (sum_mem fun i _ => tmul_mem_ee _ (m i)), fun g hg => (k3 g).1 (e g hg)⟩, by omega, k1 ▸ l,
      div_ne_zero ne (pow_ne_zero _ (omC_ne_zero z)), k2.1 o⟩
  · rintro ⟨k, b, w, P⟩
    obtain ⟨n, a, y, m, e⟩ := mem_spn_iff_exists_sum_tmul.1 (ga_mem_ee s P.ex.1)
    obtain ⟨k1, k2, k3⟩ := K a y b e
    exact ⟨k, n, a, y, by have := P.neg; omega, w, m, k1 ▸ P.ld, left_ne_zero_of_mul P.ne, k2.2 P.only, fun g hg => (k3 g).2 (P.ex.2 g hg)⟩

theorem al_mul_dd_inv : al (χ g : Qp p) * dd χ⁻¹ s g x = σD (cj s g) x - al (χ g : Qp p) * x := by
  rw [twistedCoboundary_apply, mul_sub, ← mul_assoc, ← map_mul, Pi.inv_apply, Units.mul_inv, map_one, one_mul]

theorem invMod_inv {n} : InvMod χ⁻¹ s n x ↔ ∀ᶠ g in 𝓝 1, σD (cj s g) x - al (χ g : Qp p) * x ∈ Fil p n := by
  simp only [← al_mul_dd_inv, fil_smul_iff (Units.ne_zero _), InvMod]

theorem isStar_iff : C.IsExpStar z χ s j h v ↔ ∃ x Ω a, C.ExponentialPeriods.Lead z j x Ω ∧ Ω ≠ 0 ∧ v * Ω = toPadicComplex₂ a ∧ InvMod χ⁻¹ s 1 x ∧
    Res s (fun g => x * al (h g)) a := by
  have : ∀ x, C.ExponentialPeriods.Lead z 0 x 0 ↔ x ∈ Fil p 1 := fun x => by rw [lead_iff, zero_div, ← fil_succ]; rfl
  simp only [C.IsExpStar, this, invMod_inv, Res, twistedCoboundary_one, logEps_smul, alg_eq, eventually_and, cj]
  exact ⟨fun ⟨x, u, Ω, a, l, n, e, i, r⟩ => ⟨x, Ω, a, l, n, e, i, u, r⟩, fun ⟨x, Ω, a, l, n, e, i, u, r⟩ => ⟨x, u, Ω, a, l, n, e, i, r⟩⟩

theorem IsPer.eventually_dd_mul_of_isPer (i : IsPer χ⁻¹ s x) : ∀ᶠ g in 𝓝 1, ∀ u, dd 1 s g (x * u) = x * dd χ s g u :=
  i.mono fun g e u => by
    rw [twistedCoboundary_one, twistedCoboundary_apply, map_mul]; linear_combination σD (cj s g) u * (al (χ g : Qp p) * e - al_mul_dd_inv (χ := χ) (s := s) (g := g) (x := x))

theorem im_iff_ex {f : ℕ} (f0 : 0 < f) {τ : ZMod f} :
    ImExp H (ofChar χ) (idem p f τ) h ↔ ∃ b, IsBeCoboundary H χ b h ∧ ∀ s, ¬ Over f s τ → cp s b ∈ Fil p 0 := by
  simp only [im_iff, ex_iff, mem_plus, map_sub, map_mul, component_idempotent f0]
  exact ⟨fun ⟨a, b, m, o, e⟩ => ⟨b, ⟨m, e⟩, fun s n => by simpa [n] using o s⟩,
    fun ⟨b, ⟨m, e⟩, o⟩ => ⟨b, b, m, fun s => by by_cases n : Over f s τ <;> simp [n, o s], e⟩⟩

variable (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ)
include ho hχ

theorem Pole.isExpAt {n b} (Q : Pole H χ s n b c Ω) : ∃ Ω, C.IsExpAt z H χ s c Ω := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat Q.neg.le
  exact ⟨Ω * omC z ^ k, (isExpAt_iff z).2 ⟨k, b, by simpa using Q.wt ho hχ, by rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (omC_ne_zero z))]⟩⟩

theorem IsPer.res (i : IsPer χ⁻¹ s x) (hh : h ∈ Z1 H (ofChar χ)) : ∃ a, Res s (fun g => x * al (h g)) a ∧
    (a = 0 → x ≠ 0 → ∃ u, ∀ᶠ g in 𝓝 1, al (h g) = dd χ s g u) := by
  obtain ⟨U, c⟩ := exists_cocycle_germ ho hχ hh s
  obtain ⟨y, -, u, -, j, e⟩ := c.h1 fun _ _ => (leadingTerm_zero_al _).mem
  obtain ⟨V, o, f⟩ := ex_open (eventually_conj_nhds_one s⁻¹ (j.and i.eventually_dd_mul_of_isPer))
  obtain ⟨a, ha⟩ := PadicHodge.W.D_inv o (x * y) fun g hg => by
    simpa [(f g hg).1, twistedCoboundary_one, ← conj_mul_left, sub_eq_zero] using (f g hg).2 y
  replace ha : x * y = al a := by first | exact ha | exact ha.symm
  refine ⟨a, ⟨x * u, (e.and i.eventually_dd_mul_of_isPer).mono fun g h => mem_of_eq (zero_mem _) ?_⟩, fun a0 x0 => ⟨u, ?_⟩⟩
  · simp only [h.1, h.2, map_mul, ← ha]; ring
  · simpa [show y = 0 by simpa [a0, x0] using ha] using e

theorem exists_dual_period (hw : wt χ s = -j) : ∃ x Ω, IsPer χ⁻¹ s x ∧ C.ExponentialPeriods.Lead z j x Ω ∧ Ω ≠ 0 ∧ x ≠ 0 := by
  obtain ⟨x, Ω, i, l, n⟩ := exists_period (s := s) (n := -j) ho (char_inv hχ) (by simp [wt_inv ho hχ, hw])
  have := pow_ne_zero j (omC_ne_zero z)
  exact ⟨x, Ω * omC z ^ j, i, by rwa [lead_iff, mul_div_cancel_right₀ _ this], mul_ne_zero n this, l.ne n⟩

theorem star_eq (hw : wt χ s = -j) (l : C.ExponentialPeriods.Lead z j x Ω) (n : Ω ≠ 0) (i : InvMod χ⁻¹ s 1 x) (r : Res s (fun g => x * al (h g)) a) :
    C.expStar z χ s h = toPadicComplex₂ a / Ω := by
  obtain ⟨k, w, e⟩ : ∃ k : ℕ, wt χ s = -k ∧ C.IsExpStar z χ s k h (C.expStar z χ s h) :=
    Classical.epsilon_spec (p := fun v => ∃ k : ℕ, wt χ s = -k ∧ C.IsExpStar z χ s k h v)
      ⟨toPadicComplex₂ a / Ω, j, hw, (isStar_iff z).2 ⟨x, Ω, a, l, n, div_mul_cancel₀ _ n, i, r⟩⟩
  obtain rfl : j = k := by simpa using hw.symm.trans w
  obtain ⟨x', Ω', a', l', n', e, i', r'⟩ := (isStar_iff z).1 e
  rw [lead_iff] at l l'
  have o := pow_ne_zero j (omC_ne_zero z)
  obtain ⟨b, f⟩ := i'.ratio ho (char_inv hχ) l' (div_ne_zero n' o) (by omega) i
  have e1 := l.unique ((l'.smul b).congr f (by omega))
  rw [← mul_div_assoc, div_left_inj' o] at e1
  rw [eq_div_iff n, e1, r.unique ((r'.smul b).congr (.of_forall fun g => mem_of_eq (fil_smul (h g) f) (by ring))), map_mul, ← e]; ring

theorem star_eq_zero (hw : wt χ s = -j) (hh : h ∈ Z1 H (ofChar χ)) : C.expStar z χ s h = 0 ↔ ∃ u, ∀ᶠ g in 𝓝 1, al (h g) = dd χ s g u := by
  obtain ⟨x, Ω, i, l, n, x0⟩ := exists_dual_period z ho hχ hw
  obtain ⟨a, r, k⟩ := i.res ho hχ hh
  rw [star_eq z ho hχ hw l n (i.mod 1) r, div_eq_iff n, zero_mul, map_eq_zero]
  exact ⟨(k · x0), fun ⟨u, e⟩ => r.unique ⟨x * u, (e.and i.eventually_dd_mul_of_isPer).mono fun g h => by simp [h.1, h.2]⟩⟩

theorem star_linear (hw : wt χ s = -j) : ∃ (L : Module.Dual (Qp p) (Γ p → Qp p)) (Ω : ℂ_[p]), Ω ≠ 0 ∧
    (∀ h ∈ B1 H (ofChar χ), L h = 0) ∧ ∀ h ∈ Z1 H (ofChar χ), C.expStar z χ s h = toPadicComplex₂ (L h) / Ω := by
  obtain ⟨x, Ω, i, l, n, -⟩ := exists_dual_period z ho hχ hw
  choose a r _ using fun h : Z1 H (ofChar χ) => i.res ho hχ h.2
  obtain ⟨L, e⟩ := LinearMap.exists_extend (⟨⟨a, fun h k => (r _).unique (by simpa [mul_add] using (r h).add (r k))⟩,
    fun b h => (r _).unique (by simpa [mul_left_comm] using (r h).smul b)⟩ : Z1 H (ofChar χ) →ₗ[Qp p] Qp p)
  have E : ∀ h ∈ Z1 H (ofChar χ), C.expStar z χ s h = toPadicComplex₂ (L h) / Ω := fun h hh => by
    rw [show L h = a ⟨h, hh⟩ from LinearMap.congr_fun e ⟨h, hh⟩]; exact star_eq z ho hχ hw l n (i.mod 1) (r ⟨h, hh⟩)
  refine ⟨L, Ω, n, fun h hh => ?_, E⟩
  obtain ⟨b, e, -⟩ := ex_B1 hh
  have := (star_eq_zero z ho hχ hw (e.z1 ho hχ)).2 ⟨_, e.germ ho s⟩
  rwa [E h (e.z1 ho hχ), div_eq_iff n, zero_mul, map_eq_zero] at this

theorem star_mul (hw : wt χ s = -j) (hh : h ∈ Z1 H (ofChar χ)) (hg : g ∈ H) :
    C.expStar z χ (s * g) h = C.expStar z χ s h / toPadicComplex₂ (χ g : Qp p) := by
  obtain ⟨x, Ω, i, l, n, -⟩ := exists_dual_period z ho hχ hw
  obtain ⟨a, ⟨u, r⟩, -⟩ := i.res ho hχ hh
  have R : Res (s * g) (fun k => al (χ g : Qp p) * (x * al (h k))) a := ⟨u + x * al (h g), by
    filter_upwards [eventually_conj_nhds_one g r, eventually_conj_nhds_one g i.eventually_dd_mul_of_isPer, ev_open ho, eventually_conj_nhds_one g (eventually_conj_nhds_one s (ev_fix (h g)))] with k r e hk f
    have m := (mem_cocycles_ofChar_iff.1 hh).1 (cj g k) (mul_mem (mul_mem hg hk) (inv_mem hg)) g hg
    rw [show cj g k * g = g * k from inv_mul_cancel_right .., (mem_cocycles_ofChar_iff.1 hh).1 g hg k hk] at m
    have m := congrArg al m
    simp only [map_add, map_mul] at m
    refine mem_of_eq r ?_
    rw [twistedCoboundary_one, conj_mul_left, ← twistedCoboundary_one, map_add, e, logCyclotomic_conj, twistedCoboundary_apply (χ := χ), galois_al, f]
    linear_combination x * m⟩
  rw [star_eq z ho hχ hw l n (i.mod 1) ⟨u, r⟩, star_eq (a := (χ g : Qp p)⁻¹ * a) z ho hχ ((hχ.wt_mul_right ho hg).trans hw) l n
    (((eventually_conj_nhds_one g (i.mod 1)).and (ev_open ho)).mono fun k e => by simpa only [twistedCoboundary_apply, conj_mul_left, char_conj_eq (char_inv hχ) hg e.2] using e.1)
    (by simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (χ g).ne_zero, map_one, one_mul] using R.smul (χ g : Qp p)⁻¹),
    map_mul, map_inv₀]
  ring

theorem star_ker {f : ℕ} (f0 : 0 < f) (hf : IsExt f H) {τ : ZMod f} (hw : ∀ s, Over f s τ → ∃ j : ℕ, wt χ s = -j)
    (hh : h ∈ Z1 H (ofChar χ)) : KerExpStar H (ofChar χ) (idem p f τ) h ↔ ∀ s, Over f s τ → C.expStar z χ s h = 0 := by
  have I : ∀ g ∈ H, ∀ s, cp (s * g) (idem p f τ) = cp s (idem p f τ) := fun g hg s => by rw [component_idempotent f0, component_idempotent f0, over_mul (hf.2 g hg)]
  have Z := fun s o => star_eq_zero z ho hχ (hw s o).choose_spec hh
  rw [ker_iff]
  refine ⟨fun ⟨u, _, e⟩ s o => (Z s o).2 ⟨cp s u, ?_⟩, fun k => ?_⟩
  · filter_upwards [eventually_dd_component_eq_component_cob χ s u, ev_open ho] with g d hg
    rw [d, ← e g hg, component_smul, component_idempotent f0, if_pos o, mul_one]
  obtain ⟨u, e⟩ := glue ho hχ (F := ⊥) (w := fun g => h g • idem p f τ) (by simp) (fun g hg k hk s => by
    simp only [map_add, map_sub, component_smul, component_galoisAction, I g hg, (mem_cocycles_ofChar_iff.1 hh).1 g hg k hk, map_mul, AddSubgroup.mem_bot]; ring)
    fun q => ⟨q.out, q.out_eq', by
      by_cases o : Over f q.out τ
      · simpa [component_idempotent f0, o, sub_eq_zero] using (Z _ o).1 (k _ o)
      · exact ⟨0, by simp [component_idempotent f0, o]⟩⟩
  simp only [AddSubgroup.mem_bot, map_sub, sub_eq_zero, component_smul, component_idempotent f0] at e
  refine ⟨idem p f τ * u, mem_plus.2 fun s => ?_, fun g hg => component_ext fun s => ?_⟩
  · rw [map_mul, component_idempotent f0]
    split_ifs with o
    swap; · simp
    obtain ⟨j, w⟩ := hw s o
    rw [one_mul]
    refine InvMod.mem (s := s) ho hχ ?_ fun n l e => ?_
    · filter_upwards [eventually_dd_component_eq_component_cob χ s u, ev_open ho] with g d hg
      rw [d, ← e g hg, if_pos o, mul_one]; exact (leadingTerm_zero_al _).mem
    · have : (j : ℤ) = n := by rw [w, neg_inj] at e; exact_mod_cast e
      omega
  · have := e g hg s
    rw [component_coboundary, map_mul, map_mul, I g hg, component_smul, component_idempotent f0]
    split_ifs at this ⊢
    · simpa using this
    · simp

end ArtinSoluble.P.DeRhamPeriods₂
