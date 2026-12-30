import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TensorEstimate
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] (z : P.Roots p) {t y y' : BdRPlus p} {r M : ℝ} {j n : ℕ} {s : Γ p} {H : Subgroup (Γ p)}
  {δ δ' θ : Γ p → (Qp p)ˣ} {h h' : Γ p → Qp p} {ϖ : Qp p} (hH : IsOpen (H : Set (Γ p)))
attribute [local irreducible] Bd
open P (toPadicComplex₂)
open PadicHodge.W (dD dD_injective sD_d)

def IsPeriodNumerator (δ : Γ p → (Qp p)ˣ) (s : Γ p) (j : ℕ) (y : BdRPlus p) : Prop := ∀ᶠ g in 𝓝 1, σDp (cj s g) y = fD p (δ g * (epsL g).1 ^ j) * y

def IsIntegralCocycle (H : Subgroup (Γ p)) (δ : Γ p → (Qp p)ˣ) (h : Γ p → Qp p) : Prop := h ∈ P.Z1 H (P.ofChar δ) ∧ ∀ g ∈ H, ‖h g‖ ≤ 1

theorem exists_eq_al_of_isPer_one {x : BdR p} (h : IsPer 1 s x) : ∃ a, x = al a := by
  have l : HasLeadingTerm₂ 0 (1 : BdR p) 1 := by simpa using leadingTerm_tt_one (p := p) 0
  have one := (isPer_one (s := s)).mod 1
  refine (one.ratio (H := ⊤) isOpen_univ char_triv l one_ne_zero one_pos (h.mod 1)).imp fun a m => sub_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨n, Ω, d, Ω0⟩ := exists_hasLeadingTerm_ne_zero ne
  have i : IsPer 1 s (x - al a) := by filter_upwards [h, eventually_conj_nhds_one s (near_fix a)] with g h f; rw [map_sub, h, twistedCoboundary_one, galois_al, f]; simp
  have := Int.cast_injective (neg_injective (((i.mod _).wt (H := ⊤) isOpen_univ char_triv d Ω0 (lt_add_one n)).symm.trans
    (one.wt (H := ⊤) isOpen_univ char_triv l one_ne_zero one_pos)))
  have := d.le Ω0 (by rwa [mul_one] at m)
  omega

theorem norm_of_near {x : ℂ_[p]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

include hH

theorem IsCyc.wt (c : IsCyc H n θ) : P.wt (δ * θ) s = P.wt δ s := by
  unfold P.wt P.wtHom
  congr 1; ext a
  simp only [hasWeight_iff_eventually_conj_coboundary]
  exact exists_congr fun _ => eventually_congr ((c.one hH).mono fun g e => by rw [Pi.mul_apply, e, mul_one])

variable (hδ : P.IsChar H δ) (hw : P.wt δ s = -j)
include hδ hw

include z in
theorem exists_isPeriodNumerator_norm_sub_one_lt (r0 : 0 < r) : ∃ y, IsPeriodNumerator δ s j y ∧ ‖thD p y - 1‖ < r := by
  obtain ⟨x, Ω, i, l, Ω0, -⟩ := exists_dual_period z hH hδ hw
  obtain ⟨y, rfl, e⟩ := (lead_iff z).1 l
  have y0 := e.trans_ne (div_ne_zero Ω0 (pow_ne_zero _ (omC_ne_zero z)))
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open (s := {a : ℂ_[p] | ‖a * thD p y - 1‖ < r})
    (isOpen_lt (by fun_prop) continuous_const) ⟨(thD p y)⁻¹, by simpa [y0]⟩
  refine ⟨fD p a * y, ?_, by rwa [map_mul, thetaBdR_algClosureToBdRPlus]⟩
  filter_upwards [i, eventually_conj_nhds_one s (near_fix a)] with g i f
  have := congrArg (al (δ g).1 * ·) i
  simp only [al_mul_dd_inv, map_mul, σ_tt, cyclotomic_conj₂, sD_d, zpow_neg, zpow_natCast] at this
  apply dD_injective
  apply mul_left_cancel₀ (tt_ne (p := p) (-j))
  simp only [map_mul, galois_algClosureToBdRPlus, f, dD_fD_eq_al]
  linear_combination al a * al ((epsL g).1 ^ j) * this - al a * tt p (-j) * dD p (σDp (cj s g) y) * map_mul_eq_one al (mul_inv_cancel₀ (pow_ne_zero j (epsL g).ne_zero))

theorem exists_kato_formula (T : IsFontaineElement t) {w} (w0 : thD p w ≠ 0) (mu : aD p (tm (ExponentialPeriods.zeta z) - 1) = w * t) (Y : IsPeriodNumerator δ s j y) (y0 : thD p y ≠ 0)
    (hh : h ∈ P.Z1 H (P.ofChar δ)) : ∃ a u, toPadicComplex₂ a = thD p w ^ j * thD p y * expStar z δ s h ∧
      ∀ᶠ g in 𝓝 1, σDp (cj s g) u = fD p (epsL g) ^ j * (u + fD p (h g) * y - fD p (lε g * a) * t ^ j) := by
  have tu : IsUnit (dD p t ^ j) := ((T.assoc.map (dD p)).isUnit PadicHodge.W.isUnit_dD_xB).pow j
  obtain ⟨x, hx⟩ := tu.dvd (a := dD p y)
  have i : IsPer δ⁻¹ s x := Eventually.mono Y fun g e => by
    have e := congrArg (dD p) e
    rw [← sD_d, map_mul (dD p), hx] at e
    simp only [map_mul, map_pow, sD_d, T.σ, cyclotomic_conj₂, dD_fD_eq_al] at e
    rw [← ((δ g).isUnit.map al).mul_right_eq_zero, al_mul_dd_inv, ← (tu.mul (((epsL g).isUnit.map al).pow j)).mul_right_eq_zero]
    linear_combination e
  obtain ⟨V, c⟩ := exists_cocycle_germ hH hδ hh s
  obtain ⟨x', -, _, ⟨_, u, rfl, -⟩, i', e⟩ := c.h1 fun g _ => (leadingTerm_zero_al _).mem
  obtain ⟨a, ha⟩ := exists_eq_al_of_isPer_one (s := s) (x := x * x') (by filter_upwards [i.eventually_dd_mul_of_isPer, i'] with g a b; rw [a, b, mul_zero])
  rw [tt_zero, one_mul] at e
  have Ω0 := mul_ne_zero (pow_ne_zero j w0) y0
  refine ⟨a, y * u, ?_, ?_⟩
  · rw [star_eq z hH hδ hw (x := x) (a := a) ⟨w ^ j * y, by
      change dD p _ ^ j * x = dD p _; rw [mu]; simp only [map_mul, map_pow, hx]; ring, by rw [map_mul, map_pow]⟩ Ω0 (i.mod 1) ⟨x * dD p u, ?_⟩, mul_div_cancel₀ _ Ω0]
    filter_upwards [e, i.eventually_dd_mul_of_isPer] with g e m
    exact mem_of_eq (zero_mem _) (by rw [m, e, map_mul, ← ha]; ring)
  · filter_upwards [e, Y] with g e Y
    apply dD_injective
    simp only [RingHom.map_mul, RingHom.map_sub, RingHom.map_add, RingHom.map_pow, Y, dD_fD_eq_al, e, twistedCoboundary_apply, sD_d, hx, ← ha]; ring

set_option maxHeartbeats 600000 in
theorem exists_shapiro (T : IsFontaineElement t) {w} (w0 : thD p w ≠ 0) (mu : aD p (tm (ExponentialPeriods.zeta z) - 1) = w * t) (Y : IsPeriodNumerator δ s j y) (y0 : thD p y ≠ 0)
    (c : IsCyc H n θ) {ϑ} (pure : IsPure n ϑ) (hh : h ∈ P.Z1 H (P.ofChar (δ * θ))) :
    ∃ (a : Qp p) (U : Γ p → BdRPlus p), toPadicComplex₂ a = thD p w ^ j * thD p y * expStar z (δ * θ) s h ∧
      (∀ᶠ γ : Γ p in 𝓝 1, ∀ g, cj s⁻¹ g ∈ H → σDp γ (U g) = U (γ * g) ∧ γ (h (cj s⁻¹ g)) = h (cj s⁻¹ g)) ∧
      ∀ g k, cj s⁻¹ g ∈ H → cj s⁻¹ k ∈ H → fD p (ϑ g / (epsL g).1 ^ j) * U (k * g) - U k + fD p (lε g * a / ϑ k * (epsL k).1 ^ j) * t ^ j =
        fD p (θ (cj s⁻¹ k) / ϑ k) * fD p (h (cj s⁻¹ g)) * (fD p (δ (cj s⁻¹ k) * (epsL k).1 ^ j) * y) := by
  have Y : IsPeriodNumerator (δ * θ) s j y := by filter_upwards [Y, c.one hH] with g Y e; rwa [Pi.mul_apply, e, mul_one]
  obtain ⟨a, u, ha, hu⟩ := exists_kato_formula z hH (char_mul hδ c.char) ((c.wt hH).trans hw) T w0 mu Y y0 hh
  have mul := (mem_cocycles_ofChar_iff.1 hh).1
  refine ⟨a, fun g => fD p ((epsL g).1 ^ j / ϑ g) * (u + fD p (h (cj s⁻¹ g)) * y - fD p (lε g * a) * t ^ j), ha, ?_, fun g k hg hk => ?_⟩
  · filter_upwards [eventually_conj_nhds_one s⁻¹ hu, eventually_conj_nhds_one s⁻¹ Y, eventually_conj_nhds_one s⁻¹ (hH.eventually_mem H.one_mem), pure.fix, near_fix a, (continuousOnInFiniteExtension_cocycle hH (char_mul hδ c.char) hh).fix]
      with γ hu Y m f fa fh g hg
    refine ⟨?_, fh _ hg⟩
    simp only [← conj_mul_left, mul_inv_cancel, conj_one_left, cyclotomic_conj₂, logCyclotomic_conj] at hu Y
    simp only [conj_map_mul₂, mul _ m _ hg, ϑ.map_mul, one_mul, lε_mul, cyclotomicCharacter_map_mul, Units.val_mul, div_eq_mul_inv, RingHom.map_mul, RingHom.map_sub, RingHom.map_add,
      RingHom.map_pow, galois_algClosureToBdRPlus, hu, Y, T.σ, map_inv₀ γ, f.1, f.2, fa, fh _ hg, gal_ε, gal_lε]
    ring
  · dsimp only
    rw [← mul_assoc, ← map_mul, show ϑ g / (epsL g).1 ^ j * ((epsL (k * g)).1 ^ j / ϑ (k * g)) = (epsL k).1 ^ j / ϑ k by
      have := (epsL g).ne_zero; have := ((Group.isUnit g).map ϑ).ne_zero
      rw [map_mul, cyclotomicCharacter_map_mul, Units.val_mul, mul_pow]; field_simp]
    simp only [conj_map_mul₂, mul _ hk _ hg, lε_mul, Pi.mul_apply, Units.val_mul, div_eq_mul_inv, RingHom.map_mul, RingHom.map_add]
    ring

set_option maxHeartbeats 600000 in
theorem upper_period (hδ' : P.IsChar H δ') (hw' : P.wt δ' s = -j) (Y : IsPeriodNumerator δ s j y) (Y' : IsPeriodNumerator δ' s j y') (y1 : ‖thD p y‖ = 1) (y1' : ‖thD p y'‖ = 1)
    (ϖ0 : ϖ ≠ 0) (near : ‖thD p (y - y')‖ ≤ ‖ϖ‖) (l : ‖ϖ‖ < r) : ∀ᶠ n in atTop, ∀ {θ h h'}, IsCyc H n θ → IsIntegralCocycle H (δ * θ) h →
    h' ∈ P.Z1 H (P.ofChar (δ' * θ)) → (∀ g ∈ H, ‖h g - h' g‖ ≤ ‖ϖ‖) →
      ‖thD p y * expStar z (δ * θ) s h - thD p y' * expStar z (δ' * θ) s h'‖ ≤ r * bound p n j := by
  obtain ⟨t, w, T, w1, mu⟩ := exists_t z
  have ne {x : ℂ_[p]} (h : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)
  obtain ⟨ξ, hξ⟩ := exists_stab (eventually_conj_nhds_one s⁻¹ ((hH.eventually_mem H.one_mem).and ((eventually_conj_nhds_one s (near_fix ϖ)).and (Eventually.and Y Y'))))
  simp only [← conj_mul_left, mul_inv_cancel, conj_one_left, cyclotomic_conj₂] at hξ
  obtain ⟨c, hc⟩ := (eventually_all.2 fun b => bd_ev (j + 1) (cond b (y - y') (fD p ϖ * y'))).exists
  filter_upwards [Deep.core T ξ j c (norm_pos_iff.2 ϖ0) l, eventually_ne_atTop 0] with n core n0 θ h h' cy hh hh' le
  obtain ⟨ϑ, pure, m, α, ω, hα, unr⟩ := cy.split hH n0 s
  obtain ⟨a, U, ha, f, e⟩ := exists_shapiro z hH hδ hw T (ne w1) mu Y (ne y1) cy pure hh.1
  obtain ⟨a', U', ha', f', e'⟩ := exists_shapiro z hH hδ' hw' T (ne w1) mu Y' (ne y1') cy pure hh'
  refine le_trans ?_ (core ϑ pure (Fin m × Bool) (fun i => cond i.2 (y - y') (fD p ϖ * y') * aD p (ω i.1))
    (fun g i => α i.1 * cond i.2 (h (cj s⁻¹ g)) ((h (cj s⁻¹ g) - h' (cj s⁻¹ g)) / ϖ)) (fun g => U g - U' g) (a - a')
    (fun i => ⟨bd_mul (c' := 0) (hc i.2) (aD_mem_bounded _), ?_⟩) (fun g hg i => ?_) ?_ fun g hg k hk => ?_)
  · rw [← P.norm_toCp_eq, map_sub, ha, ha', mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_pow, w1, one_pow, one_mul]
  · rw [map_mul]
    refine (norm_mul_le_of_le (r₁ := ‖ϖ‖) ?_ (bd_norm (k := 0) (c := 0) (aD_mem_bounded _))).trans (by simp)
    cases i.2
    exacts [by rw [cond_false, map_mul, norm_mul, y1', mul_one, theta_fD_eq_toCp, P.norm_toCp_eq], near]
  · refine (norm_mul_le_of_le (hα _) ?_).trans (one_mul 1).le
    cases i.2
    exacts [(norm_div _ _).trans_le (div_le_one_of_le₀ (le _ (hξ g hg).1) (norm_nonneg _)), hh.2 _ (hξ g hg).1]
  · filter_upwards [f, f', near_fix ϖ, eventually_all.2 fun i => near_fix (α i)] with γ f f' fϖ fα g hg
    simp [f g (hξ g hg).1, f' g (hξ g hg).1, fϖ, fα]
  · obtain ⟨hk, fϖ, Y, Y'⟩ := hξ k hk
    refine Eq.trans ?_ ((congrArg₂ (· - ·) (e g k (hξ g hg).1 hk) (e' g k (hξ g hg).1 hk)).trans ?_)
    · simp only [mul_sub, sub_div, sub_mul, RingHom.map_sub]; ring
    obtain ⟨v, hv⟩ := ϖ0.isUnit.dvd (a := h (cj s⁻¹ g) - h' (cj s⁻¹ g))
    specialize unr _ hk
    rw [← conj_mul_left, mul_inv_cancel, conj_one_left] at unr
    simp only [← Y, ← Y', unr, tensorSum_apply_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul,
      ← Finset.sum_sub_distrib, hv, mul_div_cancel_left₀ _ ϖ0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cond, eq_add_of_sub_eq hv, RingHom.map_mul, RingHom.map_sub, RingHom.map_add, galois_algClosureToBdRPlus, fϖ]; ring

theorem upper (hM : 1 < M) : ∀ᶠ n in atTop, ∀ {θ h}, IsCyc H n θ → IsIntegralCocycle H (δ * θ) h → ‖expStar z (δ * θ) s h‖ ≤ M * bound p n j := by
  obtain ⟨y, Y, l⟩ := exists_isPeriodNumerator_norm_sub_one_lt z hH hδ hw one_pos
  have y1 := norm_of_near l
  filter_upwards [upper_period z hH hδ hw hδ hw Y Y y1 y1 one_ne_zero (by simp) (r := M) (by simpa)] with n u θ h c hh
  obtain ⟨L, Ω, -, -, e⟩ := star_linear z hH (char_mul hδ c.char) ((c.wt hH).trans hw)
  simpa [e 0 (zero_mem _), y1] using u c hh (zero_mem _) (by simpa using hh.2)

theorem upper_sub (hδ' : P.IsChar H δ') (hw' : P.wt δ' s = -j) (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ ≤ 1) (hM : 1 < M) :
    ∀ᶠ n in atTop, ∀ {θ h h'}, IsCyc H n θ → IsIntegralCocycle H (δ * θ) h → IsIntegralCocycle H (δ' * θ) h' → (∀ g ∈ H, ‖h g - h' g‖ ≤ ‖ϖ‖) →
      ‖expStar z (δ * θ) s h - expStar z (δ' * θ) s h'‖ ≤ ‖ϖ‖ * (M * bound p n j) := by
  have pos := norm_pos_iff.2 ϖ0
  obtain ⟨y, Y, l⟩ := exists_isPeriodNumerator_norm_sub_one_lt z hH hδ hw pos
  obtain ⟨y', Y', l'⟩ := exists_isPeriodNumerator_norm_sub_one_lt z hH hδ' hw' pos
  have sub {a b : ℂ_[p]} {r} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
    rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  filter_upwards [upper_period z hH hδ hw hδ' hw' Y Y' (norm_of_near (l.trans_le ϖ1)) (norm_of_near (l'.trans_le ϖ1)) ϖ0
    (by simpa using sub l.le l'.le) (lt_mul_right pos hM), upper z hH hδ hw hM, upper z hH hδ' hw' hM] with n d u u' θ h h' c hh hh' le
  refine le_trans (le_of_eq (congrArg _ ?_)) (sub ((d c hh hh'.1 le).trans_eq (mul_assoc ..))
    (sub (norm_mul_le_of_le l.le (u c hh)) (norm_mul_le_of_le l'.le (u' c hh'))))
  ring

end ArtinSoluble.C.Deep
