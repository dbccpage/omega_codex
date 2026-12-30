import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part46

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.B (discComap)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn mem_level_iff_pow_dvd isOpen_level_of_continuous)
open AbsoluteGrothendieck.L0 (Qb)
open Subgroup (inclusion)
def crT : Prop := ∀ {p : ℕ} [Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {v : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {W : ResidueDisc₂ X.T.KK} {s : X.T.KK} {c : MulAut X.P} (_ : ∀ d, c d * d⁻¹ ∈ ProPQuotientKernel p ⊤) (_ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (_ : H.NormalizedValueCondition p v) (_ : ∀ a ∈ fx (Qb p) X.T.af ⊤, D a ∈ fx (Qb p) X.T.af ⊤)
    (_ : IsSmoothWithCoordinate v D (fx _ X.T.af ⊤) s) (_ : IsDiscParameter₂ v D (fx _ X.T.af ⊤) W s) (_ : D s = 1) {τ : X.P →* Multiplicative ℤ_[p]} {t} {m : Fin 3 → X.T.KK} {n : ℕ} (_ : n ≠ 0) (_ : ∀ i, m i ∈ fx (Qb p) X.T.af ⊤ ∧ v (m i) ≤ 1 ∧ ClassWithFormAndTowers₂ X v D ζ τ t (m i) 1)
    (_ : ClassHasFormWithBound X v D ζ ⊤ (toAdd ∘ τ) (m 0) 1) (_ : W.valuation (m 0) = 1) (_ : W.valuation (m 1 / s ^ n) = 1) (_ : W.valuation (D (m 2 / m 0)) = 1), ∃ κ l : Qb p, ‖κ‖ = 1 ∧ ‖l‖ = 1 ∧
      (∀ k, ∃ y, Km X.T ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧ ∀ ρ w, 0 < ρ → ρ < 1 → crC p W s ρ w → w (y ^ p ^ k - 1 - κ • s) < ρ) ∧
      (∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ (ϖ : Qb p) w, ‖ϖ‖ = ρ → crC p W s ρ w → ∀ I : Subgroup X.P, I = X.TowerInertiaSet w → NormsSupportedOn I τ ∧ ∃ t ∈ I, ClassWithFormAndTowers₂ X w D ζ τ t (l • s ^ n) (ρ ^ n)) ∧
      ∀ k ≥ 2, ∀ J, J ≡ 1 [MOD p - 1] → (p : ℝ)⁻¹ < ‖ζ k - 1‖ ^ (J * (8 * p)) → ∃ (f : LevelSubgroupAt τ k →* Multiplicative ℤ_[p]) (μ : Qb p), (∀ d d', d'.1 = c d.1 → f d' = f d) ∧ ‖μ‖ = ‖ζ k - 1‖ ^ J ∧
        ∀ (ϖ : Qb p) w, ϖ ≠ 0 → ‖ϖ‖ < 1 → crC p W s ‖ϖ‖ w → IsLeadApproximation X.T w D ζ f (algebraMap _ _ μ) ‖μ‖
theorem eventually_lt_pow_mul_pow (i j : ℕ) {a σ : ℝ} (o : σ < a ^ j) : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), σ < (ρ ^ i * a) ^ j :=
  eventually_nhdsWithin_of_eventually_nhds (((((continuous_pow i).mul continuous_const).pow j).tendsto' 1 _ (by simp)).eventually_const_lt o)
theorem exists_lt_forall_of_eventually_nhdsLT_one {R : ℝ → Prop} (h : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), R ρ) {x : ℝ} (x0 : 0 < x) {n : ℕ} (n0 : n ≠ 0) : ∃ ρ < x, ∀ y, 0 ≤ y → ρ < y ^ n * x → y ^ n * x < x → R y := by
  obtain ⟨l, l1, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 h
  exact ⟨max l 0 ^ n * x, mul_lt_of_lt_one_left x0 (pow_lt_one₀ (le_max_right _ _) (max_lt l1 one_pos) n0), fun y y0 a b =>
    hl ⟨(le_max_left _ _).trans_lt (lt_of_pow_lt_pow_left₀ _ y0 (lt_of_mul_lt_mul_right a x0.le)), (pow_lt_one_iff_of_nonneg y0 n0).1 ((mul_lt_iff_lt_one_left x0).1 b)⟩⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {σ : RingAut X.T.KK} {κ : MulAut X.P}
theorem rl_of_rl_pow {w : AbsoluteValue X.T.KK ℝ} (nv : H.NormalizedValueCondition p w) {a b C} (h : HasSameLeadingTerm₂ w (a ^ p ^ C) (b ^ p ^ C)) : HasSameLeadingTerm₂ w a b := by
  have q := pow_ne_zero C hp.1.ne_zero
  have b0 : b ≠ 0 := fun o => h.ne (by rw [o, zero_pow q])
  have k : w ((a / b) ^ p ^ C + (-1) ^ p ^ C) < 1 := by rwa [(hp.1.odd_of_ne_two X.odd).pow.neg_one_pow, ← sub_eq_add_neg, div_pow, div_sub_one h.ne, map_div₀, div_lt_one (w.pos h.ne)]
  have := et_alt nv.1 (et_frob nv.1 (H.val_prime_pos_and_lt_one nv).2 C (x := a / b) ((pow_le_one_iff_of_nonneg (w.nonneg _) q).1 (by rw [← map_pow, div_pow, map_div₀, h.eq nv.1]; exact div_self_le_one _)) (by simp : w (-1) ≤ 1)) k
  rwa [sub_add_cancel, map_pow, pow_lt_one_iff_of_nonneg (w.nonneg _) q, ← sub_eq_add_neg, div_sub_one b0, map_div₀, div_lt_one (w.pos b0)] at this
theorem exists_padicAbsGaloisGroup_restrict (md : X.IsModelOverPadicField N) (h : ∀ a ∈ N, σ a = a) : ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c) := by
  obtain ⟨-, ⟨B, n⟩, -⟩ := md
  let _ : Algebra ℚ_[p] X.T.KK := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) X.T.KK := .of_algebraMap_eq fun _ => rfl
  have f : ∀ c : ℚ_[p], σ (algebraMap _ _ c) = algebraMap _ _ c := fun c => h _ (n.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩)))
  exact ⟨(AlgEquiv.ofRingEquiv (f := σ) f).restrictNormal (Qb p), fun c => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) f) (Qb p) c).symm⟩
theorem fixes_pPower_root_of_unity (st : ST) (h : IsTameInertialTrivialOnProP X N σ κ) (x : Qb p) (k : ℕ) (o : x ^ p ^ k = 1) : σ (algebraMap _ _ x) = algebraMap _ _ x := by
  obtain ⟨s⟩ := (st p X ⊤).1
  obtain ⟨-, s0, -, s1, s2, -, s4, -⟩ := s.ok
  have ap (d a) : X.T.af (κ d) (σ a) = σ (X.T.af d a) := (RingEquiv.congr_fun (h.2.1.2.2.1 d) a).symm
  have kk (d) : κ d ∈ ProPQuotientKernel p (⊤ : OpenSubgroup X.P).toSubgroup ↔ d ∈ ProPQuotientKernel p (⊤ : OpenSubgroup X.P).toSubgroup := by rw [← inv_mul_cancel_right (κ d) d]; exact mul_mem_cancel_left (h.2.2.2 d)
  have rg (a) : σ a ∈ s.ι.fieldRange ↔ a ∈ s.ι.fieldRange := by simp only [s1, tower_mem_fixedField_iff, κ.surjective.forall (p := fun d => d ∈ ProPQuotientKernel p (⊤ : OpenSubgroup X.P).toSubgroup → X.T.af d (σ a) = σ a), ap, kk, σ.injective.eq_iff]
  choose f e using fun a => show ∃ b, s.ι b = σ (s.ι a) from (rg _).2 ⟨a, rfl⟩
  have i : Function.Injective s.ι := s.ι.injective
  let γ : RingAut s.T.KK := .ofBijective (⟨⟨⟨f, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩ : s.T.KK →+* s.T.KK) ⟨RingHom.injective _, fun b =>
    ((rg (σ.symm (s.ι b))).1 ⟨b, by simp⟩).imp fun a u => i ((e a).trans (by rw [show s.ι a = _ from u]; simp))⟩
  rw [← s.ι.commutes, ← e, show f _ = _ from s4 γ (s0.forall.2 fun u => RingEquiv.ext fun a => i ?_) _ k (by rw [← map_pow, o, map_one])]
  show s.ι (f (s.T.af _ a)) = s.ι (s.T.af _ (f a))
  rw [e, s2, ← ap, ← e, ← inv_mul_cancel_right (κ u) u, M.towerAction_mul_apply, ← s2]
  exact (tower_mem_fixedField_iff X.T _ _).1 (s1.le ⟨_, rfl⟩) _ (h.2.2.2 u)
theorem tu_one_of_norm_eq_pow (st : ST) (h : IsTameInertialTrivialOnProP X N σ κ) {x μ : Qb p} {k J : ℕ} (o : x ^ p ^ k = 1) (μ0 : μ ≠ 0) (e : ‖μ‖ = ‖x - 1‖ ^ J) : RotatesByRootOfOrder X σ μ 1 := by
  obtain ⟨g, u⟩ := exists_padicAbsGaloisGroup_restrict h.1 h.2.1.1
  have f : ∀ {a}, σ (algebraMap _ _ a) = algebraMap _ _ a → g a = a := fun m => (algebraMap _ X.T.KK).injective ((u _).symm.trans m)
  rw [← norm_pow] at e
  have y0 := norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 μ0)
  obtain ⟨c, rfl⟩ : ∃ c, μ = c * (x - 1) ^ J := ⟨_, (div_mul_cancel₀ _ y0).symm⟩
  rw [norm_mul, mul_eq_right₀ (norm_ne_zero_iff.2 y0)] at e
  obtain ⟨n, t, n1, t0, t2⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near e
  have t1 : R.PadicElementCondition t := ⟨n.totient, by rw [Ne, Nat.totient_eq_zero]; rintro rfl; simp at n1, by rw [pow_eq_pow_mod _ t0, Nat.ModEq.pow_totient (hp.1.coprime_iff_not_dvd.2 n1), ← pow_eq_pow_mod _ t0, pow_one]⟩
  refine ⟨_, 1, u _, .one, ?_⟩
  rw [map_mul, map_pow, map_sub, map_one, f (fixes_pPower_root_of_unity st h x k o), mul_div_mul_right _ _ y0, div_sub_one (left_ne_zero_of_mul μ0), norm_div, e, div_one, show g c - c = g (c - t) + (t - c) by rw [map_sub, f (h.2.2.1 t t1)]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((isom_bar g _).trans_lt t2) (by rwa [norm_sub_rev]))
end
theorem cr_of_st_sm_rj_gp (st : ST) (sm : H.InertiaFieldSmooth) (rj : RimOfRamifiedLayer) (top : crT) (gp : TowerGroupStatement₂) : CircleStatement := by
  classical
  rintro p hp X ζ N Φ c H z ph cH ⟨H₀, U, V, W, s, τ, t, m, 𝓃, kH, hV, cH₀, ⟨iU, cU, lq, sU, dk, B, hB⟩, sN, ⟨W₀, dk₀, le, Φ₀⟩, pn, nV, cV, on, hm, lτ, u0, u1, u2, E, ξ₀, C, κ', h, hL, fE, ⟨e, e1, ld⟩, x1, x2, hW, hξ, sz⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * X.g - 2 := ⟨_, rfl⟩
  rw [← hn] at pn hξ sz
  have n0 : n ≠ 0 := fun o => pn (by simp [o])
  have nv : T1.H.NormalizedValueCondition p X.v := M.tower_value_normalized
  obtain ⟨s₀, ds⟩ := disc_parameter_abv_derivation_eq X.odd nv.1 nv.2 X.gd.2.2.2.1 dk₀
  have vs := (CurveTowers.T.B.disc_parameter_eq_one_and_ne_algebraMap dk₀).1
  rw [X.gd.2.2.1, map_one] at ds
  have d0 := s₀.2.2.2.1
  have dL := fun a o => (s₀.2.2.2.2 a o).1
  have uL := inv_mem (dL s s₀.1.1)
  have sc : ∀ {O : Subgroup X.P} {e : O →* _} {ξ r}, IsLeadApproximation X.T X.v X.D ζ e ξ r → IsLeadApproximation X.T X.v ((X.D s)⁻¹ • X.D) ζ e (ξ / X.D s) r := fun l => by
    simpa only [map_inv₀, ds, inv_one, one_mul, ← div_eq_inv_mul] using (leafData_smul_iff (inv_ne_zero d0)).2 l
  have hD := fun a o => mul_mem uL (dL a o)
  have mL := fun i => div_mem (hm i).1 (dL s s₀.1.1)
  have s₁ := T1.H.smooth_smul_derivation s₀ uL (inv_ne_zero d0)
  have s₂ := T1.H.smooth_smul_derivation sU (tower_fixedField_top_le X.T _ uL) (inv_ne_zero d0)
  have d1 : ((X.D s)⁻¹ • X.D) s = 1 := inv_mul_cancel₀ d0
  have s0 : s ≠ 0 := fun o => d0 (by rw [o, map_zero])
  obtain ⟨κ, l, κ1, l1, ro, r0, cl⟩ := top ph.2.2.2 z nv hD s₁ (dk_smul₂ dk₀ _) d1 (m := fun i => m i / X.D s) (fun o : 𝓃 = 0 => pn (by simp [o]))
    (fun i => ⟨mL i, dk.1.1 _ (hm i).2.1, (hm i).2.2.imp fun _ o => ⟨o.1, o.2.imp fun _ u => ⟨u.1, sc u.2⟩⟩⟩) (lτ.imp fun _ u => ⟨u.1, sc u.2⟩) (valuation_eq_one_of_larger_disc dk₀ dk le (mL 0) u0)
    (valuation_eq_one_of_larger_disc dk₀ dk le (div_mem (mL 1) (pow_mem s₀.1.1 _)) (by rw [map_div₀, u1, map_pow, div_self (pow_ne_zero _ ((map_ne_zero _).2 s0))]))
    (valuation_eq_one_of_larger_disc dk₀ dk le (hD _ (div_mem (mL 2) (mL 0))) (by rwa [div_div_div_cancel_right₀ d0, Derivation.smul_apply, smul_eq_mul, ← div_eq_inv_mul]))
  have cτ : Continuous τ := lτ.elim fun _ o => (o.2.1.comp (continuous_id.subtype_mk fun _ => trivial)).congr fun d => o.1 ⟨d, trivial⟩
  have kτ : ∀ d ∈ ProPQuotientKernel p ⊤, τ d = 1 := fun d => character_eq_one_of_mem_kn isOpen_univ (τ.comp (⊤ : Subgroup _).subtype) (cτ.comp continuous_subtype_val) ⟨d, trivial⟩
  have ct (d) : τ (c d) = τ d := by simpa [mul_inv_eq_one] using kτ _ (ph.2.2.2 d)
  let L (j) : OpenSubgroup X.P := ⟨LevelSubgroupAt τ j, isOpen_level_of_continuous cτ⟩
  have kL (j) : ProPQuotientKernel p H₀.toSubgroup.normalCore ≤ (H ⊓ L j).toSubgroup := le_inf kH fun d o => mem_level_iff_pow_dvd.2 (by simp [kτ d (M.proPKernel_mono le_top o)])
  have := H₀.toSubgroup.finiteIndex_of_finite_quotient
  have UV : U ≤ V := fun u o => by
    obtain ⟨_, _, j, k⟩ := lq
    simpa [((hp.1.coprime_iff_not_dvd.2 fun q => pn ((q.mul_right _).mul_right _)).pow_left j).gcd_eq_one] using (QuotientGroup.eq_one_iff (u ^ (p ^ j).gcd V.toSubgroup.index)).1 (pow_gcd_eq_one (a := (u : X.P ⧸ V.toSubgroup)) (m := p ^ j) (n := V.toSubgroup.index) |>.2
      ⟨(QuotientGroup.eq_one_iff (u ^ p ^ j)).2 (hV (H₀.toSubgroup.normalCore_le (k ▸ Subgroup.pow_index_mem (H₀.toSubgroup.normalCore.subgroupOf U) ⟨u, o⟩ :))), (QuotientGroup.eq_one_iff (u ^ _)).2 (V.toSubgroup.pow_index_mem u)⟩)
  have HV : H.toSubgroup ≤ V := fun d o => (on 0).1 ⟨o, mem_level_iff_pow_dvd.2 (by simp)⟩
  obtain ⟨i, hi⟩ := exists_level_on_all_levels τ HV
  obtain ⟨r1, r2, r3, r4⟩ := rim_of_ramified_layer z nv hD s₂ (dk_smul₂ dk _) d1 st rj (H ⊓ L i ⊓ U) (le_inf (((st p X U).2.1 ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H₀.toSubgroup.normalCore_isClosed H₀.isClosed)⟩ cU lq).ge.trans (kL i)) (Subgroup.map_subtype_le _))
    ⟨inf_le_right, fun u o => ((on i).2 u (UV o)).imp fun d a => ⟨a.1, a.2, U.mul_mem o (U.inv_mem (iU a.1))⟩⟩
  have OH : (H ⊓ L i ⊓ U).toSubgroup ≤ H := inf_le_left.trans inf_le_left
  obtain ⟨ξ, ξL, y1, y2⟩ := M.mk_mv z H.isOpen nv.1 ld
  have x0 := (X.v.nonneg _).trans_lt y1
  have ηL := div_mem (T1.D.fx_antitone_subgroup OH ξL) (tower_fixedField_top_le X.T _ (dL s s₀.1.1))
  obtain ⟨ρ₁, a1, r4⟩ := r4 (e.comp (inclusion OH)) _ ηL _ (sc (M.mk_g1.elim fun _ g => M.leafData_restrict_open_subgroup z H.isOpen sm g (H ⊓ L i ⊓ U).isOpen (fun a => ⟨OH a.2, rfl⟩) y2))
  have hκ : X.v ξ₀ ^ p ^ C = ‖κ'‖ := by
    have : X.v (κ' • (h * (s ^ n * X.D s) ^ p ^ C)) = ‖κ'‖ := by simp [abv_smul_eq_norm_mul nv.2, (val_eq_one_and_mem_of_valuation_sub_one_lt dk.1 hW).1, vs, ds]
    rw [← map_pow, abv_eq_of_abv_sub_lt₂ nv.1 (this ▸ hξ), this]
  obtain ⟨ρ₂, a2, a3⟩ : ∃ ρ, X.v ((ξ / X.D s) ^ p ^ C - κ' • (h * (s ^ n) ^ p ^ C)) < ρ ∧ ρ < X.v ξ₀ ^ p ^ C := exists_between (by
    rw [div_pow, div_sub' (pow_ne_zero _ d0), map_div₀, map_pow, ds, one_pow, div_one, mul_smul_comm, mul_comm, mul_assoc, ← mul_pow, ← sub_add_sub_cancel _ (ξ₀ ^ p ^ C)]
    exact et_alt nv.1 ((HasSameLeadingTerm₂.pow nv.1 y1 _).trans_eq (map_pow ..)) (hκ ▸ hξ))
  obtain ⟨lm, rfl⟩ := IsAlgClosed.exists_pow_nat_eq κ' (pow_pos hp.1.pos C)
  rw [norm_pow, pow_left_inj₀ x0.le (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)] at hκ
  rw [hκ] at x0 x1 x2 a1 a3 sz
  have lm0 := norm_pos_iff.1 x0
  obtain ⟨ρ, a4, hR⟩ := exists_lt_forall_of_eventually_nhdsLT_one (r0.and (r1.and ((r2 _ (sub_mem (pow_mem ηL _) (smul_mem _ (T1.D.fx_antitone_subgroup inf_le_right (mul_mem hL (pow_mem (pow_mem sU.1.1 _) _))))) _ a2).and ((r3 _ (sub_mem hL (one_mem _)) hW).and (r4.and ((eventually_lt_pow_mul_pow n _ x2).and
    ((eventually_lt_pow_mul_pow (n + 1) 8 (x2.trans_le (pow_le_pow_of_le_one x0.le x1 (Nat.le_mul_of_pos_right _ hp.1.pos)))).and ((eventually_lt_pow_mul_pow 1 (p ^ 3 * (𝓃 + 1)) ((inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)).trans_eq (one_pow _).symm)).and
      ((eventually_lt_pow_mul_pow n 1 (a1.trans_eq (pow_one _).symm)).and ((eventually_lt_pow_mul_pow n _ a3).and (Ioo_mem_nhdsLT one_pos))))))))))) x0 n0
  obtain ⟨k, k2, J, j1, j2, j3, tu⟩ := sz ρ a4
  have rt (μ : Qb p) : ∃ ϖ : Qb p, ϖ ^ n * lm = -μ ∧ ‖ϖ‖ ^ n * ‖lm‖ = ‖μ‖ := (IsAlgClosed.exists_pow_nat_eq (-μ / lm) n0.bot_lt).imp fun ϖ o => by
    rw [← norm_pow, ← norm_mul, o, div_mul_cancel₀ _ lm0, norm_neg]; exact ⟨rfl, rfl⟩
  obtain ⟨f, μ, fc, μ1, mx⟩ := cl k k2 J j1 ((rt ((ζ k - 1) ^ J)).elim fun ϖ ⟨_, o⟩ => by
    rw [norm_pow] at o
    rw [pow_mul, ← o]; exact (hR _ (norm_nonneg ϖ) (o ▸ j2) (o ▸ j3)).2.2.2.2.2.1)
  obtain ⟨ϖ, hϖ, nϖ⟩ := rt μ
  rw [← μ1] at j2 j3 tu
  obtain ⟨r0, r1, r2, r3, r4, -, r6, r7, r8, r9, ϖ2, ϖ1⟩ := hR _ (norm_nonneg ϖ) (nϖ ▸ j2) (nϖ ▸ j3)
  rw [pow_succ' ‖ϖ‖ n, mul_assoc] at r6
  clear hR cl sz hm sc
  rw [nϖ] at r6 r8 r9
  rw [pow_one, mul_one] at r7
  have ϖ0 := norm_pos_iff.1 ϖ2
  have μ2 : 0 < ‖μ‖ := nϖ ▸ mul_pos (pow_pos ϖ2 n) x0
  have al := fun y => CurveTowers.T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (s := y)
  obtain ⟨⟨w, ck⟩, hc⟩ := exists_valuation_sub_lt_one_of_circle X.odd al nv.1 nv.2 s₂ (dk_smul₂ dk _) ϖ0 ϖ1
  have ck₀ : crC p W₀ s ‖ϖ‖ w := ⟨ck.1, ck.2.1, fun a o => ck.2.2 a (le o)⟩
  obtain ⟨S, eS⟩ : ∃ S, ϖ • S = s := ⟨_, smul_inv_smul₀ ϖ0 s⟩
  obtain ⟨sw, uq, W', dk', zz⟩ := hc w S _ ck eS rfl
  have wc := fun c => (ck.2.1 c).1
  have eX : algebraMap _ _ ϖ * ((X.D s)⁻¹ • X.D) S = 1 := by rw [← Algebra.smul_def, ← Derivation.map_smul, eS, d1]
  rw [inv_eq_of_mul_eq_one_left eX] at sw dk'
  have A0 := left_ne_zero_of_mul_eq_one eX
  have gs : T1.H.LiesOverDiscBoundary p w S := ⟨⟨ck.1, wc⟩, fun a => mul_left_cancel₀ ϖ2.ne' (by rw [← abv_smul_eq_norm_mul wc, smul_sub, eS, Algebra.smul_def, ← map_mul, (ck.2.1 _).2, norm_mul, mul_max_of_nonneg _ _ ϖ2.le, mul_one])⟩
  have ws : w s = ‖ϖ‖ := by simpa using (ck.2.1 0).2
  obtain ⟨I, hI, cI, pI, -⟩ := sm p X w S gs
  have IU : X.TowerInertiaSet w ⊆ U := fun d o => mem_of_forall_fixedField_act_eq X.T _ U.isOpen d fun a => circle_inertia_fixes_disc_field nv.2 dk ck ϖ2.le ϖ1 _ (X.T.lin.1 d) ((tower_mem_fixedField_top_iff X.T s).1 s₀.1.1 d) o
  have IV : I ≤ V := fun d o => UV (IU (hI.le o))
  have ow (j) : SetSubgroupPairCondition (I : Set X.P) ((H ⊓ L k).toSubgroup ⊓ LevelSubgroupAt τ j) V := M.mk_on (hi I ⟨inf_le_left.trans HV, fun u o => let ⟨d, a, b⟩ := (on i).2 u o; let ⟨d', a', b'⟩ := (r1 ϖ w rfl ck).2 d (iU a)
    ⟨d', hI.ge a', by simpa using mul_mem b b'.1⟩⟩ (j + k)) le_rfl (fun d o => ⟨⟨o.1, mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ (Nat.le_add_left _ _)).trans (mem_level_iff_pow_dvd.1 o.2))⟩, mem_level_iff_pow_dvd.2 ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (mem_level_iff_pow_dvd.1 o.2))⟩) (inf_le_left.trans (inf_le_left.trans HV))
  have cH' : ∀ d ∈ H ⊓ L k, c d ∈ H ⊓ L k := fun d o => ⟨cH d o.1, mem_level_iff_pow_dvd.2 (ct d ▸ mem_level_iff_pow_dvd.1 o.2)⟩
  obtain ⟨bg, t', t1, e', t2, g, t3, t4⟩ := r0 ϖ w rfl ck₀ I hI
  have l2 := orderComparison_ad z (H ⊓ L k).isOpen ck.1 (ld_of_restrict_character (e := e) (e' := e.comp (inclusion inf_le_left)) z H.isOpen sm gs (H ⊓ L k).isOpen (inv_ne_zero d0) (fun a => ⟨a.2.1, rfl⟩)
    ⟨ld.1, (r4 ϖ w rfl ck).2.mono fun _ a y b => (a y ⟨b.1, fun d => b.2 (inclusion OH d)⟩).trans (pow_one ‖μ‖ ▸ r8)⟩) (ld_of_restrict_character (e' := f.comp (inclusion inf_le_right)) z (isOpen_level_of_continuous cτ) sm gs (H ⊓ L k).isOpen (inv_ne_zero d0) (fun a => ⟨a.2.2, rfl⟩) (mx ϖ w ϖ0 ϖ1 ck₀))
  have w1 : w (lm • s ^ n) = ‖μ‖ := by rw [abv_smul_eq_norm_mul wc, map_pow, ws, mul_comm, nϖ]
  have l3 := (leafData_smul_iff A0).2 (M.mk_nr (ξ' := lm • s ^ n + algebraMap _ _ μ) ck.1 l2 (by
    rw [add_sub_add_right_eq_sub, ← w1]
    refine rl_of_rl_pow gs.1 (C := C) ?_
    rw [HasSameLeadingTerm₂, map_pow, w1, ← sub_add_sub_cancel _ (lm ^ p ^ C • (h * (s ^ n) ^ p ^ C)), ← mul_smul_comm, ← _root_.smul_pow, ← sub_one_mul]
    exact et_alt ck.1 ((congrArg (fun a => w (_ - a)) (by rw [_root_.smul_pow, mul_smul_comm])).trans_lt ((r2 ϖ w rfl ck).trans r9)) (by rw [map_mul, map_pow, w1]; exact mul_lt_of_lt_one_left (pow_pos μ2 _) (r3 ϖ w rfl ck))))
  obtain ⟨G, g1, g2, g3⟩ := exists_continuousOn_additive_extension _ l2.1
  choose q hq using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have n1 : ‖q^[0] (κ * ϖ)‖ = ‖ϖ‖ := (norm_mul _ _).trans (by rw [κ1, one_mul])
  have n3 : ‖-μ * ϖ‖ = ‖ϖ‖ * ‖μ‖ := by rw [norm_mul, norm_neg, mul_comm]
  have κ0 := norm_pos_iff.1 (κ1 ▸ one_pos)
  obtain ⟨γ, hγ⟩ := exists_padicAbsGaloisGroup_restrict ph.1 ph.2.1.1
  have mv : ∀ σ ∈ fixingSubgroup (RingAut X.T.KK) (N ∪ B : Set X.T.KK), (∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ (∀ a ∈ fx (Qb p) X.T.af U, σ a ∈ fx (Qb p) X.T.af U ∧ w (σ a) = w a) ∧ σ '' W.A = W.A := fun σ o => by
    replace o := (_root_.mem_fixingSubgroup_iff _).1 o
    obtain ⟨g, u⟩ := exists_padicAbsGaloisGroup_restrict ph.1 fun a b => o a (.inl b)
    have k : σ '' W.A = W.A := (hB (.ofRingEquiv (f := σ) fun a => o a (.inl a.2)) fun a b => o a (.inr b)).1
    refine ⟨⟨g, u⟩, fun a b => ⟨?_, uq _ (orderComparison_ck ck σ u (o s (.inl sN)) k) a b⟩, k⟩
    obtain ⟨y, y1, y0, y2⟩ := (dk.2.2.2.2.1 a b).1
    rw [← mul_div_cancel_right₀ a y0, map_div₀]
    exact div_mem (dk.mL (k.le ⟨_, y2, rfl⟩)) (dk.mL (k.le ⟨_, y1, rfl⟩))
  subst hn
  refine ⟨H ⊓ L k, inf_le_left, w, _, fun j => q^[j] (κ * ϖ), S, τ, I, ϖ, -μ * ϖ, l / κ ^ (𝓃 + 1), V.toSubgroup.index, 𝓃, 0, G, S ^ (2 * X.g - 2) - 1, H₀, hI, kL k, cH₀,
    ⟨gs, eX, fun o => pn (o.mul_right _), eS ▸ sN, tu ϖ nϖ, ((exists_valuation_sub_lt_one_of_circle X.odd al nv.1 nv.2 s₀ dk₀ ϖ0 ϖ1).2 w S _ ck₀ eS rfl).2.1 _ (orderComparison_ck ck₀ Φ hγ (ph.2.1.1 s sN) Φ₀), U, W', IU, cU, lq,
      by simpa [sub_eq_add_neg] using CurveTowers.T.B.b1_sh X.odd ck.1 wc sw (-1) (by simp), dk', insert S B, fun σ o => ?_⟩, cτ, fun o => pn (o.mul_left _), n1 ▸ ϖ1, n1 ▸ r7.le,
    fun j => ⟨by beta_reduce; rw [Function.iterate_succ_apply', hq], (ro j).imp fun y o => ⟨o.1, n1 ▸ (congrArg (fun a => w (_ - a)) ((mul_smul κ ϖ S).trans (congrArg _ eS))).trans_lt (o.2 _ w ϖ2 ϖ1 ck₀)⟩, index_eq_index_mul_relIndex_of_on (ow j) IV⟩,
    ⟨t', t1, e', t2, g, t3, ?_⟩, by simp [l1, κ1], gp p X N Φ c τ I _ V ph cI pI IV bg (fun d => ⟨cH' d, cV d⟩) ow, ⟨g2, fun a o => ⟨cH' a o, ?_, g3 a o⟩⟩, n3 ▸ mul_le_one₀ ϖ1.le μ2.le (j3.le.trans x1), n3 ▸ r6.le,
    by rw [mul_div_cancel_right₀ _ ϖ0]; exact tu_one_of_norm_eq_pow st ph (z k).1.pow_eq_one (neg_ne_zero.2 (norm_pos_iff.1 μ2)) ((norm_neg μ).trans μ1), ⟨_, g1, ?_⟩, by simp⟩
  · have u : σ.toRingEquiv ∈ fixingSubgroup (RingAut X.T.KK) (N ∪ B : Set X.T.KK) := (_root_.mem_fixingSubgroup_iff _).2 fun a b => b.elim (fun b => σ.commutes ⟨a, b⟩) fun b => o a (Finset.mem_insert_of_mem b)
    exact ⟨image_discRing_eq_of_fix_disc_and_circle nv.2 dk dk' zz _ mv _ u (o S (Finset.mem_insert_self _ _)), fun a b => ((mv _ u).2.1 a b).2⟩
  · beta_reduce
    rw [n1, Function.iterate_zero, id, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ κ0)]
    convert (leafData_smul_iff A0).2 t4 using 1
    · rw [← eS]; simp only [Algebra.smul_def, map_mul, map_pow]; ring
    rw [wc, pow_succ']
  · exact (g1 ⟨_, cH' a o⟩).symm.trans ((congrArg₂ (· + ·) ((e1 ⟨_, cH a o.1⟩).trans ((fE.2 a o.1).2.1.trans (e1 ⟨a, o.1⟩).symm)) (congrArg toAdd (fc ⟨a, o.2⟩ ⟨_, (cH' a o).2⟩ rfl))).trans (g1 ⟨a, o⟩))
  convert l3 using 1
  · rw [← eS, _root_.smul_pow, smul_smul, mul_comm lm, hϖ]; simp only [Algebra.smul_def, map_mul, map_neg]; ring
  rw [n3, wc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
