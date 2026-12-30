import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part23

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
set_option maxHeartbeats 1600000 in
omit hp in
theorem le_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) (ul : N.LimitFieldStatement) (uc : N.ConstantsAndShiftsAreRoots) (ex : CirclesExist) (db : EllipticAuxiliaryLemma) (nc : W.TowerWithMovingConstants) (l1 : W.L1) (l2 : L2) (l3 : L3) (l7 : L7) (du : LimitAuxiliaryLemma) (cp : U.V.LeadInCharP) : M.LeadInFunctionFields := by
  intro p hp Y T t₀ t₀' e ab₀ ok ζ N R m hζ md hO hR rc m0
  classical
  have p2 := Y.odd
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have pp : (0 : ℝ) < p := by positivity
  obtain ⟨Ω, _, _, _, v, na, hv, ex⟩ := ex p T.KK
  replace ex := fun (U : OpenSubgroup Y.Q) le ϖ ρ a b c d => ex (e.f U) _ _ ϖ ρ (ok.2.2 U le).2.1 (coordinate_transcendental_and_deriv_ne_zero ok le).2.1 (coordinate_transcendental_and_deriv_ne_zero ok le).2.2.1 a b c d rfl
  have pn : ‖(p : Qb p)‖ < 1 := padicAlgCl_norm_prime₂ (p := p) ▸ inv_lt_one_of_one_lt₀ p1
  obtain ⟨j, j1, j2⟩ := ((t0_small (π := (p : Qb p) ^ 2) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) pn two_ne_zero) (e.f ⊤).b).and (t0_small (π := (p : Qb p) ^ 4) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) pn four_ne_zero) (e.f ⊤).c)).exists
  obtain ⟨ι₀, d0⟩ := ex ⊤ le_top (p ^ j) 1 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)) le_rfl (by rwa [pow_right_comm, mul_comm, norm_mul, norm_pow] at j1) (by rwa [pow_right_comm, mul_comm, norm_mul, norm_pow, ← one_pow 2] at j2)
  have sm := (db p T.KK _ e.D _ p2 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 _ _ _ _ _ _ (ok.2.2 ⊤ le_top).2.1 (ok.2.2 ⊤ le_top).1 (coordinate_transcendental_and_deriv_ne_zero ok le_top).1 (coordinate_transcendental_and_deriv_ne_zero ok le_top).2.2.2.1 d0).1 (coordinate_transcendental_and_deriv_ne_zero ok le_top).2.2.2.2
  obtain ⟨t, t', α, σ, ab, hα, s1, s2, hap, nc⟩ := nc p Y T t₀ t₀' e ab₀ ok _ ζ (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 hζ _ R.card (fun i => R.equivFin.symm i) sm fun i =>
    ⟨(hR _ (R.equivFin.symm i).2).1, fun j o => R.equivFin.symm.injective (Subtype.ext ((hR _ (R.equivFin.symm i).2).2 _ (R.equivFin.symm j).2 o))⟩
  replace hap : ∀ W ∈ R, ∀ W' ∈ R, W ≠ W' → AreApartOnHighLevels t t' 0 W W' := fun W a W' b n => by simpa using hap (R.equivFin ⟨W, a⟩) (R.equivFin ⟨W', b⟩) (by simpa using n)
  rw [ab₀.2.2.2.2.trans ab.2.2.2.2.symm] at ok rc ex
  obtain ⟨r, V, iV, rV, hr⟩ : ∃ (r : ℕ) (V : Fin r → ValuationSubring T.KK), V.Injective ∧ (∀ W, W ∈ Set.range V ↔ W ≠ e.O ∧ W ∈ R) ∧ R.card = r + 1 :=
    ⟨_, fun i => (R.erase e.O).equivFin.symm i, Subtype.val_injective.comp (Equiv.injective _), fun W => ⟨by rintro ⟨i, rfl⟩; exact mem_erase.1 (Subtype.property _), fun o => ⟨(R.erase e.O).equivFin ⟨W, mem_erase.2 o⟩, by simp⟩⟩, (card_erase_add_one hO).symm⟩
  have mV := fun i => (rV _).1 ⟨i, rfl⟩
  obtain ⟨ε, hε⟩ := ab.2.2.2.1 (ofAdd 1, 1)
  have e1 : t ε = ofAdd 1 := congrArg Prod.fst hε
  have e2 : t' ε = 1 := congrArg Prod.snd hε
  obtain ⟨L⟩ := ul p Ω v p2 na hv
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  replace l3 := l3 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  replace l7 := fun R => l7 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα σ R s1 s2
  obtain ⟨km, -⟩ := exists_km_and_norm_ratio_sub_one_le lu p Y T t t' e ab ok _ ζ (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 hζ α hα
  have big := fun k => powerConvergence_big l1 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα C ε k F e1 e2
  obtain ⟨d, π, la, κ, κ₀, A, C₁, z, g, h, hla, π1, πn, dok, πB, hs, hz, hι⟩ := du p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα N σ ε r V R md s1 s2 e1 e2
    (fun i => ⟨hap _ hO _ (mV i).2 (mV i).1.symm, fun j n => hap _ (mV i).2 _ (mV j).2 (iV.ne n.symm)⟩) (Set.ext fun W => by
      rw [Set.mem_insert_iff, rV]; exact ⟨fun o => (em _).imp_right fun n => ⟨n, o⟩, fun o => o.elim (· ▸ hO) (·.2)⟩) rc nc
  have π0 : π ≠ 0 := norm_pos_iff.1 (πn ▸ Real.rpow_pos_of_pos pp _)
  obtain ⟨γ, hγ⟩ := padicAlgCl_exists_norm_eq_rpow_rat (ζ 1 - 1) (sub_ne_zero.2 ((hζ 1).1.ne_one (by simpa using hp.1.one_lt)))
  have γ0 : 0 < -γ := by have := (Real.rpow_lt_one_iff_of_pos pp).1 (hγ ▸ (norm_primitiveRoot_sub_one_bounds p2 hζ 0).2.1); exact neg_pos.2 (by exact_mod_cast (this.resolve_right fun o => o.1.not_gt p1).2)
  obtain ⟨A₀, hA₀⟩ := padicAlgCl_exists_norm_eq_rpow_rat _ hα.2.1
  obtain ⟨w, m', pm, hm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero m0 A₀.den_nz) p hp.1.ne_one
  obtain ⟨s₀, hs⟩ := eventually_atTop.1 ((hs.and ((big 2).2.1.and (big 0).2.1)).and ((big 2).2.2.eventually_gt_atTop (‖κ‖ + (‖d.f.b‖ + ‖d.f.c‖ + ‖d.f.d‖ + 1))))
  replace hs := fun s => hs (s + s₀) (Nat.le_add_left _ _)
  have hU : ∀ s, ‖d.U (s + s₀)‖ = (p : ℝ) ^ (2 * (-γ * p ^ (s + s₀ + 1) : ℚ) : ℝ) ∧ ‖uu t t' e α L 0 (mv T (ε ^ p ^ (s + s₀)) e.O)‖ = ‖d.U (s + s₀)‖ ∧ ‖d.U (s + s₀) / d.W (s + s₀)‖ ^ 2 * ‖d.U (s + s₀)‖ = 1 := fun s => by
    obtain ⟨⟨o, a, b⟩, c⟩ := hs s
    have q := LimitField₂.HasLimitInField.uq (F.pt ((big 2).1 _)).1 o.1
    have n : ‖d.U (s + s₀)‖ = ‖uu t t' e α L 2 (mv T (ε ^ p ^ (s + s₀)) e.O)‖ := t1_eq (lt_of_le_of_lt (by rw [q]; simp; positivity) c)
    refine ⟨?_, by rw [n, a, b], le_deep o.2.2.1 (n ▸ lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) c)⟩
    rw [n, a, hγ, ← Real.rpow_neg pp.le, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul pp.le]; congr 1; push_cast; ring
  have sq : ∀ M : ℝ, ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), M * r ^ 2 < 1 := fun M =>
    (((continuous_const.mul (continuous_pow 2)).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)
  have tρ : Tendsto (fun ρ : ℚ => (p : ℝ) ^ (-ρ : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.2
    ⟨(tendsto_rpow_atBot_of_base_gt_one _ p1).comp (tendsto_neg_atTop_atBot.comp (tendsto_ratCast_atTop_iff.2 tendsto_id)), .of_forall fun _ => Real.rpow_pos_of_pos pp _⟩
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((tρ.eventually ((l7 ∅ Set.finite_empty (by simp)).2.and ((sq ‖κ₀‖).and ((eventually_all_finset R).2 fun W _ => sq ‖uu t t' e α L 0 W‖)))).and (eventually_gt_atTop 0))
  obtain ⟨s, hx⟩ := (cp p L.K π hp.1 p2 π0 π1 r { d with U := fun s => d.U (s + s₀), W := fun s => d.W (s + s₀), B := fun s => d.B (s + s₀) } la A (fun s => -γ * p ^ (s + s₀ + 1)) C₁ hla dok
    (F.ge.elim fun ι G => by obtain ⟨x, y, Z, a, -, -, -, b⟩ := hι ι G; exact ⟨x, y, Z 0, a, fun l i => ((b i).2.1 l).1⟩) πn
    (((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.1.one_lt : (1 : ℚ) < p)).comp (tendsto_add_atTop_nat (s₀ + 1))).const_mul_atTop γ0) (fun s => ⟨(hs s).1.1.2.2.1, (hU s).1, (hs s).1.1.2.2.2.1⟩) ρ₀ m' pm).exists
  obtain ⟨U1, U2, U3⟩ := hU s
  obtain ⟨⟨⟨cU, cW, -, -, hg⟩, -⟩, -⟩ := hs s
  have aσ := fun k => (big k).1 (s + s₀)
  simp only at hx
  generalize -γ * (p : ℚ) ^ (s + s₀ + 1) = δ at hx U1
  generalize s + s₀ = s at hx U1 U2 U3 cU cW hg aσ
  obtain ⟨Vs, eV⟩ : ∃ Vs, Vs = mv T (ε ^ p ^ s) e.O := ⟨_, rfl⟩
  rw [← eV] at U2 cU cW hg aσ
  have rr : ∀ ρ : ℚ, (p : ℝ) ^ (2 * ρ : ℝ) * ((p : ℝ) ^ (-ρ : ℝ)) ^ 2 = 1 := fun ρ => by rw [← Real.rpow_natCast, ← Real.rpow_mul pp.le, ← Real.rpow_add pp]; convert Real.rpow_zero _ using 2; push_cast; ring
  have far : ∀ ρ < δ, 1 < ‖d.U s‖ * ((p : ℝ) ^ (-ρ : ℝ)) ^ 2 := fun ρ o => by
    rw [← rr ρ, U1]; exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt p1 (mul_lt_mul_of_pos_left (by exact_mod_cast o) two_pos)) (by positivity)
  obtain ⟨x₀, h₀⟩ := hx.exists
  obtain ⟨ρ₁, a₁, b₁, -⟩ := h₀ _ _ rfl rfl
  have nu : ∀ W ∈ R, uu t t' e α L 0 W ≠ uu t t' e α L 0 Vs := fun W m o => ((hρ₀ _ a₁.le).1.2.2 W m).not_gt (by rw [o, U2]; exact far _ b₁)
  have as : ∀ W ∈ R, AreApartOnHighLevels t t' 0 W Vs := fun W m => by
    by_cases n : e.O = W
    · exact n ▸ aσ 0
    have a := hap _ hO W m n
    obtain ⟨b, q, q1, q2⟩ := (((LimitField₂.HasLimitInField.sub (F.pt a).1 (F.pt (aσ 0)).1).ne (sub_ne_zero.2 (nu W m))).and ((a.2.2.and (aσ 0).2.2).filter_mono L.le)).exists
    refine ⟨a.2.1, (aσ 0).2.1, (eventually_ge_atTop b).mono fun c hc o => q ?_⟩
    have : e.u (TowerLevelSubgroup t t' b 0) W = e.u (TowerLevelSubgroup t t' b 0) Vs := (((F.w2 b 0).2.1 _ _ a.2.1 (aσ 0).2.1 q1 q2).1 (conjugatePlaces_mono (fun x y => mem_lv_iff_pow_dvd.2 ⟨(pow_dvd_pow _ hc).trans (mem_lv_iff_pow_dvd.1 y).1, (mem_lv_iff_pow_dvd.1 y).2⟩) o)).1
    simp [us, this]
  have aR : ∀ W ∈ insert Vs (R : Set _), ∀ W' ∈ insert Vs (R : Set _), W ≠ W' → AreApartOnHighLevels t t' 0 W W' := by
    rintro W (rfl | a) W' (rfl | b) n
    exacts [absurd rfl n, ⟨(as _ b).2.1, (as _ b).1, (as _ b).2.2.mono fun _ o q => o (conjugatePlaces_symm q)⟩, as _ a, hap _ a _ b n]
  have OR : e.O ∈ insert Vs (R : Set _) := .inr hO
  have fin := R.finite_toSet.insert Vs
  refine ⟨t, t', σ, ε ^ p ^ s, ab, s1, s2, eV ▸ fun o => nu _ o rfl, (hx.and_eventually (eventually_ne_atTop 0)).mono fun x ⟨hx, x0⟩ => ?_⟩
  rw [← eV, hr]
  clear h₀ hs hU big sq tρ nc hap d0 sm hR rc j1 j2 as nu rV mV dok hγ
  have q1 : 1 < p ^ x := Nat.one_lt_pow x0 hp.1.one_lt
  obtain ⟨u, n, pn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p ^ x + (p ^ x - 1) * (r + 1)) (by omega) p hp.1.ne_one
  rw [mul_comm (p ^ u)] at hn
  obtain ⟨ρ, a₁, b₁, md', pv, hx⟩ := hx _ _ rfl hn.symm
  have N0 : n * p ^ u ≠ 0 := by omega
  have np : n.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp.1).2 pn).symm
  have nm : n.Coprime (m * A₀.den) := hm' ▸ (np.pow_right w).mul_right (Nat.coprime_of_mul_modEq_one _ md')
  obtain ⟨⟨h7, k0, uR⟩, ρ0⟩ := hρ₀ _ a₁.le
  replace far := far _ b₁
  replace rr := rr ρ
  have r0 := Real.rpow_pos_of_pos pp (-ρ : ℝ)
  have r1 : (p : ℝ) ^ (-ρ : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg p1 (by exact_mod_cast neg_neg_of_pos ρ0)
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Qb p) ^ ρ.num) ρ.den_pos
  choose c hc using fun a => IsAlgClosed.exists_pow_nat_eq ω (pow_pos hp.1.pos a)
  have cn : ∀ a, ‖c a‖ ^ p ^ a = (p : ℝ) ^ (-ρ : ℝ) := fun a => (pow_left_inj₀ (by positivity) r0.le ρ.den_nz).1 (by
    rw [← norm_pow, hc, ← norm_pow, hω, norm_zpow, padicAlgCl_norm_prime₂, inv_zpow', ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul pp.le]; congr 1; exact_mod_cast by rw [neg_mul, ρ.mul_den_eq_num]; simp)
  have cv : ∀ a, ‖c a / α a‖ = (p : ℝ) ^ ((-ρ / p ^ a - A₀ - a : ℚ) : ℝ) := fun a => by
    rw [norm_div, (hα.2.2 a).1, hA₀, (Real.pow_rpow_inv_natCast (norm_nonneg (c a)) (pow_ne_zero a hp.1.ne_zero)).symm, cn, ← Real.rpow_mul pp.le, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_add pp, ← Real.rpow_sub pp]; congr 1; push_cast; ring
  generalize (p : ℝ) ^ (-ρ : ℝ) = ϱ at h7 k0 uR far rr r0 r1 cn
  have c0 : ∀ a, c a ≠ 0 := fun a o => r0.ne (by rw [← cn a, o, norm_zero, zero_pow (pow_ne_zero _ hp.1.ne_zero)])
  obtain ⟨c', lc, nc'⟩ := exists_mapsIntoFinitePadicExtension_of_tendsto (L := L) hv (tendsto_const_nhds.congr fun a => (cn a).symm)
  have c'0 : c' ≠ 0 := norm_pos_iff.1 (nc' ▸ r0)
  have ac : ∀ a, α a * (c a / α a) = c a := fun a => mul_div_cancel₀ _ (F.a0 a)
  have : Nonempty (T.KK →ₐ[Qb p] Ω) := ⟨ι₀⟩
  have h70 := h7 (c / α) c' ((funext ac : α * (c / α) = c).symm ▸ lc) nc'
  obtain ⟨ι, dp⟩ := exists_seq_of_eventually_exists (h70.1.mono fun a o => ex (lvO ab a 0) (ker_inf_ker_le_level a 0) (c a / α a) _ (div_ne_zero (c0 a) (F.a0 a))
    (by rw [Pi.div_apply, ac]; exact le_of_pow_le_pow_left₀ (pow_ne_zero a hp.1.ne_zero) zero_le_one (by rw [cn, one_pow]; exact r1.le)) o.1 o.2)
  have G := (h70.2 ι _ dp).1
  obtain ⟨xx, yy, Z, pt, hi, lx, ly, hZ⟩ := hι ι G
  have nx : ‖tr p 2 xx - κ₀‖ * ϱ ^ 2 = 1 := by
    have := tendsto_nhds_unique (LimitField₂.HasLimitInField.nrm (lx.mul ((isTowerLimit_algebraMap_iff.2 lc).pow 2))) ((tendsto_const_nhds (x := 1)).congr' (dp.mono fun a o => by
      have q : v (ι a (e.x (TowerLevelSubgroup t t' a 0))) * ‖c a / α a‖ ^ 2 = 1 := o.2.2.1
      refine (one_pow (p ^ a)).symm.trans (congrArg (· ^ p ^ a) (q.symm.trans ?_)); simp [xs, Algebra.smul_def, hv]; ring))
    rwa [norm_mul, norm_pow, nc'] at this
  have lt : ‖κ₀‖ < ‖tr p 2 xx - κ₀‖ := lt_of_mul_lt_mul_right (nx ▸ k0) (by positivity)
  have xn0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt lt)
  have nt : ‖tr p 2 xx‖ = ‖tr p 2 xx - κ₀‖ := t1_eq (by simpa using lt)
  obtain ⟨k, J, κ', hκ', Ψ, hΨ, hS⟩ := hx xx yy Z pt hi (mul_right_cancel₀ (pow_ne_zero 2 r0.ne') (by rw [rr, nt, nx]))
  obtain ⟨S1, S2⟩ := hS ((tr p 2 xx - κ₀) / tr p 2 yy * (tr p 2 xx / (tr p 2 xx - κ₀))) (by field_simp)
  obtain ⟨S1, S2⟩ := le_alg (by rw [div_sub_one xn0, sub_sub_cancel, norm_div]; exact (div_lt_one (norm_pos_iff.2 xn0)).2 lt) S1 S2
  have y0 : tr p 2 yy ≠ 0 := fun o => by rw [o, div_zero, zero_pow N0] at S1; simp at S1
  have lX : IsTowerLimit L ι (fun a => (c a / α a)⁻¹ • (-e.x (TowerLevelSubgroup t t' a 0) / e.y (TowerLevelSubgroup t t' a 0))) _ := ((lx.div ly y0).neg.div (isTowerLimit_algebraMap_iff.2 lc) c'0).cg (.of_forall fun a => by
    have := F.a1 a
    simp only [xs, ys, Pi.div_apply, Pi.neg_apply, Algebra.smul_def, map_inv₀, map_div₀, map_pow]; field_simp)
  have nX := tendsto_nhds_unique (LimitField₂.HasLimitInField.nrm lX) ((tendsto_const_nhds (x := 1)).congr' (dp.mono fun a o => by
    have q : v (ι a (_ - _)) = _ := o.2.1 0
    rw [map_zero, sub_zero, norm_zero, max_eq_left zero_le_one] at q
    exact ((congrArg (· ^ p ^ a) q).trans (one_pow _)).symm))
  obtain ⟨X, eX⟩ : ∃ X, (tr p 2 xx - κ₀) / tr p 2 yy = -c' * X := ⟨-((tr p 2 xx - κ₀) / tr p 2 yy) / c', by field_simp⟩
  rw [eX] at S1 S2 lX nX
  rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ c'0] at lX nX
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (-(-1) ^ (n * p ^ u) * κ' * c' ^ (n * p ^ u)) (Nat.pos_of_ne_zero N0)
  have nθ : ‖θ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0).1 (by rw [← norm_pow, hθ, ← S1]; simp [nX])
  have θ0 : θ ≠ 0 := by rintro rfl; simp at nθ
  have UW : ∀ B : Subfield L.K, (∀ a k, IsCompatibleSequence a → L.Lc a k → k ∈ B) → d.U s / d.W s ∈ B := fun B o => div_mem (by simpa using add_mem (o _ _ (F.cm _ _ (aσ 2)).1 cU) (πB B o).2) (o _ _ (F.cm _ _ (aσ 2)).2 cW)
  obtain ⟨B, hB, hB'⟩ := le_ex hv na p2 L
  obtain ⟨θs, lθ, θ1⟩ := hB' _ (Set.pair_subset (πB B hB).1 (UW B hB)) θ _ N0 _ (mul_mem (neg_mem (pow_mem (neg_mem (one_mem _)) _)) hκ') c c' lc (fun a => nc'.symm ▸ cn a) hθ nθ
  have lϖ : L.Lc (α * (c / α / θs)) (c' / θ) := (LimitField₂.HasLimitInField.div lc lθ θ0).cg (.of_forall fun a => by simp only [Pi.div_apply, Pi.mul_apply, ← mul_div_assoc (α a) _ (θs a), ac, map_div₀])
  have nϖ : ‖c' / θ‖ = ϱ := by rw [norm_div, nθ, nc', div_one]
  have ci := ((h7 _ _ lϖ nϖ).2 ι _ ((dp.and θ1).mono fun a o => le_dp (isNonarchimedean_comp_and_apply_algebraMap na hv _).2 o.1 o.2)).2
  have lX' := ((isTowerLimit_algebraMap_iff.2 lθ).mul lX).cg (g := fun a => θs a • (c a / α a)⁻¹ • (-e.x (TowerLevelSubgroup t t' a 0) / e.y (TowerLevelSubgroup t t' a 0))) (.of_forall fun a => (Algebra.smul_def _ _).symm)
  have q0 : d.U s / d.W s ≠ 0 := fun o => by simp [o] at U3
  have qϱ : ‖d.U s / d.W s‖ < ϱ := lt_of_pow_lt_pow_left₀ 2 r0.le (lt_of_mul_lt_mul_right (by rwa [U3, mul_comm]) (norm_nonneg (d.U s)))
  rw [show -d.W s / d.U s = -(d.U s / d.W s)⁻¹ by rw [inv_div, neg_div]] at S2
  have QC := UW C fun a k _ o => (F.mem k).2 ⟨a, o⟩
  generalize d.U s / d.W s = Q at q0 qϱ S2 QC
  obtain ⟨i, hi⟩ : ∃ i, p ^ x = i + 1 := ⟨p ^ x - 1, by omega⟩
  have ϖ0 := div_ne_zero c'0 θ0
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((-Q / (c' / θ)) ^ i) (pow_pos hp.1.pos x)
  have b0 : b ≠ 0 := fun o => pow_ne_zero i (div_ne_zero (neg_ne_zero.2 q0) ϖ0) (by rw [← hb, o, zero_pow (by omega)])
  have b1 : ‖b‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (n := p ^ x) (by omega)).1 (by
    rw [← norm_pow, hb, norm_pow, norm_div, nϖ, norm_neg]; exact pow_lt_one₀ (by positivity) ((div_lt_one r0).2 qϱ) (by omega))
  obtain ⟨bs, lb⟩ := (F.mem b).1 (F.alg b (.of_pow (pow_pos hp.1.pos x) (hb ▸ isAlgebraic_algebraMap (⟨_, pow_mem (div_mem (neg_mem QC) ((F.mem _).2 ⟨_, lϖ⟩)) i⟩ : C))))
  obtain ⟨ur, hur⟩ := km t' (k + 2 + 1) ab.2.2.1
  have adj := fun R y x => le_adj (R := R) (y := y) (x := x) ab ok G s1 s2 hζ hur ((l3 (k + 2) _).2.1 fun _ => hur)
  have sz : ∀ i : ℤ, t (σ ^ i) = 1 := fun i => by simp [s1]
  have tls : ∀ R (y : ℕ → T.KK) (x : ℤ → L.K) (i : ℤ), (∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a (k + 2)) (TowerLevelSubgroup t t' a 0) R (y a)) → (∀ i : ℤ, IsTowerLimit L ι (T.af (σ ^ i) ∘ lf e α y) (x i)) → LimitRepresentationCondition L ι σ (fun a => Lo t t' e σ a (k + 2) (α a) R) (sh x i) := fun R y x i a b =>
    adj R (T.af (σ ^ i) ∘ y) _ (a.mono fun a o => o.tl (lv_normal a _) (mem_level_zero_of_eq_one (sz i) a)) fun j => by rw [lf_af_comp_eq_af_comp_lf ok]; exact (b (j + i)).cg (.of_forall fun a => by simp only [Function.comp, zpow_add, tower_action_mul₂])
  have hh : ∀ l k, ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a (k + 2)) (TowerLevelSubgroup t t' a 0) (insert Vs ↑R) (h l a) := fun l k => (hz 0).mono fun a o => (o.2 l).mono (level_antitone₂ a (by omega)) (fun W m => ⟨W, .inr m, conjugatePlaces_refl⟩) le_rfl
  obtain ⟨Φ, hΦ, lΦ⟩ := le_lift (L := L) (ι := ι) (σ := σ) (A := fun a => Lo t t' e σ a (k + 2) (α a) {e.O}) (B := fun a => Lo t t' e σ a (k + 2) (α a) (insert Vs ↑R))
    (by rintro _ ⟨i, rfl⟩; exact tls _ _ _ i ((hz k).mono fun _ o => o.1) fun i => (hZ i).1 k) (by
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact adj _ _ _ (hg.mono fun a o => o.mono (level_antitone₂ a (by omega)) (by rintro _ (rfl | rfl); exacts [⟨_, OR, conjugatePlaces_refl⟩, ⟨_, .inl rfl, conjugatePlaces_refl⟩]) le_rfl) fun i => (hZ i).2.2 s
      have hN : ∀ᶠ a in L.F, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a 0) (TowerLevelSubgroup t t' a 0) (insert Vs ↑R) ((∏ j ∈ range (p ^ 2), T.af (σ ^ j) ∘ h l) a) := (hh l 0).mono fun a o => by
        have := o.nrm (lv_normal a _) ((pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl) (mem_level_zero_of_eq_one s1 a)
        rw [← show TowerLevelSubgroup t t' a 0 = TowerLevelSubgroup t t' a (0 + 2) ⊔ Subgroup.zpowers σ by simpa using lv_eq_lv_add_sup_zpowers (a := a) (k := 0) s1 s2 2] at this; simpa [-map_pow] using this
      refine adj _ _ _ (hN.mono fun a o => o.mono (level_antitone₂ a (Nat.zero_le _)) (fun W m => ⟨W, m, conjugatePlaces_refl⟩) le_rfl) fun i => (isTowerLimit_sum (range (p ^ 2)) fun j _ => ((hZ j).2.1 l).2).cg ((hN.and (hh l 0)).mono fun a o => ?_)
      rw [Function.comp, tower_mem_fixedField_iff₂.1 (logForm_mem_fixedField ok o.1.2.1) _ (mem_level_zero_of_eq_one (sz i) a), logForm_prod _ fun j _ => by simpa [-map_pow] using o.2.1]
      simp only [lf_af_comp_eq_af_comp_lf ok, zpow_natCast]) (by rintro _ ⟨⟨l, i⟩, rfl⟩; exact tls _ _ _ i (hh l k) fun i => ((hZ i).2.1 l).2) hΨ
  have fin' := LimitField₂.HasLimitInField.lt ((((((isTowerLimit_algebraMap_iff.2 lϖ).div (isTowerLimit_algebraMap_iff.2 lb) b0).pow (p ^ x * p ^ J)).mul (isTowerLimit_sum (range (p ^ (k + 2))) fun j _ => lΦ j)).mul (lX'.pow ((2 * p ^ x - 1) * p ^ J))).sub
    (((lX'.pow (n * p ^ u)).sub (.of (f := 1) LimitField₂.hasLimitInField_one)).pow (p ^ J))) LimitField₂.hasLimitInField_one (by
      rw [norm_one]; convert S2 using 3
      · rw [mul_right_comm, pow_mul, pow_mul, ← mul_pow]; congr 2
        rw [div_pow, hb, hi, show 2 * (i + 1) - 1 = 2 * i + 1 by omega, Nat.add_sub_cancel, ← inv_neg, inv_pow, div_pow (-Q), show -c' * X = -(c' / θ * (θ * X)) by field_simp, (odd_two_mul_add_one i).neg_pow]
        have := pow_ne_zero i (neg_ne_zero.2 q0)
        generalize (-Q) ^ i = q at this; generalize c' / θ = w at ϖ0; generalize θ * X = X'; field_simp; ring
      · rw [mul_pow, hθ, mul_pow, neg_pow c']; ring)
  have far' : ∀ᶠ a in L.F, ∀ W ∈ insert Vs (R : Set _), W = e.O ∨ ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) e.O W ∧ ‖us t t' e α 0 W a * c a ^ 2‖ ≠ 1 ∧ ∀ W' ∈ insert Vs (R : Set _), PlaceRelationOverLayer T (TowerLevelSubgroup t t' a 0) W W' → W = W' := (eventually_all_finite fin).2 fun W m => by
    by_cases n : W = e.O
    · exact .of_forall fun _ => .inl n
    have a := aR _ OR W m (Ne.symm n)
    refine ((a.2.2.filter_mono L.le).and (((le_lb hv (mapsIntoFinitePadicExtension_mul (F.pt a).1 (lc_pow_of_lc lc 2))).2.1 ?_).and ((eventually_all_finite fin).2 fun W' m' => ?_))).mono fun _ => .inr
    · rw [norm_mul, norm_pow, nc']; rcases m with rfl | m; exacts [(U2 ▸ far).ne', (uR W m).ne]
    · by_cases n' : W = W'
      exacts [.of_forall fun _ _ => n', ((aR W m W' m' n').2.2.filter_mono L.le).mono fun _ o q => absurd q o]
  refine ⟨k + 2, J, n, u, by omega, hn.symm, np.mul_right nm.coprime_mul_right_right, fun β β1 => ?_⟩
  obtain ⟨a, ⟨o1, o2, o3, o4⟩, o5, o6, o7, o8⟩ := ((((l7 _ fin (by rwa [Set.insert_eq_of_mem OR])).1 ι (k + 2) β β1 G).and ((ci β β1).and (θ1.and hΦ))).and (fin'.and (far'.and (((le_lb hv lb).1 b1).and ((le_lb hv lb).2.2 b0 β β1))))).exists
  have nϖ : ‖(c / α / θs) a‖ = ‖c a / α a‖ := by rw [Pi.div_apply, norm_div, o3, div_one]; rfl
  obtain ⟨g', z', g1, g2, g3, g4⟩ := exists_coprime_pow_eq_prime_zpow np nm.coprime_mul_left_right ρ0.ne' pv (nϖ.trans (cv a))
  refine ⟨a, g', z', v.comp (ι a).injective, α a, _, θs a • (c a / α a)⁻¹ • (-e.x (TowerLevelSubgroup t t' a 0) / e.y (TowerLevelSubgroup t t' a 0)), (isNonarchimedean_comp_and_apply_algebraMap na hv _).1, (isNonarchimedean_comp_and_apply_algebraMap na hv _).2, g1, g2, g3, g4, ?_⟩
  rintro _ rfl
  refine ⟨o1, ⟨o2.1, o2.2.1, o2.2.2.1, fun W m => (o6 W m).imp_right fun q => ⟨q.1, ?_, q.2.2⟩, o2.2.2.2.2⟩, bs a, (2 * p ^ x - 1) * p ^ J, o8, o7.le, Φ a, o4, ?_⟩
  · convert q.2.1 using 1; rw [nϖ, us]; simp only [norm_mul, norm_div, norm_pow]; ring
  · refine lt_of_eq_of_lt (congrArg (fun x => v (ι a x)) ?_) (o5.trans_eq v.map_one)
    rw [Algebra.smul_def, map_pow, map_div₀]; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Pi.one_apply, Finset.sum_apply, Function.comp, zpow_natCast]
end ProPGrothendieck.CurveTowers.U.M
