import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.V ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements)
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo HasSameResidue HasPowerOrderAt)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {V : OpenSubgroup Y.Q} {x m m' : T.KK} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x) (x1 : v (D x) = 1) {χ e₀ : V.toSubgroup →* Multiplicative ℤ_[p]} (lm : IsLeadApproximation T v D ζ χ m 1) (m1 : v m = 1)
include na cv z sm x1 lm m1
set_option maxHeartbeats 800000 in
theorem leafData_iterated_difference_norm_lift (lu : K.SmoothLayersFormModPower) (fn : W.NormFormsOnRadicialLayer) (mV : m ∈ fx (Qb p) T.af V) (lm' : IsLeadApproximation T v D ζ e₀ m' 1) (m1' : v m' ≤ 1) (mV' : m' ∈ fx (Qb p) T.af V) (dm : v (D (m' / m)) = 1) {d : V.toSubgroup} (hd : χ d = ofAdd 1) {k : ℕ} (k2 : 2 ≤ k)
    {E : CurveTowers.T.B.CharacterLevelSubgroup₂ χ k →* Multiplicative ℤ_[p]} (cE : Continuous E) (nm : NormCongruentModulo e₀ E p) {ε : Y.Q → ℤ_[p]} (hε : ∀ a, (E a).toAdd = ε a) {J : ℕ} (hJ : J ≡ 1 [MOD p - 1]) :
    ∃ α, v α = 1 ∧ HasSameResidue v (α ^ p ^ k) (D (m' / m) / m) ∧ ∃ f : CurveTowers.T.B.CharacterLevelSubgroup₂ χ k →* Multiplicative ℤ_[p], (∀ a, (f a).toAdd = p ^ k * (fun (G : _ → ℤ_[p]) y => G (d.1⁻¹ * y * d) - G y)^[J] ε a) ∧
      IsLeadApproximation T v D ζ f ((ζ k - 1) ^ J • (α * m)) (‖ζ k - 1‖ ^ J) := by
  obtain ⟨p0, p1⟩ := (W.abv_prime_eq_inv_pos_lt_one cv).2
  have k0 : k ≠ 0 := by omega
  obtain ⟨-, dc, ex, -⟩ := lu p Y T v D ζ V x na cv z sm
  obtain ⟨y, ky⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z V χ lm.1 k
  have pk : v (p ^ k * D x) < 1 := by rw [v.map_mul, x1, mul_one, v.map_pow]; exact pow_lt_one₀ p0.le p1 k0
  have cω : HasSameResidue v (p ^ k * D y / y) m := ⟨m1.le, W.abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm lm ky pk⟩
  obtain ⟨ωV, -⟩ := W.logDeriv_kummerRoot_mem_and_abv_le z sm ky
  generalize hω : (p : T.KK) ^ k * D y / y = ω at cω ωV
  have vω : v ω = 1 := cω.one na m1
  have ω0 : ω ≠ 0 := v.ne_zero_iff.1 (by simp [vω])
  obtain ⟨op, g, -, g1, b1, b2⟩ := W.exists_lead_hasSameResidue_in_layer na cv z sm fn ky hω.symm (vω.trans x1.symm)
  rw [vω] at b2
  obtain ⟨μ, lμ, cμ⟩ := b2 e₀ m' E cE nm lm' m1'
  let O : OpenSubgroup Y.Q := ⟨_, op⟩
  have OV : O.toSubgroup ≤ V.toSubgroup := Subgroup.map_subtype_le _
  obtain ⟨s, hs⟩ := (ex O OV).1
  have zp := abs_prime_lt_norm_rootOfUnity_sub_one na cv z k2
  have ρ0 : 0 < ‖ζ k - 1‖ := p0.trans zp
  have c0 : ζ k - 1 ≠ 0 := norm_pos_iff.1 ρ0
  obtain ⟨n, n4, n5⟩ := (lμ.2.and (K.eventually_pow_mul_lt p1 (D s) (pow_pos ρ0 J))).exists
  obtain ⟨u, hu⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O _ lμ.1 n
  have q0 := pow_ne_zero k hp.1.ne_zero
  have rt : ∀ {c d : T.KK}, HasSameResidue v (c ^ p ^ k) d → v c ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ h.le na)
  have h1 : HasSameResidue v (p ^ n * D u / u / ω) (μ / ω) := ⟨rt cμ, by rw [← sub_div, map_div₀, vω, div_one]; exact n4 u hu⟩
  have ωO : ω ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun g o => (tower_mem_fixedField_iff T _ _).1 ωV g (OV o)
  have aO := div_mem (W.logDeriv_kummerRoot_mem_and_abv_le z hs hu).1 ωO
  obtain ⟨h2, h3, h4⟩ := b1 _ aO (h1.le na)
  have iω := cω.inv na m1
  replace h2 := h2 _ (div_mem mV' mV) (((h1.pow na _).tr na cμ).tr na (by simpa only [div_eq_mul_inv] using (HasSameResidue.rf m1').mul na iω))
  have J0 : J ≠ 0 := by
    rintro rfl
    have := (Nat.modEq_zero_iff_dvd.1 hJ.symm)
    have := hp.out.two_le
    have := Y.odd
    rw [Nat.dvd_one] at *
    omega
  replace h4 := (h4 J k0 hJ J0).2
  generalize hA : (p : T.KK) ^ n * D u / u = A at h1 aO h2 h3 h4
  generalize (p : T.KK) ^ k * D (A / ω) / ω = α at h2 h3 h4
  replace h2 := h2.tr na (show HasSameResidue v (D (m' / m) / ω) (D (m' / m) / m) by rw [div_eq_mul_inv (D (m' / m)) ω, div_eq_mul_inv (D (m' / m)) m]; exact (HasSameResidue.rf dm.le).mul na iω)
  have vα : v α = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ h2.one na (by rw [map_div₀, dm, m1, div_one]))
  have nO : ∀ a ∈ O, d.1⁻¹ * a * d.1 ∈ O := fun a o => (W.mem_mapsIntoFinitePadicExtension_iff_dvd (d⁻¹ * ⟨a, OV o⟩ * d)).2 (by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (W.mem_mapsIntoFinitePadicExtension_iff_dvd ⟨a, OV o⟩).1 o)
  have gd : g.1⁻¹ * d.1 ∈ O := (W.mem_mapsIntoFinitePadicExtension_iff_dvd (g⁻¹ * d)).2 (by rw [map_mul, map_inv, hd, toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_add_eq_sub, dvd_sub_comm]; exact g1)
  let φ : O.toSubgroup →* O.toSubgroup := .mk' (fun a => ⟨_, nO a a.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  have cφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨f, w, cf, kf, hf, ef⟩ : ∃ (f : O.toSubgroup →* Multiplicative ℤ_[p]) (w : _), Continuous f ∧ Km T ζ f n w ∧ (∀ a, (f a).toAdd = p ^ k * (fun (G : _ → ℤ_[p]) y => G (d.1⁻¹ * y * d) - G y)^[J] ε a) ∧
      p ^ n * D w / w / ω = (fun x => T.af g x - x)^[J] (A / ω) := by
    clear h4 J0 hJ n5
    induction J with
    | zero => exact ⟨E ^ p ^ k, u, lμ.1, hu, fun a => by simp [hε], by rw [hA]; rfl⟩
    | succ J ih =>
      obtain ⟨f, w, cf, kf, hf, ef⟩ := ih
      have w0 := (_root_.map_ne_zero (T.af d.1)).2 kf.1
      refine ⟨f.comp φ / f, _, (cf.comp cφ).div' cf, W.kummerRoot_div z ⟨w0, fun a => by rw [← fieldAction_smul, MonoidHom.comp_apply, ← kf.2]; simp [φ]⟩ kf, fun a => ?_, ?_⟩
      · rw [Function.iterate_succ_apply', MonoidHom.div_apply, toAdd_div, MonoidHom.comp_apply, hf, hf, mul_sub]
        rfl
      have := (tower_mem_fixedField_iff T _ _).1 (div_mem (W.logDeriv_kummerRoot_mem_and_abv_le z hs kf).1 ωO) _ gd
      rw [Function.iterate_succ_apply', ← ef, W.m2_q w0 kf.1, dc d d.2, sub_div]
      congr 1
      rw [← this, ← RingAut.mul_apply (T.af g), ← map_mul, mul_inv_cancel_left, map_div₀, (tower_mem_fixedField_iff T _ _).1 ωV d d.2]
      simp
  have f4 := ((lu p Y T v D ζ O s na cv z hs).2.2.2 _ n cf).2 _ _ kf n5
  rw [← ef] at h4
  generalize (p : T.KK) ^ n * D w / w = C at f4 h4
  have h5 : v (C - (ζ k - 1) ^ J • (α * m)) < ‖ζ k - 1‖ ^ J := by
    rw [show C - (ζ k - 1) ^ J • (α * m) = (ζ k - 1) ^ J • ((((ζ k - 1) ^ J)⁻¹ • (C / ω) - α) * ω + α * (ω - m)) by
      rw [smul_add, sub_mul, smul_mul_assoc, div_mul_cancel₀ _ ω0, smul_sub, smul_inv_smul₀ (pow_ne_zero J c0), mul_sub, smul_sub]; ring, abv_smul_eq_norm_mul cv, norm_pow]
    exact mul_lt_of_lt_one_right (pow_pos ρ0 J) (et_alt na (by rwa [v.map_mul, vω, mul_one]) (by rw [v.map_mul, vα, one_mul]; exact cω.2))
  exact ⟨α, vα, h2, f, hf, f4.1, f4.2.mono fun j o w i => sub_add_sub_cancel (_ : T.KK) C _ ▸ st_lt na (o w i) h5⟩
end
set_option maxHeartbeats 800000 in
theorem e2_of (lu : K.SmoothLayersFormModPower) (fn : W.NormFormsOnRadicialLayer) : T1.B.E2 := by
  rintro p hp Y T v D s - na cv xm dx ζ - - Z z - - sT dk ⟨U, K', τ, Nn, a', cl⟩ m m' ⟨hU, hK, mL, ldm, wm⟩ ⟨-, mV', m1', -⟩ wD k k2 J
  dsimp only at hU hK
  subst hU hK
  rintro d e w hJ - hd nc ⟨e₀, e0, ld'⟩
  dsimp only at ldm hd d ⊢
  obtain ⟨⟨I, hI, cI, -⟩, -, ex, -⟩ := lu p Y T v D ζ ⊤ s na cv z sT
  have x1 : v (D s) = 1 := by rw [dx, v.map_one]
  obtain ⟨-, -, vs⟩ := W.Sm_disc_coordinate Y.odd na cv sT dk
  have ds := x1
  have pt := dk.1
  have s0 : D s ≠ 0 := v.ne_zero_iff.1 (by simp [ds])
  have m1 : v m = 1 := by simpa [ds] using (W.cl_w pt).2 wm
  have m0 : m ≠ 0 := v.ne_zero_iff.1 (by simp [m1])
  replace wD : Z.valuation (D (m' / m) / D s) = 1 := by rwa [dx, div_one]
  have dm : v (D (m' / m)) = 1 := by simpa [ds] using (W.cl_w pt).2 wD
  obtain ⟨d₀, dI, hd'⟩ := e2_ex (V := ⊤) na cv z sT x1 ldm m1 fn hI cI
  have nl : ∀ j (g : Y.Q), ∀ a ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ j, g⁻¹ * a * g ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ j := fun j g a o => (W.mem_mapsIntoFinitePadicExtension_iff_dvd ((⟨g, trivial⟩ : (⊤ : OpenSubgroup Y.Q).toSubgroup)⁻¹ * ⟨a, trivial⟩ * ⟨g, trivial⟩)).2 (by
    simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (W.mem_mapsIntoFinitePadicExtension_iff_dvd (e := τ) ⟨a, trivial⟩).1 o)
  have mo : ∀ j, CurveTowers.T.B.CharacterLevelSubgroup₂ τ (j + 1) ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ τ j := fun j a o => (W.mem_mapsIntoFinitePadicExtension_iff_exists.1 o).elim fun h q => W.mem_mapsIntoFinitePadicExtension_iff_exists.2 ⟨h, (pow_dvd_pow _ j.le_succ).trans q⟩
  have ad : A.P.OrdinarySubgroupMapCondition (CurveTowers.T.B.CharacterLevelSubgroup₂ τ k) (e k) := inf_top_eq (CurveTowers.T.B.CharacterLevelSubgroup₂ τ k) ▸ (nc k).1.2.1
  have cT : CompactSpace (⊤ : OpenSubgroup Y.Q).toSubgroup := isCompact_iff_compactSpace.1 (⊤ : OpenSubgroup Y.Q).isClosed.isCompact
  have fq₁ := ((CurveTowers.T.B.CharacterLevelSubgroup₂ τ k).subgroupOf (⊤ : OpenSubgroup Y.Q).toSubgroup).quotient_finite_of_isOpen ((W.cl_op ldm.1).preimage continuous_subtype_val)
  have fi₁ := ((CurveTowers.T.B.CharacterLevelSubgroup₂ τ k).subgroupOf (⊤ : OpenSubgroup Y.Q).toSubgroup).finiteIndex_of_finite_quotient
  have nm : NormCongruentModulo e₀ (additiveFunctionToMonoidHom ad) 0 := norm_of_compatible_norms hd k e₀ _ fi₁ (e k) (fun _ => rfl) fun a o => (e0 a).trans (eq_sum_conj_norm_tower nc trivial nl mo k a ⟨o, trivial⟩)
  obtain ⟨α, vα, cα, f, hf, lW⟩ := leafData_iterated_difference_norm_lift (V := ⊤) na cv z sT x1 ldm m1 lu fn mL ld' m1' mV' dm hd k2 (continuous_additiveFunctionToMonoidHom ad) (W.isNorm_mod_prime_of_isNorm nm) (ε := e k) (fun _ => rfl) hJ
  have cW := lW.1
  have ρ0 : 0 < ‖(ζ k - 1) ^ J‖ := norm_pow (ζ k - 1) J ▸ pow_pos ((W.abv_prime_eq_inv_pos_lt_one cv).2.1.trans (abs_prime_lt_norm_rootOfUnity_sub_one na cv z k2)) J
  rw [← norm_pow] at lW ⊢
  generalize (ζ k - 1) ^ J = κ at lW ρ0
  have vξ : v (κ • (α * m)) = ‖κ‖ := by rw [abv_smul_eq_norm_mul cv, v.map_mul, vα, m1, mul_one, mul_one]
  refine ⟨f, _, hf, by rw [vξ]; exact lW, vξ, ?_⟩
  have c0 : κ ≠ 0 := norm_pos_iff.1 ρ0
  obtain ⟨s₁, hs₁⟩ := (ex ⟨_, W.cl_op (n := k) ldm.1⟩ le_top).1
  obtain ⟨n, hn⟩ := lW.2.exists
  obtain ⟨u, hu⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z ⟨_, W.cl_op (n := k) ldm.1⟩ _ cW n
  have hΨ := (W.logDeriv_kummerRoot_mem_and_abv_le z hs₁ hu).1
  replace hn := hn u hu
  generalize (p : T.KK) ^ n * D u / u = Ψ at hΨ hn
  have sL := (sT.2.2.2.2 s dk.2.1.1).1
  have cb : HasSameResidue v (κ⁻¹ • Ψ / D s) (α * m / D s) := ⟨by simp [vα, m1, ds], by
    rw [← sub_div, map_div₀, ds, div_one, show κ⁻¹ • Ψ - α * m = κ⁻¹ • (Ψ - κ • (α * m)) by rw [smul_sub, inv_smul_smul₀ c0], abv_smul_eq_norm_mul cv, norm_inv, inv_mul_lt_iff₀ ρ0, mul_one]; exact hn⟩
  have bO : κ⁻¹ • Ψ / D s ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ τ k) := div_mem (SMulMemClass.smul_mem _ hΨ) ((tower_mem_fixedField_iff T _ _).2 fun g _ => (tower_mem_fixedField_iff T _ _).1 sL g trivial)
  obtain ⟨c, cL, cc⟩ := e2_no na hd' k (fun i => hI.le (pow_mem dI i)) fi₁ bO (cb.le na)
  have k' : HasSameResidue v ((α * m / D s) ^ p ^ k) (D (m' / m) / D s * (m / D s) ^ (p ^ k - 1)) := by
    convert cα.mul na (HasSameResidue.rf (a := (m / D s) ^ p ^ k) (by simp [m1, ds])) using 1
    · rw [mul_div_assoc, mul_pow]
    · rw [← pow_sub_one_mul (pow_ne_zero k hp.1.ne_zero) (m / D s)]; field_simp
  have := W.hasPowerOrderAt_smul_mul na cv dk vs ds (C := k) (j := 0) (N := 0) c0 (ξ := D s) ⟨1, 1, one_mem _, by simp, by simp⟩ cL (cc.tr na (cb.pow na _)) k' (by rw [pow_zero, mul_one, map_mul, map_pow, wm, wD, one_pow, one_mul])
  rwa [div_mul_cancel₀ _ s0, Nat.cast_zero, sub_zero] at this
theorem e2_holds : T1.B.E2 := e2_of K.lu_holds₂ (W.fn_of K.lu_holds₂)
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
