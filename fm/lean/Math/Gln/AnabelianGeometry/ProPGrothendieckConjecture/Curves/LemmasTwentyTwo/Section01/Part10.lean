import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements)
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo HasSameResidue)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
  (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {V : OpenSubgroup Y.Q} {x m m' : T.KK} (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x) (x1 : v (D x) = 1) {χ e₀ : V.toSubgroup →* Multiplicative ℤ_[p]} (lm : IsLeadApproximation T v D ζ χ m 1) (m1 : v m = 1)
include na cv z sm x1 lm m1
theorem e2_ex (fn : W.NormFormsOnRadicialLayer) {I : Subgroup Y.Q} (hI : (I : Set Y.Q) = DistinguishedElements T v) (cI : IsClosed (I : Set Y.Q)) : ∃ d : V.toSubgroup, d.1 ∈ I ∧ χ d = ofAdd 1 := by
  obtain ⟨y, ky⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z V χ lm.1 1
  have cω : HasSameResidue v (p ^ 1 * D y / y) m := ⟨m1.le, W.abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm lm ky (by rw [v.map_mul, x1, mul_one, pow_one]; exact (W.abv_prime_eq_inv_pos_lt_one cv).2.2)⟩
  obtain ⟨-, g, gI, g1, -⟩ := W.exists_lead_hasSameResidue_in_layer na cv z sm fn ky rfl ((cω.one na m1).trans x1.symm)
  exact e2_d lm.1 cI (hI.ge gI) (pow_one (p : ℤ_[p]) ▸ g1)
set_option maxHeartbeats 800000 in
theorem norm_lift_difference_layer (lu : K.SmoothLayersFormModPower) (fn : W.NormFormsOnRadicialLayer) (mV : m ∈ fx (Qb p) T.af V) (lm' : IsLeadApproximation T v D ζ e₀ m' 1) (m1' : v m' ≤ 1) (mV' : m' ∈ fx (Qb p) T.af V) (dm : v (D (m' / m)) = 1) {d : V.toSubgroup} (hd : χ d = ofAdd 1) {k : ℕ} (k2 : 2 ≤ k)
    {E : B.CharacterLevelSubgroup₂ χ k →* Multiplicative ℤ_[p]} (cE : Continuous E) (nm : NormCongruentModulo e₀ E p) :
    ∃ α, v α = 1 ∧ HasSameResidue v (α ^ p ^ k) (D (m' / m) / m) ∧ ∀ G : B.CharacterLevelSubgroup₂ χ k →* Multiplicative ℤ_[p], Continuous G → (∀ a a' : B.CharacterLevelSubgroup₂ χ k, a'.1 = d.1⁻¹ * a.1 * d.1 → (p : ℤ_[p]) ^ (k + 1) ∣ (G a).toAdd - p ^ k * ((E a').toAdd - (E a).toAdd)) →
      IsLeadApproximation T v D ζ G ((ζ k - 1) • (α * m)) ‖ζ k - 1‖ := by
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
  obtain ⟨op, g, -, -, b1, b2⟩ := W.exists_lead_hasSameResidue_in_layer na cv z sm fn ky hω.symm (vω.trans x1.symm)
  rw [vω] at b2
  obtain ⟨μ, lμ, cμ⟩ := b2 e₀ m' E cE nm lm' m1'
  let O : OpenSubgroup Y.Q := ⟨_, op⟩
  have OV : O.toSubgroup ≤ V.toSubgroup := Subgroup.map_subtype_le _
  obtain ⟨s, hs⟩ := (ex O OV).1
  have sB : v (p ^ k * D s) ≤ 1 := by simpa only [map_div₀, vω, div_one] using (b1 _ hs.1.1 hs.1.2.1).2.1
  have zp := abs_prime_lt_norm_rootOfUnity_sub_one na cv z k2
  have ρ0 : 0 < ‖ζ k - 1‖ := p0.trans zp
  have c0 : ζ k - 1 ≠ 0 := norm_pos_iff.1 ρ0
  obtain ⟨n, n4, n5⟩ := (lμ.2.and (K.eventually_pow_mul_lt p1 (D s) ρ0)).exists
  obtain ⟨u, hu⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z O _ lμ.1 n
  have q0 := pow_ne_zero k hp.1.ne_zero
  have rt : ∀ {c d : T.KK}, HasSameResidue v (c ^ p ^ k) d → v c ≤ 1 := fun h => (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ h.le na)
  have h1 : HasSameResidue v (p ^ n * D u / u / ω) (μ / ω) := ⟨rt cμ, by rw [← sub_div, map_div₀, vω, div_one]; exact n4 u hu⟩
  have ωO : ω ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun g o => (tower_mem_fixedField_iff T _ _).1 ωV g (OV o)
  have aO := div_mem (W.logDeriv_kummerRoot_mem_and_abv_le z hs hu).1 ωO
  obtain ⟨h2, h3, -⟩ := b1 _ aO (h1.le na)
  have iω := cω.inv na m1
  replace h2 := h2 _ (div_mem mV' mV) (((h1.pow na _).tr na cμ).tr na (by simpa only [div_eq_mul_inv] using (HasSameResidue.rf m1').mul na iω))
  have hg : T.af d y = ζ k • y := by rw [ky.2, hd, pow_appr_eq_pow_of_toZModPow_eq (a := 1) (z k).1.pow_eq_one (by simp), pow_one]
  have h4 := (W.hasSameResidue_action_sub_derivation na cv z sm k0 (W.kummerRoot_pow_mem_and_fixed_by_ker z ky).1 hω.symm (vω.trans x1.symm) d.2 hg (fun g o q => (tower_mem_fixedField_iff T _ _).1 aO g ((W.mem_mapsIntoFinitePadicExtension_iff_fixes_root z ky ⟨g, o⟩).2 q)) (h1.le na)).2
  generalize hA : (p : T.KK) ^ n * D u / u = A at h1 aO h2 h3 h4
  generalize (p : T.KK) ^ k * D (A / ω) / ω = α at h2 h3 h4
  replace h2 := h2.tr na (show HasSameResidue v (D (m' / m) / ω) (D (m' / m) / m) by rw [div_eq_mul_inv (D (m' / m)) ω, div_eq_mul_inv (D (m' / m)) m]; exact (HasSameResidue.rf dm.le).mul na iω)
  have vα : v α = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) q0).1 (v.map_pow _ _ ▸ h2.one na (by rw [map_div₀, dm, m1, div_one]))
  refine ⟨α, vα, h2, fun G cG hG => ?_⟩
  have nO : ∀ a ∈ O, d.1⁻¹ * a * d.1 ∈ O := fun a o => (W.mem_mapsIntoFinitePadicExtension_iff_dvd (d⁻¹ * ⟨a, OV o⟩ * d)).2 (by simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (W.mem_mapsIntoFinitePadicExtension_iff_dvd ⟨a, OV o⟩).1 o)
  let φ : O.toSubgroup →* O.toSubgroup := .mk' (fun a => ⟨_, nO a a.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  have cφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
  have u0 := (_root_.map_ne_zero (T.af d.1)).2 hu.1
  have k3 : Km T ζ ((E ^ p ^ k).comp φ / E ^ p ^ k) n (T.af d u / u) := W.kummerRoot_div z ⟨u0, fun a => by rw [← fieldAction_smul, MonoidHom.comp_apply, ← hu.2]; simp [φ]⟩ hu
  have f3 : p ^ n * D (T.af d u / u) / (T.af d u / u) = T.af d A - A := by rw [W.m2_q u0 hu.1, dc d d.2, ← hA]; simp
  have c3 : Continuous ((E ^ p ^ k).comp φ / E ^ p ^ k) := (lμ.1.comp cφ).div' lμ.1
  have f4 := ((lu p Y T v D ζ O s na cv z hs).2.2.2 _ n c3).2 _ _ k3 n5
  rw [f3] at f4
  have h5 : v (T.af d A - A - (ζ k - 1) • (α * m)) < ‖ζ k - 1‖ := by
    rw [map_div₀, (tower_mem_fixedField_iff T _ _).1 ωV d d.2, ← sub_div] at h4
    rw [show T.af d A - A - (ζ k - 1) • (α * m) = (ζ k - 1) • (((ζ k - 1)⁻¹ • ((T.af d A - A) / ω) - α) * ω + α * (ω - m)) by
      rw [smul_add, sub_mul, smul_mul_assoc, div_mul_cancel₀ _ ω0, smul_sub, smul_inv_smul₀ c0, mul_sub, smul_sub]; ring, abv_smul_eq_norm_mul cv]
    exact mul_lt_of_lt_one_right ρ0 (et_alt na (by rwa [v.map_mul, vω, mul_one]) (by rw [v.map_mul, vα, one_mul]; exact cω.2))
  have f5 : IsLeadApproximation T v D ζ ((E ^ p ^ k).comp φ / E ^ p ^ k) ((ζ k - 1) • (α * m)) ‖ζ k - 1‖ := ⟨f4.1, f4.2.mono fun j o w i => sub_add_sub_cancel (_ : T.KK) (T.af d A - A) _ ▸ st_lt na (o w i) h5⟩
  have f6 : IsLeadApproximation T v D ζ (G / ((E ^ p ^ k).comp φ / E ^ p ^ k)) 0 ‖ζ k - 1‖ := e2_sl (O := O) na cv z hs (cG.div' c3) (k + 1) (fun a => by
    convert hG a (φ a) rfl using 1
    simp only [MonoidHom.div_apply, MonoidHom.comp_apply, MonoidHom.pow_apply, toAdd_div, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; ring) (by
    rw [pow_succ', mul_assoc, v.map_mul]; exact (mul_le_of_le_one_right p0.le sB).trans_lt zp)
  have := W.w_ad (O := O) na cv z hs f5 f6
  rwa [add_zero, mul_div_cancel] at this
end ProPGrothendieck.CurveTowers.V
