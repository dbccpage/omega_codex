import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Finset
open ProPGrothendieck.CurveTowers.A.P (DistinguishedElements)
open ProPGrothendieck.CurveTowers.W (Lw IsTransversal₂ nT NormCongruentModulo HasSameResidue HasPowerOrderAt)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem e2_of (lu : K.SmoothLayersFormModPower) (fn : W.NormFormsOnRadicialLayer) : E2 := by
  rintro p hp Y T v D x - na cv xm dx ζ - - - z - - gd - - - Z s dk - ⟨U, K', τ, Nn, a', cl⟩ m V ⟨hU, hK, mL, ldm, wm⟩ ⟨iV, e₀, m', mV', ld', mW, wD, nc⟩ k k2
  dsimp only at hU hK
  subst hU hK
  dsimp only at ldm nc ⊢
  have sT := gd.1
  obtain ⟨⟨I, hI, cI, -⟩, -, ex, -⟩ := lu p Y T v D ζ ⊤ x na cv z sT
  have sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x := (ex V le_top).2 fun g o => iV o.1
  have x1 : v (D x) = 1 := by rw [dx, v.map_one]
  obtain ⟨-, ds, vs⟩ := W.Sm_disc_coordinate Y.odd na cv sT dk
  rw [x1] at ds
  have pt := dk.1
  have s0 : D s ≠ 0 := v.ne_zero_iff.1 (by simp [ds])
  have m1 : v m = 1 := by simpa [ds] using (W.cl_w pt).2 wm
  have m0 : m ≠ 0 := v.ne_zero_iff.1 (by simp [m1])
  rw [pow_zero, one_mul] at wD
  have dm : v (D (m' / m)) = 1 := by simpa [ds] using (W.cl_w pt).2 wD
  have m1' : v m' ≤ 1 := by simpa [m1] using pt.1 _ mW
  have mV : m ∈ fx (Qb p) T.af V := (tower_mem_fixedField_iff T _ _).2 fun g _ => (tower_mem_fixedField_iff T _ _).1 mL g trivial
  have lm := W.lead_comp_inclusion₂ na cv z (O' := V) le_top sm ldm
  obtain ⟨d, dI, hd⟩ := e2_ex na cv z sm x1 lm m1 fn hI cI
  obtain ⟨e, w, nc, e0⟩ := nc ⟨d.1, trivial⟩ hd d.2
  have hH : ∀ j, B.CharacterLevelSubgroup₂ (τ.comp (Subgroup.inclusion (le_top : V.toSubgroup ≤ (⊤ : OpenSubgroup Y.Q).toSubgroup))) j = B.CharacterLevelSubgroup₂ τ j ⊓ V := fun j => Subgroup.ext fun g => by
    rw [W.mem_mapsIntoFinitePadicExtension_iff_exists, Subgroup.mem_inf, W.mem_mapsIntoFinitePadicExtension_iff_exists]; exact ⟨fun ⟨h, q⟩ => ⟨⟨trivial, q⟩, h⟩, fun ⟨⟨_, q⟩, h⟩ => ⟨h, q⟩⟩
  have hd' : τ ⟨d.1, trivial⟩ = ofAdd 1 := hd
  generalize τ.comp (Subgroup.inclusion (le_top : V.toSubgroup ≤ (⊤ : OpenSubgroup Y.Q).toSubgroup)) = χ at lm hd hH
  have nl : ∀ j (g : Y.Q), ∀ a ∈ B.CharacterLevelSubgroup₂ τ j, g⁻¹ * a * g ∈ B.CharacterLevelSubgroup₂ τ j := fun j g a o => (W.mem_mapsIntoFinitePadicExtension_iff_dvd ((⟨g, trivial⟩ : (⊤ : OpenSubgroup Y.Q).toSubgroup)⁻¹ * ⟨a, trivial⟩ * ⟨g, trivial⟩)).2 (by
    simpa only [map_mul, map_inv, inv_mul_cancel_comm] using (W.mem_mapsIntoFinitePadicExtension_iff_dvd (e := τ) ⟨a, trivial⟩).1 o)
  have mo : ∀ j, B.CharacterLevelSubgroup₂ τ (j + 1) ≤ B.CharacterLevelSubgroup₂ τ j := fun j a o => (W.mem_mapsIntoFinitePadicExtension_iff_exists.1 o).elim fun h q => W.mem_mapsIntoFinitePadicExtension_iff_exists.2 ⟨h, (pow_dvd_pow _ j.le_succ).trans q⟩
  have ad : A.P.OrdinarySubgroupMapCondition (B.CharacterLevelSubgroup₂ χ k) (e k) := hH k ▸ (nc k).1.2.1
  have cV : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have fq := ((B.CharacterLevelSubgroup₂ χ k).subgroupOf V.toSubgroup).quotient_finite_of_isOpen ((W.cl_op lm.1).preimage continuous_subtype_val)
  have fi := ((B.CharacterLevelSubgroup₂ χ k).subgroupOf V.toSubgroup).finiteIndex_of_finite_quotient
  have nm : NormCongruentModulo e₀ (additiveFunctionToMonoidHom ad) 0 := norm_of_compatible_norms hd k e₀ _ fi (e k) (fun _ => rfl) fun a o => (e0 a).trans (eq_sum_conj_norm_tower nc d.2 nl mo k a ((hH k).le o))
  obtain ⟨α, vα, cα, hG⟩ := norm_lift_difference_layer na cv z sm x1 lm m1 lu fn mV ld' m1' mV' dm hd k2 (continuous_additiveFunctionToMonoidHom ad) (W.isNorm_mod_prime_of_isNorm nm)
  have aw : A.P.OrdinarySubgroupMapCondition (B.CharacterLevelSubgroup₂ τ k) (w k) := (nc k).2.1.2.1
  have le : B.CharacterLevelSubgroup₂ χ k ≤ B.CharacterLevelSubgroup₂ τ k := (hH k).le.trans inf_le_left
  have cW : Continuous (additiveFunctionToMonoidHom aw ^ p ^ k) := (continuous_additiveFunctionToMonoidHom aw).pow _
  have lG := hG ((additiveFunctionToMonoidHom aw ^ p ^ k).comp (Subgroup.inclusion le)) (cW.comp (continuous_subtype_val.subtype_mk _)) fun a a' q => by
    have := mul_dvd_mul_left ((p : ℤ_[p]) ^ k) (((nc k).2.2 a ((hH k).le a.2).2).1 (le a.2))
    rw [← pow_succ] at this
    convert this using 1
    simp only [MonoidHom.comp_apply, MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
    show (p : ℤ_[p]) ^ k * w k a.1 - p ^ k * (e k a'.1 - e k a.1) = _
    rw [q]; ring
  have vξ : v ((ζ k - 1) • (α * m)) = ‖ζ k - 1‖ := by rw [abv_smul_eq_norm_mul cv, v.map_mul, vα, m1, mul_one, mul_one]
  have lW : IsLeadApproximation T v D ζ (additiveFunctionToMonoidHom aw ^ p ^ k) ((ζ k - 1) • (α * m)) ‖ζ k - 1‖ := ⟨cW, lG.2.mono fun n a y q => a y ⟨q.1, fun g => q.2 (Subgroup.inclusion le g)⟩⟩
  refine ⟨_, _, by rw [vξ]; exact lW, vξ, ?_⟩
  have ρ0 : 0 < ‖ζ k - 1‖ := (W.abv_prime_eq_inv_pos_lt_one cv).2.1.trans (abs_prime_lt_norm_rootOfUnity_sub_one na cv z k2)
  have c0 : ζ k - 1 ≠ 0 := norm_pos_iff.1 ρ0
  obtain ⟨s₁, hs₁⟩ := (ex ⟨_, W.cl_op (n := k) ldm.1⟩ le_top).1
  obtain ⟨n, hn⟩ := lW.2.exists
  obtain ⟨u, hu⟩ := U.exists_km_of_continuous_openSubgroup (T := T) z ⟨_, W.cl_op (n := k) ldm.1⟩ _ cW n
  have hΨ := (W.logDeriv_kummerRoot_mem_and_abv_le z hs₁ hu).1
  replace hn := hn u hu
  generalize (p : T.KK) ^ n * D u / u = Ψ at hΨ hn
  have sL := (sT.2.2.2.2 s dk.2.1.1).1
  have cb : HasSameResidue v ((ζ k - 1)⁻¹ • Ψ / D s) (α * m / D s) := ⟨by simp [vα, m1, ds], by
    rw [← sub_div, map_div₀, ds, div_one, show (ζ k - 1)⁻¹ • Ψ - α * m = (ζ k - 1)⁻¹ • (Ψ - (ζ k - 1) • (α * m)) by rw [smul_sub, inv_smul_smul₀ c0], abv_smul_eq_norm_mul cv, norm_inv, inv_mul_lt_iff₀ ρ0, mul_one]; exact hn⟩
  have bO : (ζ k - 1)⁻¹ • Ψ / D s ∈ fx (Qb p) T.af (B.CharacterLevelSubgroup₂ τ k) := div_mem (SMulMemClass.smul_mem _ hΨ) ((tower_mem_fixedField_iff T _ _).2 fun g _ => (tower_mem_fixedField_iff T _ _).1 sL g trivial)
  have cT : CompactSpace (⊤ : OpenSubgroup Y.Q).toSubgroup := isCompact_iff_compactSpace.1 (⊤ : OpenSubgroup Y.Q).isClosed.isCompact
  have fq₁ := ((B.CharacterLevelSubgroup₂ τ k).subgroupOf (⊤ : OpenSubgroup Y.Q).toSubgroup).quotient_finite_of_isOpen ((W.cl_op ldm.1).preimage continuous_subtype_val)
  have fi₁ := ((B.CharacterLevelSubgroup₂ τ k).subgroupOf (⊤ : OpenSubgroup Y.Q).toSubgroup).finiteIndex_of_finite_quotient
  obtain ⟨c, cL, cc⟩ := e2_no na hd' k (fun i => hI.le (pow_mem dI i)) fi₁ bO (cb.le na)
  have k' : HasSameResidue v ((α * m / D s) ^ p ^ k) (D (m' / m) / D s * (m / D s) ^ (p ^ k - 1)) := by
    convert cα.mul na (HasSameResidue.rf (a := (m / D s) ^ p ^ k) (by simp [m1, ds])) using 1
    · rw [mul_div_assoc, mul_pow]
    · rw [← pow_sub_one_mul (pow_ne_zero k hp.1.ne_zero) (m / D s)]; field_simp
  have := W.hasPowerOrderAt_smul_mul na cv dk vs ds (C := k) (j := 0) (N := 0) c0 (ξ := D s) ⟨1, 1, one_mem _, by simp, by simp⟩ cL (cc.tr na (cb.pow na _)) k' (by rw [pow_zero, mul_one, map_mul, map_pow, wm, wD, one_pow, one_mul])
  rwa [div_mul_cancel₀ _ s0, Nat.cast_zero, sub_zero] at this
theorem e2_holds : E2 := e2_of K.lu_holds₂ (W.fn_of K.lu_holds₂)
end ProPGrothendieck.CurveTowers.V
