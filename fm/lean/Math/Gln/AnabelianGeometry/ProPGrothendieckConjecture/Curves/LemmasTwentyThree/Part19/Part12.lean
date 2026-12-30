import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff conj_mem_characterLevelSubgroup)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
theorem root_normalForm_of_large_form (p2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) {s y ξ : F} (sm : IsSmoothWithCoordinate v D L s) (yL : y ^ p ∈ L)
    (vy : v y = 1) (hξ : ξ = p * D y / y) (h1 : v (y ^ p - 1) * v (D s) ≤ v ξ) (h2 : ‖ζ - 1‖ ^ p * v (D s) < v ξ) :
    y ∉ L ∧ ∃ (η : Qb p) (G : F), ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ IsSmoothWithCoordinate v D L G ∧ y ^ p = 1 + η ^ p • G ∧ v (D G) = v (D s) := by
  have y0 : y ≠ 0 := v.pos_iff.1 (by rw [vy]; exact one_pos)
  have sp : 0 < v (D s) := v.pos sm.2.2.2.1
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have m1 : y ^ p - 1 ∈ L := sub_mem yL (one_mem L)
  have df : D (y ^ p - 1) = ξ * y ^ p := by
    rw [map_sub, D.map_one_eq_zero, sub_zero, D.leibniz_pow, hξ, ← pow_sub_one_mul hp.out.ne_zero y]
    simp only [nsmul_eq_mul, smul_eq_mul]; field_simp
  have vξ : v ξ = v (D (y ^ p - 1)) := by rw [df, map_mul, map_pow, vy, one_pow, mul_one]
  have eq : v ξ = v (y ^ p - 1) * v (D s) := le_antisymm (vξ ▸ (sm.2.2.2.2 _ m1).2) h1
  have lt : ‖ζ - 1‖ ^ p < v (y ^ p - 1) := lt_of_mul_lt_mul_right (h2.trans_eq eq) sp.le
  have f0 : 0 < v (y ^ p - 1) := (pow_nonneg (norm_nonneg _) p).trans_lt lt
  have le1 : v (y ^ p - 1) ≤ 1 := by
    have := st_le hv (a := y ^ p) (b := -1) (r := 1) (by rw [map_pow, vy, one_pow]) (by rw [v.map_neg, map_one])
    rwa [← sub_eq_add_neg] at this
  have vpz : v (p : F) ≤ ‖ζ - 1‖ ^ (p - 1) := by
    have := (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap (Qb p) F).injective)).2
    rwa [← map_one (algebraMap (Qb p) F), ← map_sub, hc] at this
  refine ⟨fun m => ?_, ?_⟩
  · have w1 : v (y - 1) ≤ 1 := by
      have := st_le hv (a := y) (b := -1) (r := 1) vy.le (by rw [v.map_neg, map_one])
      rwa [← sub_eq_add_neg] at this
    have dw : v (D y) ≤ v (y - 1) * v (D s) := by
      have := (sm.2.2.2.2 _ (sub_mem m (one_mem L))).2
      rwa [map_sub, D.map_one_eq_zero, sub_zero] at this
    have a1 : v (y ^ p - 1) ≤ v p * v (y - 1) := by
      refine le_of_mul_le_mul_right ?_ sp
      rw [← eq, hξ, map_div₀, vy, div_one, map_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left dw (v.nonneg _)
    have a2 := st_bin (p := p) hv (a := 1) (b := y - 1) (by rw [map_one]) w1
    have a3 : v ((y - 1) ^ p) ≤ v p * v (y - 1) := by
      have := st_le hv a1 (by rw [← v.map_neg] at a2; exact a2)
      convert this using 2; ring
    have w0 : 0 < v (y - 1) := by
      by_contra h
      rw [le_antisymm (not_lt.1 h) (v.nonneg _), mul_zero] at a1
      exact absurd f0 (not_lt.2 a1)
    rw [map_pow, ← pow_sub_one_mul hp.out.ne_zero] at a3
    have a4 : v (y - 1) ≤ ‖ζ - 1‖ := le_of_pow_le_pow_left₀ p1 (norm_nonneg _) ((le_of_mul_le_mul_right a3 w0).trans vpz)
    refine absurd lt (not_lt.2 (a1.trans ?_))
    rw [← pow_sub_one_mul hp.out.ne_zero]
    exact mul_le_mul vpz a4 (v.nonneg _) (pow_nonneg (norm_nonneg _) _)
  · obtain ⟨N, ϖ, -, hA, -, hN⟩ := sm.2.1 {⟨y ^ p - 1, m1⟩}
    obtain ⟨n, hn⟩ := (hN _ (hA _ (Finset.mem_singleton_self _))).1 (v.pos_iff.1 f0)
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ n) hp.out.pos
    have nη : ‖η‖ ^ p = v (y ^ p - 1) := by rw [← norm_pow, hη, norm_zpow, hn]
    have η0 : η ^ p ≠ 0 := norm_pos_iff.1 (by rw [norm_pow, nη]; exact f0)
    have hG : (η ^ p)⁻¹ • (y ^ p - 1) ∈ L := L.smul_mem m1
    have vG : v ((η ^ p)⁻¹ • (y ^ p - 1)) = 1 := by rw [Algebra.smul_def, map_mul, hc, norm_inv, norm_pow, nη, inv_mul_cancel₀ f0.ne']
    have dG : v (D ((η ^ p)⁻¹ • (y ^ p - 1))) = v (D s) := by
      rw [D.map_smul, Algebra.smul_def, map_mul, hc, norm_inv, norm_pow, nη, ← vξ, eq, inv_mul_cancel_left₀ f0.ne']
    have s0 := (s0_holds p F v D L p2 hv hc s sm).2 _ hG
    exact ⟨η, _, lt_of_pow_lt_pow_left₀ p (norm_nonneg _) (nη ▸ lt), (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (nη ▸ le1),
      s0.2.2 ((s0.2.1 vG.le).2 dG), by rw [smul_inv_smul₀ η0, add_sub_cancel], dG⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} {U : Subgroup Y.Q} {e : U →* Multiplicative ℤ_[p]} {y : T.KK}
theorem af_pow_apply_of_af_eq_smul {g : Y.Q} {c : Qb p} (h : T.af g y = c • y) (k : ℕ) : T.af (g ^ k) y = c ^ k • y := by
  induction k with
  | zero => simp
  | succ k i => rw [pow_succ, map_mul, RingAut.mul_apply, h, Algebra.smul_def, map_mul, T.lin.1, i, ← Algebra.smul_def, smul_smul, pow_succ']
theorem mem_mapsIntoFinitePadicExtension_one_iff (u : U) : u.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ↔ PadicInt.toZModPow 1 (e u).toAdd = 0 := by
  rw [mem_Lk_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩
theorem mem_Lk_one_iff_af_eq_self (z : IsPrimitiveRoot (ζ 1) (p ^ 1)) (km : Km T ζ e 1 y) (u : U) : u.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ↔ T.af u y = y := by
  have : PadicInt.toZModPow 1 (e u).toAdd = ((e u).toAdd.appr 1 : ZMod (p ^ 1)) := rfl
  rw [mem_mapsIntoFinitePadicExtension_one_iff, km.2 u, this, ZMod.natCast_eq_zero_iff, ← z.pow_eq_one_iff_dvd]
  refine ⟨fun h => by rw [h, one_smul], fun h => ?_⟩
  rw [Algebra.smul_def, mul_eq_right₀ km.1] at h
  exact (map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective).1 h
end
theorem form_statement_of_smooth_layers (lu : CurveTowers.T.K.SmoothLayersFormModPower) : FT := by
  intro p hp Y T v D ζ U s hv hc a3 sm e y ξ km vy hξ h1 h2
  obtain ⟨⟨I, hI, -, -⟩, -, -, -⟩ := lu p Y T v D ζ U s hv hc a3 sm
  have z1 := (a3 1).1
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa using z1
  have y0 := km.1
  have yL : y ^ p ∈ fx (Qb p) T.af U.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d hd => by
    rw [map_pow, km.2 ⟨d, hd⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, one_smul]
  obtain ⟨ynL, η, G, l1, l2, smG, ey, dG⟩ := root_normalForm_of_large_form Y.odd hv hc hζ sm yL vy hξ h1 h2
  obtain ⟨d, hd, ed⟩ : ∃ d ∈ U.toSubgroup, T.af d y = ζ 1 • y := by
    obtain ⟨d0, h0, n0⟩ : ∃ d0, ∃ _ : d0 ∈ U.toSubgroup, T.af d0 y ≠ y := by
      by_contra h
      exact ynL ((tower_mem_fixedField_iff T _ _).2 fun d hd => by_contra fun n => h ⟨d, hd, n⟩)
    have k0 : T.af d0 y = ζ 1 ^ (e ⟨d0, h0⟩).toAdd.appr 1 • y := km.2 ⟨d0, h0⟩
    have cp : Nat.Coprime ((e ⟨d0, h0⟩).toAdd.appr 1) p := by
      rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
      exact fun h => n0 (by rw [k0, (hζ.pow_eq_one_iff_dvd _).2 h, one_smul])
    obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hp.out.one_lt
    exact ⟨d0 ^ j, U.toSubgroup.pow_mem h0 j, by rw [af_pow_apply_of_af_eq_smul k0 j, ← pow_mul, pow_eq_pow_mod _ hζ.pow_eq_one, hj, pow_one]⟩
  have hH (u : Y.Q) (hu : u ∈ U.toSubgroup) : u ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ↔ T.af u y = y := mem_Lk_one_iff_af_eq_self z1 km ⟨u, hu⟩
  have HU : CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ≤ U.toSubgroup := fun x hx => ((mem_Lk_iff e 1 x).1 hx).1
  have op : IsOpen (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 : Set Y.Q) := by
    have : (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 : Set Y.Q) = (U : Set Y.Q) ∩ ((MulAction.stabilizer (RingAut T.KK) y).comap T.af : Subgroup Y.Q) :=
      Set.ext fun x => ⟨fun h => ⟨HU h, (hH x (HU h)).1 h⟩, fun h => (hH x h.1).2 h.2⟩
    rw [this]; exact U.isOpen.inter (T.lin.2 y)
  have hS {u x : Y.Q} (hu : u ∈ U.toSubgroup) (hx : x ∈ U.toSubgroup) (h : T.af u y = T.af x y) : x⁻¹ * u ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 :=
    (hH _ (U.toSubgroup.mul_mem (U.toSubgroup.inv_mem hx) hu)).2 (by
      rw [map_mul, RingAut.mul_apply, h, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
  have nr : d ∈ Subgroup.normalizer (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 : Set Y.Q) := Subgroup.mem_normalizer_iff''.2 fun h => ⟨fun m => conj_mem_characterLevelSubgroup e 1 hd m, fun m => by
    have := conj_mem_characterLevelSubgroup e 1 (U.toSubgroup.inv_mem hd) m
    simpa [mul_assoc] using this⟩
  have dp : d ^ p ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 := (hH _ (U.toSubgroup.pow_mem hd p)).2 (by rw [af_pow_apply_of_af_eq_smul ed, hζ.pow_eq_one, one_smul])
  have dn : d ∉ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 := fun h => by
    have := (hH d hd).1 h
    rw [ed, Algebra.smul_def, mul_eq_right₀ y0, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective] at this
    exact hζ.ne_one hp.out.one_lt this
  have ku (u : Y.Q) (hu : u ∈ U.toSubgroup) : ∃ k : ℕ, T.af u y = ζ 1 ^ k • y := ⟨_, km.2 ⟨u, hu⟩⟩
  have sup : Subgroup.zpowers d ⊔ CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 = U.toSubgroup := le_antisymm (sup_le (Subgroup.zpowers_le.2 hd) HU) fun u hu => by
    obtain ⟨k, hk⟩ := ku u hu
    have := Subgroup.mul_mem_sup (Subgroup.pow_mem _ (Subgroup.mem_zpowers d) k) (hS hu (U.toSubgroup.pow_mem hd k) (hk.trans (af_pow_apply_of_af_eq_smul ed k).symm))
    rwa [mul_inv_cancel_left] at this
  have adj : (fx (Qb p) T.af U.toSubgroup)⟮y⟯.restrictScalars (Qb p) = fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) := by
    have := adjoin_eigenvector_eq_fixedField T op nr dp hζ ((tower_mem_fixedField_iff T _ _).2 fun c hc => (hH c (HU hc)).1 hc) y0 ed
    rwa [sup] at this
  let σ : T.KK ≃ₐ[fx (Qb p) T.af U.toSubgroup] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_iff T _ _).1 m.2 d hd
  have η0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt l1)
  have sp : IsRadicialStep v D (fx (Qb p) T.af U.toSubgroup) (ζ 1) η G y (η⁻¹ • (y - 1)) σ := ⟨hζ, l1, l2, smG, ey, by rw [smul_inv_smul₀ η0, add_sub_cancel], ed⟩
  obtain ⟨-, -, -, ex⟩ := y_ST p T.KK v D _ Y.odd hv hc (ζ 1) η G y _ σ _ _ sp adj.symm rfl
  refine ⟨?_, ?_, fun a ha va => ?_⟩
  · let f : U.toSubgroup →* Multiplicative (ZMod (p ^ 1)) := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (p := p) 1).toAddMonoidHom).comp e
    have kf : f.ker = (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1).subgroupOf U.toSubgroup := Subgroup.ext fun u => by
      rw [Subgroup.mem_subgroupOf, mem_mapsIntoFinitePadicExtension_one_iff, MonoidHom.mem_ker]
      change ofAdd (PadicInt.toZModPow 1 (e u).toAdd) = 1 ↔ _
      exact ofAdd_eq_one
    have c : Nat.card (Multiplicative (ZMod (p ^ 1))) = p := (Nat.card_congr Multiplicative.toAdd).trans ((Nat.card_zmod _).trans (pow_one p))
    rw [Subgroup.relIndex, ← kf, Subgroup.index_ker]
    have dv := Subgroup.card_subgroup_dvd_card f.range
    rw [c] at dv
    refine (hp.out.eq_one_or_self_of_dvd _ dv).resolve_left fun h => dn ?_
    have : (⟨d, hd⟩ : U.toSubgroup) ∈ f.ker := Subgroup.mem_bot.1 (Subgroup.card_eq_one.1 h ▸ (⟨_, rfl⟩ : f ⟨d, hd⟩ ∈ f.range))
    rw [kf] at this
    exact this
  · obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v hv _ op d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
      ((ex a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) (norm_nonneg _)
    have cU : c ∈ U.toSubgroup := by simpa using U.toSubgroup.mul_mem hd (U.toSubgroup.inv_mem (HU c2))
    have ec : T.af c y = ζ 1 • y := by
      rw [← ed]
      conv_lhs => rw [← (hH _ (HU c2)).1 c2, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    have cI : c ∈ I := by rw [← SetLike.mem_coe, hI]; exact c1
    intro u hu
    obtain ⟨k, hk⟩ := ku u hu
    refine ⟨c ^ k, by rw [← hI]; exact I.pow_mem cI k, ?_⟩
    have := conj_mem_characterLevelSubgroup e 1 (U.toSubgroup.inv_mem (U.toSubgroup.pow_mem cU k)) (hS hu (U.toSubgroup.pow_mem cU k) (hk.trans (af_pow_apply_of_af_eq_smul ec k).symm))
    simpa [mul_assoc] using this
  · have := frobenius_derivation_layer_sub_base_lt Y.odd hv hc sp y0 hξ ha va
    rw [adj, dG] at this
    exact this
end ProPGrothendieck.CurveTowers.W
