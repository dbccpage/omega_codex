import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k : ℕ} {d σ : Y.Q} {V V' : ValuationSubring T.KK} {C : Subfield L.K}
variable {U U' : Subgroup Y.Q} {y y' : T.KK} {R R' : Set (ValuationSubring T.KK)} {a : ℕ}
theorem tower_action_mul₂ (d d' : Y.Q) (x : T.KK) : T.af (d * d') x = T.af d (T.af d' x) := by rw [map_mul]; rfl
theorem tower_action_one (x : T.KK) : T.af 1 x = x := by rw [map_one]; rfl
theorem lv_normal (a k : ℕ) : (TowerLevelSubgroup t t' a k).Normal := ⟨fun n h g => mem_lv_iff_pow_dvd.2 (by simpa using mem_lv_iff_pow_dvd.1 h)⟩
theorem af_mem_fx_of_normal₂ (n : U.Normal) (h : y ∈ fx (Qb p) T.af U) (d : Y.Q) : T.af d y ∈ fx (Qb p) T.af U := tower_mem_fixedField_iff₂.2 fun u hu => by
  rw [← tower_action_mul₂, show u * d = d * (d⁻¹ * u * d⁻¹⁻¹) by group, tower_action_mul₂, tower_mem_fixedField_iff₂.1 h _ (n.conj_mem u hu _)]
theorem mem_fixedField_of_le₄ (h : U ≤ U') (o : y ∈ fx (Qb p) T.af U') : y ∈ fx (Qb p) T.af U := tower_mem_fixedField_iff₂.2 fun u hu => tower_mem_fixedField_iff₂.1 o u (h hu)
theorem mem_fixedField_sup_zpowers (h : y ∈ fx (Qb p) T.af U) (o : T.af d y = y) : y ∈ fx (Qb p) T.af (U ⊔ Subgroup.zpowers d) :=
  tower_mem_fixedField_iff₂.2 (show _ ≤ (MulAction.stabilizer (RingAut T.KK) y).comap T.af from sup_le (tower_mem_fixedField_iff₂.1 h) (Subgroup.zpowers_le.2 o))
theorem cs_of_pow_eq_one {x : T.KK} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) : EllipticElementCondition T x := by
  have : IsIntegral (Qb p) x := IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (h ▸ isIntegral_one)
  exact (minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))).imp fun _ => .symm
theorem IsUnramifiedAtPlace₂.mul (h : IsUnramifiedAtPlace T y V) (h' : IsUnramifiedAtPlace T y' V) : IsUnramifiedAtPlace T (y * y') V := fun d o => by rw [map_mul, h d o, h' d o]
theorem IsUnramifiedAtPlace₂.zpow (h : IsUnramifiedAtPlace T y V) (n : ℤ) : IsUnramifiedAtPlace T (y ^ n) V := fun d o => by rw [map_zpow₀, h d o]
theorem ur_af_mv_iff : IsUnramifiedAtPlace T (T.af d y) (mv T d V) ↔ IsUnramifiedAtPlace T y V := by
  refine ⟨fun h u o => (T.af d).injective ?_, fun h u o => ?_⟩
  · rw [← h (d * u * d⁻¹) (by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right, translate_mul_eq_translate_translate, o]), ← tower_action_mul₂, ← tower_action_mul₂, inv_mul_cancel_right]
  · rw [← tower_action_mul₂, show u * d = d * (d⁻¹ * u * d) by group, tower_action_mul₂, h _ (by rw [translate_mul_eq_translate_translate, translate_mul_eq_translate_translate, o, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1])]
theorem ur_of_mem_fx_of_ker_inf_le (ab : IsUnramifiedClassBasis T t t') (le : t.ker ⊓ t'.ker ≤ U) (h : y ∈ fx (Qb p) T.af U) (pl : IsPlaceTrivialOnConstants (Qb p) V) : IsUnramifiedAtPlace T y V := fun d o =>
  tower_mem_fixedField_iff₂.1 h d ((w2_st ab le pl).1 ⟨1, one_mem _, by rw [o, w2_m1]⟩)
theorem ur_of_cw_of_pow_mem_fx (h : y ^ p ∈ fx (Qb p) T.af U) (c : PlaceRelationOverLayer T U V V') (o : IsUnramifiedAtPlace T y V) : IsUnramifiedAtPlace T y V' := by
  obtain ⟨u, hu, rfl⟩ := c
  by_cases y0 : y = 0
  · exact fun d _ => by simp [y0]
  obtain ⟨c, hc⟩ := cs_of_pow_eq_one (x := y / T.af u y) hp.1.ne_zero (by rw [div_pow, ← map_pow, tower_mem_fixedField_iff₂.1 h u hu, div_self (pow_ne_zero _ y0)])
  rw [(div_eq_iff (by simpa using y0)).1 hc]
  exact IsUnramifiedAtPlace₂.mul (fun d _ => tower_action_algebraMap d c) (ur_af_mv_iff.2 o)
theorem conjugatePlaces_refl : PlaceRelationOverLayer T U V V := ⟨1, one_mem _, w2_m1⟩
theorem conjugatePlaces_symm (h : PlaceRelationOverLayer T U V V') : PlaceRelationOverLayer T U V' V := h.elim fun u o => ⟨u⁻¹, inv_mem o.1, by rw [← o.2, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1]⟩
theorem conjugatePlaces_trans {W} (h : PlaceRelationOverLayer T U V V') (h' : PlaceRelationOverLayer T U V' W) : PlaceRelationOverLayer T U V W := h.elim fun u o => h'.elim fun u' o' => ⟨u' * u, mul_mem o'.1 o.1, by rw [translate_mul_eq_translate_translate, o.2, o'.2]⟩
theorem conjugatePlaces_mono (l : U ≤ U') (h : PlaceRelationOverLayer T U V V') : PlaceRelationOverLayer T U' V V' := h.imp fun _ o => ⟨l o.1, o.2⟩
theorem cw_mv_of_normal (n : U.Normal) (h : PlaceRelationOverLayer T U V V') (d : Y.Q) : PlaceRelationOverLayer T U (mv T d V) (mv T d V') := h.elim fun u o => ⟨d * u * d⁻¹, n.conj_mem u o.1 d, by rw [← translate_mul_eq_translate_translate, inv_mul_cancel_right, translate_mul_eq_translate_translate, o.2]⟩
theorem AreApartOnHighLevels₂.up {k'} (h : AreApartOnHighLevels t t' k V V') (l : k ≤ k') : AreApartOnHighLevels t t' k' V V' := ⟨h.1, h.2.1, h.2.2.mono fun a o q => o (conjugatePlaces_mono (level_antitone₂ a l) q)⟩
theorem HasRootsUnramifiedOffOrbits.mono {U₁ U₂} (h : HasRootsUnramifiedOffOrbits T U U' R y) (l : U₁ ≤ U) (o : ∀ W ∈ R, ∃ W' ∈ R', PlaceRelationOverLayer T U₂ W' W) (l' : U' ≤ U₂) : HasRootsUnramifiedOffOrbits T U₁ U₂ R' y :=
  ⟨h.1, mem_fixedField_of_le₄ l h.2.1, fun V pl => (h.2.2 V pl).imp_right fun ⟨W, m, c⟩ => (o W m).imp fun _ q => ⟨q.1, conjugatePlaces_trans q.2 (conjugatePlaces_mono l' c)⟩⟩
theorem HasRootsUnramifiedOffOrbits.mul (h : HasRootsUnramifiedOffOrbits T U U' R y) (h' : HasRootsUnramifiedOffOrbits T U U' R y') : HasRootsUnramifiedOffOrbits T U U' R (y * y') :=
  ⟨mul_ne_zero h.1 h'.1, mul_pow y y' p ▸ mul_mem h.2.1 h'.2.1, fun V pl => (h.2.2 V pl).elim (fun o => (h'.2.2 V pl).imp_left (IsUnramifiedAtPlace₂.mul o)) .inr⟩
theorem HasRootsUnramifiedOffOrbits.zpow (h : HasRootsUnramifiedOffOrbits T U U' R y) (n : ℤ) : HasRootsUnramifiedOffOrbits T U U' R (y ^ n) :=
  ⟨zpow_ne_zero _ h.1, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]; exact zpow_mem h.2.1 n, fun V pl => (h.2.2 V pl).imp_left (IsUnramifiedAtPlace₂.zpow · n)⟩
theorem lg_one₂ : HasRootsUnramifiedOffOrbits T U U' R 1 := ⟨one_ne_zero, by rw [one_pow]; exact one_mem _, fun _ _ => .inl fun _ _ => map_one _⟩
theorem hasRootsUnramifiedOffOrbits_prod {I : Type} (s : Finset I) {f : I → T.KK} (h : ∀ i ∈ s, HasRootsUnramifiedOffOrbits T U U' R (f i)) : HasRootsUnramifiedOffOrbits T U U' R (∏ i ∈ s, f i) := prod_induction f _ (fun _ _ => HasRootsUnramifiedOffOrbits.mul) lg_one₂ h
theorem HasRootsUnramifiedOffOrbits.tl (h : HasRootsUnramifiedOffOrbits T U U' R y) (n : U.Normal) (hd : d ∈ U') : HasRootsUnramifiedOffOrbits T U U' R (T.af d y) := by
  refine ⟨by simpa using h.1, map_pow (T.af d) y p ▸ af_mem_fx_of_normal₂ n h.2.1 d, fun V pl => ?_⟩
  have q : mv T d (mv T d⁻¹ V) = V := by rw [← translate_mul_eq_translate_translate, mul_inv_cancel, w2_m1]
  exact (h.2.2 _ (translate_isPlace pl d⁻¹)).imp (fun o => q ▸ ur_af_mv_iff.2 o) fun ⟨W, m, c⟩ => ⟨W, m, conjugatePlaces_trans c ⟨d, hd, q⟩⟩
theorem lg_of_mem_fx_ker_inf (ab : IsUnramifiedClassBasis T t t') (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af U) (o : y ∈ fx (Qb p) T.af (t.ker ⊓ t'.ker)) : HasRootsUnramifiedOffOrbits T U U' R y := ⟨y0, h, fun _ pl => .inl (ur_of_mem_fx_of_ker_inf_le ab le_rfl o pl)⟩
theorem prod_action_pow_mem_fixedField_sup_zpowers (n : U.Normal) {m : ℕ} (hd : d ^ m ∈ U) (h : y ∈ fx (Qb p) T.af U) (y0 : y ≠ 0) : ∏ j ∈ range m, T.af (d ^ j) y ∈ fx (Qb p) T.af (U ⊔ Subgroup.zpowers d) := by
  refine mem_fixedField_sup_zpowers (prod_mem fun j _ => af_mem_fx_of_normal₂ n h _) (mul_right_cancel₀ y0 ?_)
  have := (prod_range_succ' (fun j => T.af (d ^ j) y) m).symm.trans (prod_range_succ _ m)
  simpa only [map_prod, ← tower_action_mul₂, ← pow_succ', pow_zero, tower_action_one, tower_mem_fixedField_iff₂.1 h _ hd] using this
theorem HasRootsUnramifiedOffOrbits.nrm (h : HasRootsUnramifiedOffOrbits T U U' R y) (n : U.Normal) {m : ℕ} (hd : d ^ m ∈ U) (hd' : d ∈ U') : HasRootsUnramifiedOffOrbits T (U ⊔ Subgroup.zpowers d) U' R (∏ j ∈ range m, T.af (d ^ j) y) :=
  have := hasRootsUnramifiedOffOrbits_prod (range m) fun j _ => h.tl n (pow_mem hd' j)
  ⟨this.1, by simpa only [← prod_pow, map_pow (T.af _)] using prod_action_pow_mem_fixedField_sup_zpowers n hd h.2.1 (pow_ne_zero _ h.1), this.2.2⟩
theorem af_kummer_generator_action {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {l : Y.Q →* Multiplicative ℤ_[p]} {m : ℕ} (h : Km T ζ (l.comp (⊤ : Subgroup _).subtype) (m + 1) y) (d : Y.Q) :
    (l d = 1 → T.af d y = y) ∧ ((p : ℤ_[p]) ^ m ∣ (l d).toAdd → T.af d (y ^ p) = y ^ p) ∧ (l d = ofAdd 1 → T.af d y = ζ (m + 1) • y) := by
  have q : T.af d y = ζ (m + 1) ^ (l d).toAdd.appr (m + 1) • y := h.2 ⟨d, trivial⟩
  have r : ∀ (n j : ℕ), j ≤ m + 1 → (p : ℤ_[p]) ^ j ∣ (l d).toAdd - n → (l d).toAdd.appr (m + 1) ≡ n [MOD p ^ j] := fun n j hj o => by
    have := dvd_sub ((pow_dvd_pow _ hj).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) (l d).toAdd))) o
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]; convert this using 1; push_cast; ring
  have s : ∀ j {a b : ℕ}, a ≡ b [MOD p ^ j] → ζ j ^ a = ζ j ^ b := fun j a b o => pow_eq_pow_of_modEq o (hζ j).1.pow_eq_one
  refine ⟨fun o => by rw [q, s _ (r 0 _ le_rfl (by simp [o]))]; simp, fun o => ?_, fun o => by rw [q, s _ (r 1 _ le_rfl (by simp [o])), pow_one]⟩
  rw [map_pow, q, smul_pow, ← pow_mul, mul_comm, pow_mul, (hζ m).2, s _ (r 0 m (by omega) (by simpa))]; simp
section
variable (s1 : t σ = 1) (s2 : t' σ = ofAdd 1)
include s1 s2
theorem zpow_mem_level_iff_dvd (i : ℤ) : σ ^ i ∈ TowerLevelSubgroup t t' a k ↔ (p : ℤ) ^ k ∣ i := by
  rw [mem_lv_iff_pow_dvd, ← PadicInt.pow_p_dvd_int_iff]; simp [s1, s2]
theorem pow_mem_lv_iff_pow_dvd (i : ℕ) : σ ^ i ∈ TowerLevelSubgroup t t' a k ↔ p ^ k ∣ i := by rw [← zpow_natCast, zpow_mem_level_iff_dvd s1 s2]; exact_mod_cast Iff.rfl
theorem prime_pow_pow_mem_level_add_iff_dvd (s i : ℕ) : (σ ^ p ^ k) ^ i ∈ TowerLevelSubgroup t t' a (k + s) ↔ p ^ s ∣ i := by rw [← pow_mul, pow_mem_lv_iff_pow_dvd s1 s2, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos hp.1.pos k)]
theorem lv_eq_lv_add_sup_zpowers (s : ℕ) : TowerLevelSubgroup t t' a k = TowerLevelSubgroup t t' a (k + s) ⊔ Subgroup.zpowers (σ ^ p ^ k) := by
  refine le_antisymm (fun d h => ?_) (sup_le (level_antitone₂ a (by omega)) (Subgroup.zpowers_le.2 ((pow_mem_lv_iff_pow_dvd s1 s2 _).2 dvd_rfl)))
  obtain ⟨h1, c, hc⟩ := mem_lv_iff_pow_dvd.1 h
  rw [← inv_mul_cancel_right d ((σ ^ p ^ k) ^ c.appr s)]
  refine Subgroup.mul_mem_sup (mem_lv_iff_pow_dvd.2 ⟨by simpa [s1] using h1, ?_⟩) (Subgroup.npow_mem_zpowers _ _)
  convert mul_dvd_mul_left ((p : ℤ_[p]) ^ k) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec s c)) using 1
  · rw [pow_add]
  · simp [s2, hc]; ring
end
variable {f g : ℕ → T.KK}
theorem logForm_mul₂ (h : f a ≠ 0) (h' : g a ≠ 0) : lf e α (f * g) a = (lf e α f + lf e α g) a := by
  simp only [lf, Pi.mul_apply, Pi.add_apply, ← smul_add, Derivation.leibniz, smul_eq_mul]; congr 1; field_simp; ring
theorem logForm_prod {I : Type} (s : Finset I) {f : I → ℕ → T.KK} (h : ∀ i ∈ s, f i a ≠ 0) : lf e α (∏ i ∈ s, f i) a = (∑ i ∈ s, lf e α (f i)) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lf]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, logForm_mul₂ (h i (by simp)) (by rw [Finset.prod_apply]; exact prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), Pi.add_apply, Pi.add_apply, ih fun j hj => h j (by simp [hj])]
theorem lf_zpow_eq_zsmul (h : f a ≠ 0) (n : ℤ) : lf e α (f ^ n) a = (n • lf e α f) a := by
  simp only [lf, Pi.pow_apply, Pi.smul_apply, Derivation.leibniz_zpow, smul_comm n]; congr 1
  simp only [smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ h]; field_simp
theorem lf_af_comp_eq_af_comp_lf {K} (ok : e.EllipticSubgroupCondition K) : lf e α (T.af d ∘ f) = T.af d ∘ lf e α f := funext fun a => by simp [lf, tower_action_smul₂, ok.2.1]
theorem logForm_mem_fixedField {K} (ok : e.EllipticSubgroupCondition K) (h : f a ^ p ∈ fx (Qb p) T.af U) : lf e α f a ∈ fx (Qb p) T.af U := by
  by_cases f0 : f a = 0
  · simp [lf, f0]
  have : lf e α f a = (α a)⁻¹ • (e.D (f a ^ p) / f a ^ p) := by
    rw [lf, Derivation.leibniz_pow]; congr 1
    rw [nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.1.ne_zero (f a)]; field_simp
  exact tower_mem_fixedField_iff₂.2 fun u hu => by rw [this, tower_action_smul₂, map_div₀, ← ok.2.1, tower_mem_fixedField_iff₂.1 h u hu]
end ProPGrothendieck.CurveTowers.U.M
