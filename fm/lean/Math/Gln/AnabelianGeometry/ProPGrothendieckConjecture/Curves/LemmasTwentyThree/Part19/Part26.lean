import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ s y y' : T.KK} {ρ : ℝ} {n : ℕ}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O U : OpenSubgroup Y.Q} {e e' : O.toSubgroup →* Multiplicative ℤ_[p]} {N K : Subgroup Y.Q}
theorem mem_mapsIntoFinitePadicExtension_iff_dvd {H : Subgroup Y.Q} {e : H →* Multiplicative ℤ_[p]} (d : H) : d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e n ↔ (p : ℤ_[p]) ^ n ∣ (e d).toAdd := (Subgroup.mem_map_iff_mem Subtype.val_injective).trans Ideal.mem_span_singleton
variable {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
theorem hasUnitResiduesAt_empty_iff : HasUnitResiduesAt S ∅ e ↔ Continuous e ∧ ∀ i q x (d : O.toSubgroup), d.1 = q * S.c i x * q⁻¹ → e d = 1 := ⟨fun h => ⟨h.1.2.1, fun i q x d o => h.1.2.2 d (subset_closure (Subgroup.subset_closure ⟨d.2, i, q, x, by simp [CuspIsIndexedIn], by simp [o]⟩))⟩, fun h => by
  have : Kf S O.toSubgroup ∅ 0 ≤ e.ker.map O.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun d ⟨m, i, q, x, _, o⟩ => ⟨⟨d, m⟩, h.2 i q x _ (by simpa using o), rfl⟩)
    (O.isClosed.isClosedMap_subtype_val _ (isClosed_eq h.1 continuous_const))
  exact ⟨⟨this.trans (Subgroup.map_subtype_le _), h.1, fun d o => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (this o)⟩, by simp⟩⟩
theorem cuspGenerator_pow_eq_conj (i q) (n : ℕ) : cu S i q ^ n = q * S.c i (ofAdd n) * q⁻¹ := by rw [cu, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem conj_cusp_mem_of_isClosed (c : IsClosed (K : Set Y.Q)) {i q} (h : cu S i q ∈ K) (x) : q * S.c i x * q⁻¹ ∈ K := MotivicMarkedExtensions.padicLine_mem_closed_of_generator_mem (S.c i) (K.comap (MulAut.conj q).toMonoidHom) (c.preimage (show Continuous fun x => q * x * q⁻¹ by fun_prop)) h x
theorem markPower_sup_normalClosure_closure_le {a : ℕ} (c : IsClosed (K : Set Y.Q)) (h : ∀ (i : Fin r) q, cu S i.succ q ^ p ^ a ∈ K) (k : ∀ q, cu S 0 q ^ p ∈ K) : (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ≤ K :=
  Subgroup.topologicalClosure_minimal _ (sup_le (cuspidalMarkPowerSubgroup_le_of_isClosed c h) ((Subgroup.closure_le _).2 fun x m => by
    obtain ⟨_, rfl, w⟩ := Group.mem_conjugatesOfSet_iff.1 m
    obtain ⟨q, rfl⟩ := isConj_iff.1 w
    simpa [cu] using k q)) c
theorem kills_markPower_closure_of_hasUnitResiduesAt {a : ℕ} (h : (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure ≤ O.toSubgroup) (l : HasUnitResiduesAt S ∅ e) : ClassKillsSubgroup (CuspidalMarkPowerSubgroup S a ⊔ Subgroup.normalClosure {cu S 0 1 ^ p}).topologicalClosure e := by
  replace l := hasUnitResiduesAt_empty_iff.1 l
  refine ⟨h, l.1, fun d o => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (markPower_sup_normalClosure_closure_le (K := e.ker.map O.toSubgroup.subtype) (O.isClosed.isClosedMap_subtype_val _ (isClosed_eq l.1 continuous_const))
    (fun i q => ⟨⟨_, h (subset_closure (Subgroup.mem_sup_left (subset_closure ?_)))⟩, l.2 _ q _ _ (cuspGenerator_pow_eq_conj _ q _), rfl⟩) (fun q => ⟨⟨_, h (subset_closure (Subgroup.mem_sup_right ?_))⟩, l.2 _ q _ _ (cuspGenerator_pow_eq_conj _ q _), rfl⟩) o)⟩
  · rw [cu, conj_pow]; exact Subgroup.Normal.conj_mem inferInstance _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) q
  simpa [cu] using Subgroup.Normal.conj_mem (H := Subgroup.normalClosure {cu S 0 1 ^ p}) inferInstance _ (Subgroup.subset_normalClosure rfl) q
theorem isNorm_mod_prime_of_isNorm {H B : Subgroup Y.Q} {e : H →* Multiplicative ℤ_[p]} {l : B →* Multiplicative ℤ_[p]} (h : NormCongruentModulo e l 0) : NormCongruentModulo e l p := let ⟨a, b, c⟩ := h; ⟨a, b, fun d => (dvd_zero _).trans (c d)⟩
theorem isNorm_div_pow_relIndex {H B : Subgroup Y.Q} {e : H →* Multiplicative ℤ_[p]} {l : B →* Multiplicative ℤ_[p]} (h : NormCongruentModulo e l 0) (le : B ≤ H) (f : H →* Multiplicative ℤ_[p]) : NormCongruentModulo (e / f ^ B.relIndex H) (l / f.comp (Subgroup.inclusion le)) p := by
  classical
  obtain ⟨_, _, h⟩ := h
  refine ⟨le, ‹_›, fun d => (dvd_zero _).trans (sub_eq_zero.2 (congrArg toAdd ?_)).symm.dvd⟩
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers d) (H ⧸ B.subgroupOf H)))
  rw [MonoidHom.div_apply, MonoidHom.pow_apply, ← toAdd.injective (sub_eq_zero.1 (zero_dvd_iff.1 (h d))), MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Subgroup.relIndex,
    (B.subgroupOf H).index_eq_sum_minimalPeriod d, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun q _ => congrArg (_ / ·) (show f (_ * d ^ _ * _) = _ by simp)
theorem exists_div_comp_eq_one_on_range {t : Y.Q →* Y.Q} {g} (rt : IsRetractionOfRank g t) (kU : t.ker ≤ U.toSubgroup) (le : O.toSubgroup ≤ U.toSubgroup) (h : t.range ⊓ U.toSubgroup ≤ O.toSubgroup) (c : Continuous e) :
    ∃ f : U.toSubgroup →* Multiplicative ℤ_[p], ClassKillsSubgroup t.ker f ∧ ∀ d : O.toSubgroup, d.1 ∈ t.range → (e / f.comp (Subgroup.inclusion le)) d = 1 := by
  let φ : U.toSubgroup →* O.toSubgroup := (t.comp U.toSubgroup.subtype).codRestrict _ fun u => h ⟨⟨u, rfl⟩, by simpa using mul_mem u.2 (kU (show t (u.1⁻¹ * t u) = 1 by simp [rt.2.1]))⟩
  exact ⟨e.comp φ, ⟨kU, c.comp ((rt.1.comp continuous_subtype_val).subtype_mk _), fun u o => (congrArg e (show φ u = 1 from Subtype.ext o)).trans (map_one e)⟩, fun a b => div_eq_one.2 (congrArg e (Subtype.ext (b.elim fun q i => i ▸ (rt.2.1 q).symm : a.1 = t a)))⟩
include z
theorem prime_pow_dvd_sub_of_kummerRoot_action (k : Km T ζ e n y) (d : O.toSubgroup) {j : ℕ} (l : j ≤ 1) (h : T.af d y = ζ n ^ j • y) : (p : ℤ_[p]) ^ n ∣ (e d).toAdd - j := (eq_or_ne n 0).elim (fun o => by simp [o]) fun o =>
  (z n).1.pow_inj (PadicInt.appr_lt _ _) (l.trans_lt (one_lt_pow₀ hp.1.one_lt o)) (smul_left_injective _ k.1 ((k.2 d).symm.trans h)) ▸ Ideal.mem_span_singleton.1 (PadicInt.appr_spec n _)
theorem mem_mapsIntoFinitePadicExtension_iff_fixes_root (k : Km T ζ e n y) (d : O.toSubgroup) : d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e n ↔ T.af d y = y := (mem_mapsIntoFinitePadicExtension_iff_dvd d).trans ⟨fun o => by
  rw [k.2, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (((PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 o)).trans Nat.cast_zero.symm), pow_zero, one_smul], fun o => by simpa using prime_pow_dvd_sub_of_kummerRoot_action z k d zero_le_one (by simpa)⟩
variable (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s)
include na cv sm
theorem lead_div_comp_inclusion {x} (ur : ∀ V : OpenSubgroup Y.Q, N ≤ V.toSubgroup → IsSmoothWithCoordinate v D (fx (Qb p) T.af V) x) (le : O.toSubgroup ≤ U.toSubgroup) {f : U.toSubgroup →* Multiplicative ℤ_[p]} (l : ClassKillsSubgroup N f) (ld : IsLeadApproximation T v D ζ e ξ ρ) :
    IsLeadApproximation T v D ζ (e / f.comp (Subgroup.inclusion le)) ξ ρ := by
  have c := l.2.1
  obtain ⟨m, r⟩ := ld.2.exists
  obtain ⟨w, r0⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e ld.1 m
  refine w_ex na cv z sm (ld.1.div' (c.comp (continuous_subtype_val.subtype_mk _))) ((ld.2.and (K.eventually_pow_mul_lt ((K.absoluteValue_prime_pos_le_half cv).2.trans_lt two_inv_lt_one) (D x) ((v.nonneg _).trans_lt (r w r0)))).mono fun n a => ?_)
  obtain ⟨y, b⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e ld.1 n
  obtain ⟨y', b'⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z U _ c n
  refine ⟨_, kummerRoot_div z b ⟨b'.1, fun d => b'.2 (Subgroup.inclusion le d)⟩, ?_⟩
  rw [m2_q b.1 b'.1, sub_right_comm]
  exact K.absoluteValue_sub_lt_of_lt₂ na (a.1 y b) ((kummerBound_le (ur (m2S T y') fun d o => (kummerRoot_pow_mem_and_fixed_by_ker z b').2 ⟨d, l.1 o⟩ (l.2.2 _ o)) ((tower_mem_fixedField_iff T _ _).2 fun _ => id) b'.1 _).trans_lt a.2)
theorem exists_lead_hasSameResidue_in_layer (fn : NormFormsOnRadicialLayer) (k : Km T ζ e n y) {ω} (hω : ω = p ^ n * D y / y) (h : v ω = v (D s)) : ∃ (_ : IsOpen (CurveTowers.T.B.CharacterLevelSubgroup₂ e n : Set Y.Q)) (g : O.toSubgroup), g.1 ∈ DistinguishedElements T v ∧ (p : ℤ_[p]) ^ n ∣ (e g).toAdd - 1 ∧
    (∀ a ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e n), v a ≤ 1 → (∀ c ∈ fx (Qb p) T.af O, HasSameResidue v (a ^ p ^ n) c → HasSameResidue v ((p ^ n * D a / ω) ^ p ^ n) (D c / ω)) ∧ v (p ^ n * D a / ω) ≤ 1 ∧
      ∀ J, n ≠ 0 → J ≡ 1 [MOD p - 1] → J ≠ 0 → HasSameResidue v (((ζ n - 1) ^ J)⁻¹ • (fun x => T.af g x - x)^[J] a) (p ^ n * D a / ω)) ∧ ∀ (f : O.toSubgroup →* Multiplicative ℤ_[p]) G (E : CurveTowers.T.B.CharacterLevelSubgroup₂ e n →* Multiplicative ℤ_[p]), Continuous E → NormCongruentModulo f E p →
        IsLeadApproximation T v D ζ f G (v ω) → v G ≤ v ω → ∃ μ, IsLeadApproximation T v D ζ (E ^ p ^ n) μ (v ω) ∧ HasSameResidue v ((μ / ω) ^ p ^ n) (G / ω) := by
  have w0 := (v.pos sm.2.2.2.1).trans_eq h.symm
  have y0 := k.1
  have yO := (kummerRoot_pow_mem_and_fixed_by_ker z k).1
  have q0 := pow_ne_zero n hp.1.ne_zero
  obtain ⟨M, ϖ, -, m1, -, m2⟩ := sm.2.1 {⟨_, yO⟩}
  obtain ⟨j, m2⟩ := (m2 _ (m1 _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ y0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ j)⁻¹ (Nat.pos_of_ne_zero q0)
  have u1 : v ((c • y) ^ p ^ n) = 1 := by rw [_root_.smul_pow, abv_smul_eq_norm_mul cv, hc, norm_inv, norm_zpow, ← m2, inv_mul_cancel₀ (v.pos (pow_ne_zero _ y0)).ne']
  have u0 : c • y ≠ 0 := fun o => by rw [o, zero_pow q0, v.map_zero] at u1; exact zero_ne_one u1
  have uO : (c • y) ^ p ^ n ∈ fx (Qb p) T.af O := _root_.smul_pow c y _ ▸ SMulMemClass.smul_mem _ yO
  replace hω : ω = p ^ n * D (c • y) / (c • y) := by rw [hω, D.map_smul, mul_smul_comm, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (left_ne_zero_of_smul u0))]
  replace k : Km T ζ e n (c • y) := ⟨u0, fun d => by rw [fieldAction_smul, k.2, smul_comm]⟩
  generalize c • y = u at u1 u0 uO hω k
  have rd := (((s0_holds p T.KK v D _ Y.odd na cv s sm).2 _ uO).2.1 u1.le).2 (by rw [derivation_pow_eq_mul_logDeriv u0, v.map_mul, u1, one_mul, Nat.cast_pow, ← hω, h])
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have hO : ∀ z, IsOpen {f | T.af.comp O.toSubgroup.subtype f z = z} := fun z => (T.lin.2 z).preimage continuous_subtype_val
  have hF : ∀ z, (∀ f, T.af.comp O.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx (Qb p) T.af O) T.KK) := fun z o => ⟨⟨z, (tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
  have ar := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF fun f m => (tower_mem_fixedField_iff T _ _).1 m.2 _ f.2
  have ir := X_pow_sub_C_irreducible_of_prime_pow hp.1 Y.odd n (a := (⟨_, uO⟩ : fx (Qb p) T.af O)) fun b o => (rd.2.2 _ b.2).not_gt (by rw [show b.1 ^ p = _ from congrArg Subtype.val o, sub_self, v.map_zero]; exact one_pos)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (x := u) (Algebra.IsAlgebraic.isAlgebraic (R := fx (Qb p) T.af O) (ζ n • u)) (by
    rw [← minpoly.eq_of_irreducible_of_monic ir (by simp [_root_.smul_pow, (z n).1.pow_eq_one]) (monic_X_pow_sub_C _ q0)]; simp)
  obtain ⟨g, hg⟩ := ar σ
  replace hg : T.af g u = ζ n • u := (hg u).trans hσ
  have fi := mem_mapsIntoFinitePadicExtension_iff_fixes_root z k
  have le : CurveTowers.T.B.CharacterLevelSubgroup₂ e n ≤ O.toSubgroup := Subgroup.map_subtype_le _
  have op : IsOpen (CurveTowers.T.B.CharacterLevelSubgroup₂ e n : Set Y.Q) := Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (O ⊓ m2S T u).mem_nhds_one fun d o => (fi ⟨d, o.1⟩).2 o.2)
  have ad : ∀ a ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e n), a ∈ (fx (Qb p) T.af O)⟮u⟯ := fun a m => (InfiniteGalois.fixedField_fixingSubgroup _).le ((mem_fixedField_iff _ _).2 fun δ o => (ar δ).elim fun d i => (i a).symm.trans ((tower_mem_fixedField_iff T _ _).1 m _
    ((fi d).2 ((i u).trans (o ⟨u, mem_adjoin_simple_self _ u⟩)))))
  have v1 : v u = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg u) q0).1 (v.map_pow _ _ ▸ u1)
  have z1 : HasSameResidue v (algebraMap _ _ (ζ n)) 1 := ⟨v.map_one.le, by
    rw [← map_one (algebraMap (Qb p) T.KK), ← map_sub, cv]
    exact (show ∀ (k : ℕ) (w : Qb p), ‖w ^ p ^ k - 1‖ < 1 → ‖w - 1‖ < 1 from fun k => k.rec (by simp) fun k q w h => q w (AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by rwa [← pow_mul, ← pow_succ]))) n _ (by simp [(z n).1.pow_eq_one])⟩
  have on : ∀ d : O.toSubgroup, ∃ c : O.toSubgroup, c.1 ∈ DistinguishedElements T v ∧ (d * c⁻¹).1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e n := fun d => by
    obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v na _ op d fun a m l => And.right (Subring.closure_induction (p := fun a _ => HasSameResidue v (T.af d a) a) (fun a o => o.elim (fun o => by
      simpa [o, k.2, Algebra.smul_def] using (z1.pow na _).mul na (.rf v1.le)) fun o => ((tower_mem_fixedField_iff T _ _).1 o.1 _ d.2).symm ▸ .rf o.2) (by simp [HasSameResidue]) (by simp [HasSameResidue]) (fun _ _ _ _ a b => map_add (T.af d) _ _ ▸ a.add na b)
      (fun _ _ a => map_neg (T.af d) _ ▸ a.neg) (fun _ _ _ _ a b => map_mul (T.af d) _ _ ▸ a.mul na b) (m2_ex na cv Y.odd (z n).1 sm (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ g.2) hg rd a (ad a m) l))
    have cO : c ∈ O.toSubgroup := by simpa using mul_mem d.2 (inv_mem (le c2))
    exact ⟨⟨c, cO⟩, c1, (mem_mapsIntoFinitePadicExtension_iff_dvd _).2 (by rw [map_mul, mul_comm, ← map_mul]; exact (mem_mapsIntoFinitePadicExtension_iff_dvd ((⟨c, cO⟩ : O.toSubgroup)⁻¹ * d)).1 c2)⟩
  obtain ⟨c, c1, c2⟩ := on g
  replace hg : T.af c u = ζ n • u := by rw [← hg, ← inv_mul_cancel_right g.1 c, map_mul, RingAut.mul_apply, k.2 c, fieldAction_smul]; exact congrArg _ ((fi _).1 c2).symm
  have g1 : (p : ℤ_[p]) ^ n ∣ (e c).toAdd - 1 := by simpa using prime_pow_dvd_sub_of_kummerRoot_action z k c le_rfl (by simpa)
  refine ⟨op, c, c1, g1, fun a m => m2_b na cv Y.odd (z n).1 sm (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ c.2) hg rd hω (ad a m), fun f G E cE nm ld l => ?_⟩
  let χ := (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative.comp e
  have ix : (CurveTowers.T.B.CharacterLevelSubgroup₂ e n).relIndex O.toSubgroup = p ^ n := by
    rw [Subgroup.relIndex, show (CurveTowers.T.B.CharacterLevelSubgroup₂ e n).subgroupOf O.toSubgroup = χ.ker from Subgroup.ext fun d => (mem_mapsIntoFinitePadicExtension_iff_dvd d).trans (Ideal.mem_span_singleton.symm.trans (SetLike.ext_iff.1 (PadicInt.ker_toZModPow n) _).symm), Subgroup.index_ker,
      MonoidHom.range_eq_top.2 fun x => ⟨c ^ x.toAdd.val, by
        rw [map_pow, show χ c = ofAdd 1 from (sub_eq_zero (G := ZMod (p ^ n))).1 (by simpa using (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 g1) : PadicInt.toZModPow n (e c).toAdd - 1 = 0), ← ofAdd_nsmul]; simp⟩]
    simp
  have df : D (u ^ p ^ n) = u ^ p ^ n * ω := by rw [derivation_pow_eq_mul_logDeriv u0, Nat.cast_pow, hω]
  have f0 := pow_ne_zero (p ^ n) u0
  have ω0 := v.pos_iff.1 w0
  obtain ⟨μ, -, m3, m4⟩ := (fn p Y T v D ζ O _ na cv z (((s0_holds p T.KK v D _ Y.odd na cv s sm).2 _ uO).2.2 rd) ⟨_, op⟩ n u f E (G / ω / u ^ p ^ n) le (fun d o => (on ⟨d, o⟩).elim fun c w => ⟨c, w⟩) ix
    ((tower_mem_fixedField_iff T _ _).2 fun d o => (fi ⟨d, le o⟩).1 o) (by simp)).2.2 cE nm (by rwa [df, v.map_mul, u1, one_mul, ← mul_assoc, div_mul_cancel₀ _ f0, div_mul_cancel₀ _ ω0])
  have du : p ^ n * D u = u * ω := by rw [hω, mul_div_cancel₀ _ u0]
  replace m3 := (lead_pow_prime_pow_iff (O := ⟨_, op⟩) cv z n).2 m3
  rw [← v.map_pow, ← v.map_mul, mul_left_comm, du, v.map_mul, v1, one_mul] at m3
  refine ⟨_, m3, by rwa [map_div₀, div_le_one w0], ?_⟩
  rwa [← mul_assoc, mul_div_cancel_right₀ _ ω0, mul_pow, ← div_mul_cancel₀ (G / ω) f0, ← sub_mul, v.map_mul, u1, mul_one]
end
end ProPGrothendieck.CurveTowers.W
