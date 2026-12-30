import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {ζ : ℕ → Qb p} {ξ ξ' s y y' a : T.KK} {ρ : ℝ} {n : ℕ} {H : Subgroup Y.Q} {E E' : Y.Q → ℤ_[p]} {g : Y.Q}
  (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : OpenSubgroup Y.Q}
theorem mem_mapsIntoFinitePadicExtension_iff_exists {e : H →* Multiplicative ℤ_[p]} : g ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ e n ↔ ∃ h : g ∈ H, (p : ℤ_[p]) ^ n ∣ (e ⟨g, h⟩).toAdd := ⟨by rintro ⟨d, m, rfl⟩; exact ⟨d.2, Ideal.mem_span_singleton.1 m⟩, fun ⟨h, m⟩ => ⟨⟨g, h⟩, Ideal.mem_span_singleton.2 m, rfl⟩⟩
theorem cl_op {e : O.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous e) : IsOpen (CurveTowers.T.B.CharacterLevelSubgroup₂ e n : Set Y.Q) := O.isOpen.isOpenMap_subtype_val _ ((congrArg IsOpen (Set.ext fun d => (PadicInt.norm_le_pow_iff_mem_span_pow (e d).toAdd n).symm.trans mem_closedBall_zero_iff.symm)).mpr ((IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ)) (zpow_ne_zero _ (NeZero.ne _))).preimage (continuous_toAdd.comp c)))
theorem cl_ap (x : ℤ_[p]) (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x - x.appr n := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
variable (T ζ H E n y) in
def ClusterAuxiliaryCondition : Prop := y ≠ 0 ∧ ∀ x ∈ H, T.af x y = ζ n ^ (E x).appr n • y
include z
theorem root_pow_eq_iff_prime_pow_dvd_sub {i j : ℕ} : ζ n ^ i = ζ n ^ j ↔ (p : ℤ_[p]) ^ n ∣ i - j := by
  rw [((z n).1.isOfFinOrder (pow_ne_zero _ hp.out.ne_zero)).pow_eq_pow_iff_modEq, ← (z n).1.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero]
theorem Kq_div_of_dvd_sub (k : ClusterAuxiliaryCondition T ζ y n H E) (k' : ClusterAuxiliaryCondition T ζ y' n H E') {G : Y.Q → ℤ_[p]} (h : ∀ x ∈ H, (p : ℤ_[p]) ^ n ∣ E x - E' x - G x) : ClusterAuxiliaryCondition T ζ (y / y') n H G := ⟨div_ne_zero k.1 k'.1, fun x m => by
  rw [map_div₀, k.2 x m, k'.2 x m, show ζ n ^ (E x).appr n = ζ n ^ ((E' x).appr n + (G x).appr n) from (root_pow_eq_iff_prime_pow_dvd_sub z).2 (by
    convert (((h x m).sub (cl_ap (E x) n)).add (cl_ap (E' x) n)).add (cl_ap (G x) n) using 1; push_cast; ring), pow_add]
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  rw [mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (pow_ne_zero _ ((z n).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)))), mul_div_assoc]⟩
theorem af_eq_self_iff_pow_dvd_of_Kq (k : ClusterAuxiliaryCondition T ζ y n H E) (m : g ∈ H) : T.af g y = y ↔ (p : ℤ_[p]) ^ n ∣ E g := by
  rw [k.2 g m, Algebra.smul_def, mul_eq_right₀ k.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective, ← pow_zero (ζ n), root_pow_eq_iff_prime_pow_dvd_sub z, Nat.cast_zero, sub_zero]
  exact (dvd_iff_dvd_of_dvd_sub (cl_ap _ n)).symm
theorem Kq_iterate_af_div (h : ∀ x ∈ H, g⁻¹ * x * g ∈ H) (k : ClusterAuxiliaryCondition T ζ y n H E) (j : ℕ) : ClusterAuxiliaryCondition T ζ ((fun y => T.af g y / y)^[j] y) n H ((clD g)^[j] E) := j.rec k fun j k => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact Kq_div_of_dvd_sub z (E := fun x => (clD g)^[j] E (g⁻¹ * x * g)) ⟨(_root_.map_ne_zero _).2 k.1, fun x m => by rw [← fieldAction_smul, ← k.2 _ (h x m)]; simp⟩ k fun x _ => by simp [clD]
theorem kummerRoot_pow_prime_of_succ (k : ClusterAuxiliaryCondition T ζ y (n + 1) H E) : ClusterAuxiliaryCondition T ζ (y ^ p) n H E := ⟨pow_ne_zero _ k.1, fun x m => by
  rw [map_pow, k.2 x m, _root_.smul_pow, pow_right_comm, (z n).2, (root_pow_eq_iff_prime_pow_dvd_sub z (i := (E x).appr (n + 1)) (j := (E x).appr n)).2 (by convert (cl_ap (E x) n).sub ((pow_dvd_pow _ n.le_succ).trans (cl_ap (E x) (n + 1))) using 1; ring)]⟩
include na
theorem abv_sub_lt_of_lead_of_lead {e : O.toSubgroup →* Multiplicative ℤ_[p]} (l : IsLeadApproximation T v D ζ e ξ ρ) (l' : IsLeadApproximation T v D ζ e ξ' ρ) : v (ξ - ξ') < ρ := by
  obtain ⟨m, a, b⟩ := (l.2.and l'.2).exists
  obtain ⟨w, c⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z O e l.1 m
  simpa using K.absoluteValue_sub_lt_of_lt₂ na (b w c) (a w c)
omit z in
theorem cl_no (iso : ∀ d a, v (T.af d a) = v a) (on : SubgroupPairCondition₂ (DistinguishedElements T v) O ⊤) (m : a ∈ fx (Qb p) T.af O) (l : v a ≤ 1) : ∃ c ∈ fx (Qb p) T.af ⊤, HasSameResidue v c (a ^ O.toSubgroup.index) := by
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ O.toSubgroup)
  have e (x : Y.Q) : T.af (x : Y.Q ⧸ O.toSubgroup).out a = T.af x a := (QuotientGroup.mk_out_eq_mul O.toSubgroup x).elim fun h q => by rw [q, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T _ _).1 m _ h.2]
  refine ⟨∏ q : Y.Q ⧸ O.toSubgroup, T.af q.out a, (tower_mem_fixedField_iff T _ _).2 fun d _ => ?_, ?_⟩
  · rw [map_prod]; exact Fintype.prod_equiv (MulAction.toPerm d) _ _ fun q => by rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, e, smul_eq_mul, map_mul, RingAut.mul_apply]
  rw [Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.cons_induction (by simp [HasSameResidue]) (fun q s _ i => ?_) Finset.univ
  obtain ⟨d, u, w⟩ := on q.out trivial
  rw [Finset.prod_cons, Finset.card_cons, pow_succ']
  refine HasSameResidue.mul na ⟨l, ?_⟩ i
  rw [← inv_mul_cancel_right q.out d, map_mul, RingAut.mul_apply, ← congrArg (HSub.hSub _) ((tower_mem_fixedField_iff T _ _).1 m _ w), ← map_sub, iso]
  exact u a l
include cv
variable (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s)
include sm
omit na z in
theorem exists_abv_smul_eq_one_of_pow_mem (n0 : n ≠ 0) (m : y ^ n ∈ fx (Qb p) T.af O) (y0 : y ≠ 0) : ∃ c : Qb p, v (c • y) = 1 := by
  obtain ⟨M, ϖ, -, m1, -, m2⟩ := sm.2.1 {⟨_, m⟩}
  obtain ⟨j, m2⟩ := (m2 _ (m1 _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ y0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ j)⁻¹ (Nat.pos_of_ne_zero n0)
  exact ⟨c, (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 (by rw [← v.map_pow, _root_.smul_pow, abv_smul_eq_norm_mul cv, hc, norm_inv, norm_zpow, ← m2, inv_mul_cancel₀ (v.pos (pow_ne_zero _ y0)).ne'])⟩
theorem hasSameResidue_action_sub_derivation (n0 : n ≠ 0) (yO : y ^ p ^ n ∈ fx (Qb p) T.af O) {ω} (hω : ω = p ^ n * D y / y) (h : v ω = v (D s)) (gO : g ∈ O) (hg : T.af g y = ζ n • y) (m : ∀ d ∈ O, T.af d y = y → T.af d a = a) (l : v a ≤ 1) :
    HasSameResidue v ((ζ n - 1)⁻¹ • (T.af g a - a)) (p ^ n * D a / ω) := by
  have w0 := (v.pos sm.2.2.2.1).trans_eq h.symm
  have y0 : y ≠ 0 := fun o => by simp [hω, o] at w0
  have q0 := pow_ne_zero n hp.1.ne_zero
  obtain ⟨M, ϖ, -, m1, -, m2⟩ := sm.2.1 {⟨_, yO⟩}
  obtain ⟨j, m2⟩ := (m2 _ (m1 _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ y0)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ j)⁻¹ (Nat.pos_of_ne_zero q0)
  have u1 : v ((c • y) ^ p ^ n) = 1 := by rw [_root_.smul_pow, abv_smul_eq_norm_mul cv, hc, norm_inv, norm_zpow, ← m2, inv_mul_cancel₀ (v.pos (pow_ne_zero _ y0)).ne']
  have u0 : c • y ≠ 0 := fun o => by rw [o, zero_pow q0, v.map_zero] at u1; exact zero_ne_one u1
  have uO : (c • y) ^ p ^ n ∈ fx (Qb p) T.af O := _root_.smul_pow c y _ ▸ SMulMemClass.smul_mem _ yO
  replace hω : ω = p ^ n * D (c • y) / (c • y) := by rw [hω, D.map_smul, mul_smul_comm, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (left_ne_zero_of_smul u0))]
  replace hg : T.af g (c • y) = ζ n • c • y := by rw [fieldAction_smul, hg, smul_comm]
  replace m : ∀ d ∈ O, T.af d (c • y) = c • y → T.af d a = a := fun d o q => m d o (smul_right_injective _ (left_ne_zero_of_smul u0) ((fieldAction_smul ..).symm.trans q))
  generalize c • y = u at u1 u0 uO hω hg m
  have rd := (((s0_holds p T.KK v D _ Y.odd na cv s sm).2 _ uO).2.1 u1.le).2 (by rw [derivation_pow_eq_mul_logDeriv u0, v.map_mul, u1, one_mul, Nat.cast_pow, ← hω, h])
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have hO : ∀ z, IsOpen {f | T.af.comp O.toSubgroup.subtype f z = z} := fun z => (T.lin.2 z).preimage continuous_subtype_val
  have hF : ∀ z, (∀ f, T.af.comp O.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx (Qb p) T.af O) T.KK) := fun z o => ⟨⟨z, (tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
  have ar := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF fun f m => (tower_mem_fixedField_iff T _ _).1 m.2 _ f.2
  simpa using (m2_b na cv Y.odd (z n).1 sm (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ gO) hg rd hω ((InfiniteGalois.fixedField_fixingSubgroup _).le ((mem_fixedField_iff _ _).2 fun δ o => (ar δ).elim fun d i => (i a).symm.trans
    (m d d.2 ((i u).trans (o ⟨u, mem_adjoin_simple_self _ u⟩))))) l).2.2 1 n0 rfl one_ne_zero
omit sm z
variable {L : IntermediateField (Qb p) T.KK} {W : CurveTowers.T.L.ResidueDisc₂ T.KK}
omit na cv in
theorem cl_w (pt : IsSpecialFibrePoint₂ p v W.W) : (v a < 1 → W.valuation a < 1) ∧ (W.valuation a = 1 → v a = 1) := by
  have k (h : 1 ≤ W.valuation a) : 1 ≤ v a := by
    have a0 : a ≠ 0 := fun q => by simp [q] at h
    have := pt.1 _ ((W.W.valuation_le_one_iff a⁻¹).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))
    rwa [map_inv₀, inv_le_one₀ (v.pos a0)] at this
  exact ⟨fun l => not_le.1 fun q => l.not_ge (k q), fun e => (pt.1 _ ((W.W.valuation_le_one_iff a).1 e.le)).antisymm (k e.ge)⟩
theorem hasPowerOrderAt_smul_mul (dk : CurveTowers.T.L.IsDiscParameter₂ v D L W s) (vs : v s = 1) (ds : v (D s) = 1) {C j : ℕ} {N : ℤ} {c : Qb p} (c0 : c ≠ 0) (h : HasPowerOrderAt T v D L W s ξ C N) (m : a ∈ L) (k : HasSameResidue v a (y ^ p ^ C)) (k' : HasSameResidue v (y ^ p ^ C) y') (w : W.valuation (y' * s ^ j) = 1) :
    HasPowerOrderAt T v D L W s (c • (y * ξ)) C (N - j) := by
  obtain ⟨pt, un, -, a1, a2, hs, φ, -, -, b1, b2⟩ := dk
  have s0 : s ≠ 0 := v.pos_iff.1 (vs ▸ one_pos)
  have mb := mul_mem m (pow_mem un.1 j)
  replace w : W.valuation (a * s ^ j) = 1 := w ▸ W.valuation.map_eq_of_sub_lt (w.symm ▸ (cl_w pt).1 (by rw [← sub_mul, v.map_mul, v.map_pow, vs, one_pow, mul_one]; exact (k.tr na k').2))
  obtain ⟨b, bA, e⟩ := (a2 _ mb).2 ((W.W.valuation_le_one_iff _).1 w.le)
  obtain ⟨V, v1, v2⟩ := b1 0 (by simp)
  obtain ⟨κ, -, -, f⟩ := (b2 V 0 v1 v2).2 ⟨b, bA⟩
  replace f := (W.W.valuation_le_one_iff _).2 (a1 _ f)
  rw [map_zero, sub_zero, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0))] at f
  have q : W.valuation (a * s ^ j - algebraMap _ _ κ) < 1 := sub_add_sub_cancel (a * s ^ j) b _ ▸ W.valuation.map_add_lt ((cl_w pt).1 e) (f.trans_lt un.2.1)
  have k1 : W.valuation (algebraMap _ _ κ) = 1 := w ▸ W.valuation.map_eq_of_sub_lt (by rwa [w, Valuation.map_sub_swap])
  have k0 : algebraMap _ T.KK κ ≠ 0 := fun o => by simp [o] at k1
  obtain ⟨κ', h, mh, h1, h2⟩ := h
  have u : W.valuation (a * s ^ j / algebraMap _ _ κ * h - 1) < 1 := by
    rw [show a * s ^ j / algebraMap _ _ κ * h - 1 = (a * s ^ j - algebraMap _ _ κ) / algebraMap _ _ κ + a * s ^ j / algebraMap _ _ κ * (h - 1) by field_simp; ring]
    exact W.valuation.map_add_lt (by rwa [map_div₀, k1, div_one]) (by rwa [map_mul, map_div₀, w, k1, div_one, one_mul])
  have va : v a = 1 := by simpa [vs] using (cl_w pt).2 w
  refine ⟨c ^ p ^ C * κ * κ', _, mul_mem (div_mem mb (L.algebraMap_mem κ)) mh, u, ?_⟩
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := N - j) (C := C) u]
  rw [← abv_smul_mul_pow_eq_norm cv pt vs ds (n := N) (C := C) h1] at h2
  convert (HasSameLeadingTerm₂.rf (w := v) (pow_ne_zero (p ^ C) ((_root_.map_ne_zero (algebraMap (Qb p) T.KK)).2 c0))).mul na (HasSameLeadingTerm₂.mul na (show HasSameLeadingTerm₂ v (y ^ p ^ C) a from (k.sy na).2.trans_eq va.symm) h2) using 1
  rw [HasSameLeadingTerm₂, show (c ^ p ^ C * κ * κ') • (a * s ^ j / algebraMap _ _ κ * h * s ^ (N - j) * D s ^ p ^ C) = algebraMap _ _ c ^ p ^ C * (a * κ' • (h * s ^ N * D s ^ p ^ C)) by
    simp only [Algebra.smul_def, map_mul, map_pow, zpow_sub₀ s0, zpow_natCast]; field_simp, Algebra.smul_def c, mul_pow, mul_pow]
end ProPGrothendieck.CurveTowers.W
