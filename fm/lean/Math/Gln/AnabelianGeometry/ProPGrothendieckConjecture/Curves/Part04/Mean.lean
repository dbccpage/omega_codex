import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.CharacterRootsTransfer
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative Subgroup
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem abv_prime_mul_lt_one_of_primitiveRoot (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (z : IsPrimitiveRoot ζ (p ^ 1)) {a : F} (h : ‖ζ - 1‖ ^ p * v a ^ 2 < 1) : v (p * a) < 1 := by
  rw [map_mul, ← map_natCast (algebraMap (Qb p) F), cv, ← sq_lt_one_iff₀ (by positivity), mul_pow]
  exact (mul_le_mul_of_nonneg_right (g2_nz (by simpa using z)).2 (sq_nonneg _)).trans_lt h
theorem g2_v1 (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {ζ : Qb p} (z : IsPrimitiveRoot ζ (p ^ 1)) : v p < 1 := by
  simpa using abv_prime_mul_lt_one_of_primitiveRoot cv z (a := 1) (by simpa using pow_lt_one₀ (norm_nonneg _) (g2_nz (by simpa using z)).1 (Fact.out : p.Prime).ne_zero)
theorem abv_mul_logDeriv_le_abv_mul_deriv {D : Derivation (Qb p) F F} {L s a} (h : IsSmoothWithCoordinate v D L s) (m : a ∈ L) (c : F) : v (c * (D a / a)) ≤ v (c * D s) := by
  rw [map_mul, map_mul, map_div₀]
  exact mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ (v.nonneg _) (v.nonneg _) (mul_comm (v a) _ ▸ (h.2.2.2.2 a m).2)) (v.nonneg _)
end
theorem isLeadApproximation_comp_inclusion (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) : ForAllSmoothInertialTowers fun p _ Y T v D ζ _ => ∀ (O O' : OpenSubgroup Y.Q) (h : O'.toSubgroup ≤ O.toSubgroup) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ, IsLeadApproximation T v D ζ e ξ 1 →
    (∀ s m y, IsSmoothWithCoordinate v D (fx _ T.af O') s → v (p ^ m * D s) < 1 → Km T ζ (e.comp (inclusion h)) m y → v (p ^ m * D y / y - ξ) < 1) ∧ IsLeadApproximation T v D ζ (e.comp (inclusion h)) ξ 1 := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx O O' h e ξ l
  replace ku := ku p Y T v D ζ t x na cv z rt iv ht sx dx
  replace ls := (ls p Y T v D ζ t x na cv z rt iv ht sx dx).2
  have c : Continuous (e.comp (inclusion h)) := l.1.comp (continuous_subtype_val.subtype_mk _)
  have k : ∀ s m y, IsSmoothWithCoordinate v D (fx _ T.af O') s → v (p ^ m * D s) < 1 → Km T ζ (e.comp (inclusion h)) m y → v (p ^ m * D y / y - ξ) < 1 := fun s m y a b d => by
    obtain ⟨M, u, w⟩ := ((((ku O' _ s m c a).2 1).1 y d b).2.and l.2).exists
    obtain ⟨s₀, o⟩ := (ls O).1
    obtain ⟨y₀, q⟩ := (ku O e s₀ M l.1 o).1
    simpa using abv_sub_lt_one_of_lt_one na (w y₀ q) (u y₀ ⟨q.1, fun d => q.2 (inclusion h d)⟩)
  obtain ⟨s, o⟩ := (ls O').1
  exact ⟨k, c, (g2_ev (g2_v1 cv (z 1).1) (D s)).mono fun m b y => k s m y o b⟩
theorem g2_xi (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) : ForAllSmoothInertialTowers fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) μ, t.range ≤ O → IsLeadApproximation T v D ζ e μ 1 → v μ ≤ 1 → μ ∈ LeadSet T v D ζ t := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx O e μ h l u
  replace ku := ku p Y T v D ζ t x na cv z rt iv ht sx dx
  obtain ⟨s, o⟩ := ((ls p Y T v D ζ t x na cv z rt iv ht sx dx).2 O).1
  let f := e.comp ((t.comp O.toSubgroup.subtype).codRestrict O.toSubgroup fun d => h ⟨d, rfl⟩)
  have c : Continuous f := l.1.comp ((rt.1.comp continuous_subtype_val).subtype_mk _)
  refine ⟨u, O, e / f, h, fun d ⟨a, b⟩ => div_eq_one.2 (congrArg e (Subtype.ext (show d.1 = t d.1 by rw [← b, rt.2.1]))), l.1.div' c, ?_⟩
  filter_upwards [l.2, (((ku O f s 0 c o).2 1).2 (fun d a => (congrArg e (Subtype.ext a)).trans e.map_one) one_pos).2] with m a b y k
  obtain ⟨w, q⟩ := (ku O f s m c o).1
  have := abv_sub_lt_one_of_lt_one na (a _ (div_mul_cancel e f ▸ isKummerRoot_mul z k q)) (b w q)
  rw [mul_div_assoc, derivation_mul_div_mul_eq_add D k.1 q.1] at this
  convert this using 2
  ring
theorem exists_isRadicialStep_and_isKummerRoot (s0 : S0) (nd : KummerNormalForm) (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) : ForAllSmoothInertialTowers fun p _ Y T v D ζ _ => ∀ (V : OpenSubgroup Y.Q) (e : V.toSubgroup →* Multiplicative ℤ_[p]) J s ξ, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af V) s →
    ‖ζ 1 - 1‖ ^ p * v (p ^ J * D s) ^ 2 < 1 → v ξ = 1 → IsLeadApproximation T v D ζ (e ^ p ^ J) ξ 1 → ∃ (η : _) (G y w : _) (d : V.toSubgroup) (σ : _), (∀ a, σ a = T.af d a) ∧ IsRadicialStep v D (fx _ T.af V) (ζ 1) η G y w σ ∧
      ‖ζ 1 - 1‖ < ‖η‖ ^ 2 ∧ Km T ζ e 1 y ∧ v (p ^ J * (p * D y / y) - ξ) < 1 := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx V e J s ξ c sm bd x1 l
  have pp : p.Prime := Fact.out
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have b1 := abv_prime_mul_lt_one_of_primitiveRoot cv (z 1).1 bd
  rw [← mul_assoc, ← pow_succ', add_comm] at b1
  obtain ⟨y₀, k₀⟩ := (ku p Y T v D ζ t x na cv z rt iv ht sx dx V e s 1 c sm).1
  obtain ⟨g, gL, G, Gm, η, e1, G1, o⟩ := nd p _ v D _ Y.odd na cv s _ sm z1 (y₀ ^ p) ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_pow z k₀ p) ⟨d, m⟩).2 (by simp)) (pow_ne_zero _ k₀.1)
  have g0 : g ≠ 0 := fun a => pow_ne_zero p k₀.1 (by rw [e1, a, zero_pow pp.ne_zero, zero_mul])
  obtain ⟨y, rfl⟩ : ∃ y, y₀ = g * y := ⟨y₀ / g, (mul_div_cancel₀ _ g0).symm⟩
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ g0)] at e1
  have k : Km T ζ e 1 y := ⟨right_ne_zero_of_mul k₀.1, fun d => mul_left_cancel₀ g0 (by rw [mul_smul_comm, ← k₀.2, map_mul, (tower_mem_fixedField_iff T _ _).1 gL d d.2])⟩
  have r := (isLeadApproximation_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx V V le_rfl _ ξ l).1 s _ y sm b1 (isKummerRoot_pow_prime_pow z k J)
  have r1 := g2_one na r x1
  have n1 := (g2_nz z1).1
  have lt : ‖η‖ < 1 → ‖ζ 1 - 1‖ < ‖η‖ ^ 2 := fun a => by
    have u : v (y ^ p) = 1 := g2_one na (by rw [e1, add_sub_cancel_left, Algebra.smul_def, mul_comm]; exact abv_mul_lt_one_of_le_one_of_lt_one G1 (by rw [cv, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) a pp.ne_zero)) v.map_one
    rw [add_comm, pow_succ, mul_div_assoc, mul_assoc, ← g2_dp D k.1, map_mul, map_div₀, u, e1, map_add, D.map_one_eq_zero, zero_add, D.map_smul, Algebra.smul_def, map_mul, cv, norm_pow, div_one] at r1
    have w : 1 ≤ ‖η‖ ^ p * v (p ^ J * D s) := by
      rw [← r1, map_mul, mul_left_comm]
      gcongr
      exact (sm.2.2.2.2 G Gm).2.trans (mul_le_of_le_one_left (v.nonneg _) G1)
    refine lt_of_pow_lt_pow_left₀ p (sq_nonneg _) (lt_of_mul_lt_mul_right (bd.trans_le ?_) (sq_nonneg _))
    rw [← pow_mul, mul_comm 2, pow_mul, ← mul_pow]
    exact one_le_pow₀ w
  obtain ⟨o1, o2, o3⟩ := o.resolve_left fun a => by
    subst a
    have := lt n1
    nlinarith [norm_nonneg (ζ 1 - 1)]
  obtain ⟨d, hd⟩ : ∃ d, ¬ (p : ℤ_[p]) ^ 1 ∣ (e d).toAdd := not_forall.1 fun a => by
    have := abv_mul_logDeriv_le_abv_mul_deriv sm ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z k ⟨d, m⟩).2 (a _)) (p ^ (1 + J))
    rw [← mul_div_assoc, r1] at this
    exact this.not_gt b1
  rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at hd
  obtain ⟨u, hu⟩ := hd.exists_left_inv
  have η0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt o1)
  refine ⟨η, G, y, η⁻¹ • (y - 1), d ^ u.appr 1, AlgEquiv.ofRingEquiv (f := T.af (d ^ u.appr 1 :)) fun a => (tower_mem_fixedField_iff T _ _).1 a.2 _ (Subtype.prop _), fun _ => rfl,
    ⟨z1, o1, o2, ((s0 p _ v D _ Y.odd na cv s sm).2 G Gm).2.2 o3, e1, by simp [η0], (k.2 _).trans ?_⟩, o2.eq_or_lt.elim (fun a => by rwa [a, one_pow]) lt, k, by convert r using 3; ring⟩
  rw [g2_ap (z 1).1.1 (a := 1), pow_one]
  rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_one, ← hu, ← sub_mul]
  exact (dvd_sub_comm.1 (g2_as u 1)).mul_right _
theorem g2_st (s0 : S0) (nd : KummerNormalForm) (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) (ms : MeanOfTwoLeadingTerms) (dv : LeadDivisionLemma) : ForAllSmoothInertialTowers fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]) i ξ ξ' (U : Subgroup O.toSubgroup),
    Continuous e → Continuous e' → t.range ≤ O → (∀ d : O.toSubgroup, d.1 ∈ t.range → e d = 1) → (∀ d : O.toSubgroup, d.1 ∈ t.range → e' d = 1) → IsLeadApproximation T v D ζ (e ^ p ^ i) ξ 1 → IsLeadApproximation T v D ζ (e' ^ p ^ i) ξ' 1 →
    (∀ a b : ℤ, v (a * ξ + b * ξ') = max (v (a : T.KK)) (v (b : T.KK))) → IsOpen (U : Set O.toSubgroup) → (∀ d, d.1 ∈ t.range → d ∈ U) → (∀ (j : ℕ) (V W : Subgroup O.toSubgroup),
    (∀ d, d ∈ V ↔ d ∈ U ∧ (p : ℤ_[p]) ^ j ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' d).toAdd) → (∀ d, d ∈ W ↔ d ∈ V ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd) → ∀ [(W.subgroupOf V).FiniteIndex],
      ∃ l : W.subgroupOf V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d : V, p ^ j * (MonoidHom.transfer l d).toAdd = (e' d).toAdd) → ∃ μ ∈ LeadSet T v D ζ t, v (μ ^ p - ξ ^ (p - 1) * ξ') < 1 := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx O e e' i ξ ξ' U c c' tO u1 u2 l1 l2 id h1 h2 h3
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  have x1 : v ξ = 1 := by simpa using id 1 0
  have x2 : v ξ' = 1 := by simpa using id 0 1
  have rd := isLeadApproximation_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx O
  have ls' := (ls p Y T v D ζ t x na cv z rt iv ht sx dx).2
  have ku' := ku p Y T v D ζ t x na cv z rt iv ht sx dx
  have up : ∀ A : Subgroup O.toSubgroup, IsOpen (A : Set O.toSubgroup) → ∃ (B : OpenSubgroup Y.Q) (h : B.toSubgroup ≤ O.toSubgroup), ∀ d : O.toSubgroup, d.1 ∈ B.toSubgroup ↔ d ∈ A := fun A o =>
    ⟨⟨A.map (Subgroup.subtype _), O.isOpen.isOpenMap_subtype_val _ o⟩, map_subtype_le _, fun d => mem_map_iff_mem Subtype.val_injective⟩
  obtain ⟨U', lU, mU⟩ := up U h1
  obtain ⟨j, hj⟩ := ((tendsto_add_atTop_nat i).eventually (dv p Y T v D ζ t x na cv z rt iv ht sx dx U' _ _ ξ ξ' (rd U' lU _ ξ l1).2 (rd U' lU _ ξ' l2).2 id)).exists
  obtain ⟨A, A1, A2⟩ := g2_op c j
  obtain ⟨B, B1, B2⟩ := g2_op c' j
  obtain ⟨C, C1, C2⟩ := g2_op c (j + 1)
  obtain ⟨V, V1, V2⟩ : ∃ V : Subgroup O.toSubgroup, IsOpen (V : Set O.toSubgroup) ∧ ∀ d, d ∈ V ↔ d ∈ U ∧ (p : ℤ_[p]) ^ j ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ j ∣ (e' d).toAdd :=
    ⟨U ⊓ (A ⊓ B), h1.inter (A1.inter B1), fun d => by rw [← A2, ← B2]; rfl⟩
  obtain ⟨W, W1, W2⟩ : ∃ W : Subgroup O.toSubgroup, IsOpen (W : Set O.toSubgroup) ∧ ∀ d, d ∈ W ↔ d ∈ V ∧ (p : ℤ_[p]) ^ (j + 1) ∣ (e d).toAdd := ⟨V ⊓ C, V1.inter C1, fun d => by rw [← C2]; rfl⟩
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have := W.quotient_finite_of_isOpen W1
  have := W.finiteIndex_of_finite_quotient
  obtain ⟨l, lc, hl⟩ := h3 j V W V2 W2
  obtain ⟨V', lV, mV⟩ := up V V1
  obtain ⟨W', lW, mW⟩ := up W W1
  obtain ⟨s, sm⟩ := (ls' V').1
  obtain ⟨s', sm'⟩ := (ls' W').1
  have bd := hj V' s (fun d => ⟨fun m => let ⟨a, b, c⟩ := (V2 _).1 ((mV ⟨d, lV m⟩).1 m); ⟨⟨d, (mU _).2 a⟩, rfl, (pow_add_dvd_toAdd_pow_prime_pow_iff e j i _).2 b, (pow_add_dvd_toAdd_pow_prime_pow_iff e' j i _).2 c⟩, by
    rintro ⟨o, rfl, a, b⟩
    exact (mV (inclusion lU o)).2 ((V2 _).2 ⟨(mU _).1 o.2, (pow_add_dvd_toAdd_pow_prime_pow_iff e j i _).1 a, (pow_add_dvd_toAdd_pow_prime_pow_iff e' j i _).1 b⟩)⟩) sm
  let ι : V'.toSubgroup →* V := (inclusion lV).codRestrict V fun d => (mV _).1 d.2
  obtain ⟨f, fc, q⟩ := g2_div (e := e.comp (inclusion lV)) (c.comp (continuous_subtype_val.subtype_mk _)) j fun d => ((V2 _).1 (ι d).2).2.1
  obtain ⟨η, G, y, w, d, σ, hσ, sp, lt, k, r⟩ := exists_isRadicialStep_and_isKummerRoot s0 nd ls ku p Y T v D ζ t x na cv z rt iv ht sx dx V' f (j + i) s ξ fc sm bd x1 (by
    rw [pow_add, pow_mul, q]; exact (rd V' lV _ ξ l1).2)
  have st : ∀ a, ι a ∈ W.subgroupOf V ↔ T.af a y = y := fun a => by
    rw [g2_kf z k, ← pow_add_dvd_toAdd_pow_prime_pow_iff f 1 j, q, add_comm]
    exact (W2 _).trans (and_iff_right (ι a).2)
  have is : Function.Surjective ι := fun a => ⟨⟨_, (mV _).2 a.2⟩, rfl⟩
  have lin : ∀ a (c : Qb p) b, T.af a (c • b) = c • T.af a b := fun a c b => by rw [Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def]
  have dn : ∀ n : ℕ, T.af (d ^ n :) y = ζ 1 ^ n • y ∧ ∀ a, (σ ^ n) a = T.af (d ^ n :) a := fun n => by
    induction n with
    | zero => simp
    | succ n o => exact ⟨by rw [pow_succ, coe_mul, map_mul, RingAut.mul_apply, ← hσ, sp.2.2.2.2.2.2, lin, o.1, smul_smul, pow_succ'],
        fun a => by rw [pow_succ, pow_succ, coe_mul, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o.2, hσ]⟩
  have qe : ∀ a b, (ι a : V ⧸ W.subgroupOf V) = ι b ↔ T.af b y = T.af a y := fun a b => by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, st, coe_mul, map_mul, coe_inv, map_inv]
    exact (T.af a).symm_apply_eq
  have bj : Function.Bijective fun n : Fin p => (ι (d ^ n.1) : V ⧸ W.subgroupOf V) := ⟨fun a b o => Fin.ext (sp.1.pow_inj a.2 b.2 (smul_left_injective _ k.1 ((dn a).1.symm.trans (((qe _ _).1 o).symm.trans (dn b).1)))),
    QuotientGroup.mk_surjective.forall.2 (is.forall.2 fun a => ⟨⟨_, (PadicInt.appr_lt _ 1).trans_eq (pow_one p)⟩, (qe _ _).2 ((k.2 a).trans (dn _).1.symm)⟩)⟩
  let κ : W'.toSubgroup →* W.subgroupOf V := ((inclusion lW).codRestrict V fun d => ((W2 _).1 ((mW _).1 d.2)).1).codRestrict _ fun d => (mW _).1 d.2
  have kc : Continuous (l.comp κ) := lc.comp (((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _)
  obtain ⟨M, M1, M2⟩ := ((g2_ev vp (p ^ (j + i) * D s)).and (g2_ev vp (p ^ (j + i + 1) * D s'))).exists
  rw [← mul_assoc, ← pow_add] at M1 M2
  obtain ⟨g, kg⟩ := (ku' W' _ s' M kc sm').1
  have tf := act_prod_eq_transfer_mul_prod ((T.af.comp O.toSubgroup.subtype).comp V.subtype) _ l ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => T.lin.1 _ _) (w := g)
    (fun a => (kg.2 ⟨_, (mW _).2 a.2⟩).trans (Algebra.smul_def _ _)) _ bj
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ n : Fin p, T.af (d ^ n.1 :) g := ⟨_, rfl⟩
  have kN : Km T ζ ((MonoidHom.transfer l).comp ι) M N := ⟨hN ▸ Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 kg.1, fun a => hN ▸ (tf (ι a)).trans (Algebra.smul_def _ _).symm⟩
  have r' := (rd V' lV _ ξ' l2).1 s _ N sm M1 (by
    convert isKummerRoot_pow_prime_pow z kN (j + i) using 1
    rw [pow_add, pow_mul]
    exact congrArg (· ^ p ^ i) (MonoidHom.ext (f := e'.comp (inclusion lV)) fun a => toAdd.injective ((toAdd_pow_prime_pow_apply ((MonoidHom.transfer l).comp ι) j a).trans (hl (ι a))).symm))
  have gal : IsGalois (fx (Qb p) T.af V')⟮y⟯ T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun a o => ⟨algebraMap (fx (Qb p) T.af V') _ ⟨a, (tower_mem_fixedField_iff T _ _).2 fun b _ => o b⟩, rfl⟩
  obtain ⟨⟨_, gy⟩, rfl : _ = g ^ p ^ M⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (fx (Qb p) T.af V')⟮y⟯) (g ^ p ^ M)).2 fun γ => by
    obtain ⟨a, m, o⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 _ V'.isOpen).2.2 γ.toRingEquiv fun b m => γ.commutes (algebraMap (fx (Qb p) T.af V') _ ⟨b, m⟩)
    exact (RingEquiv.congr_fun o _).trans ((g2_kf z (isKummerRoot_pow z kg _) ⟨a, (mW _).2 ((st ⟨a, m⟩).2 ((RingEquiv.congr_fun o y).symm.trans (γ.commutes (AdjoinSimple.gen _ y))))⟩).2 (by simp))
  have p0 : (p : T.KK) ^ (j + i) ≠ 0 := fun o => by simp [o, x1] at r
  rw [add_comm, pow_add, mul_div_assoc, mul_assoc, ← Nat.cast_pow p M, ← g2_dp D kN.1] at r'
  have a1 := g2_one na r x1
  have a2 := g2_one na r' x2
  have h := ms p _ v D _ Y.odd na cv _ η G y w σ sp lt _ gy (N ^ p ^ M) (by rw [hN, ← Finset.prod_pow, Finset.prod_range]; simp only [(dn _).2, map_pow])
    (mul_left_cancel₀ (v.ne_zero p0) (by rw [← map_mul, ← map_mul, a1, a2]))
  have L := ((ku' W' _ s' _ (kc.pow _) sm').2 1).1 g (isKummerRoot_pow_prime_pow z kg _) M2
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  rw [← mul_div_mul_left _ (p * D y / y) p0, show D (g ^ p ^ M) / g ^ p ^ M / (D y / y) = p ^ (M + (j + i + 1)) * D g / g / (p ^ (j + i) * (p * D y / y)) by
    rw [g2_dp D kg.1, ← mul_div_mul_left _ (D y / y) (pow_ne_zero (j + i + 1) (Nat.cast_ne_zero.2 pp.ne_zero))]
    congr 1 <;> push_cast <;> ring] at h
  generalize (p : T.KK) ^ (M + (j + i + 1)) * D g / g = μ at h L
  generalize (p : T.KK) ^ (j + i) * (p * D y / y) = α at h r a1
  generalize (p : T.KK) ^ (j + i) * (D (N ^ p ^ M) / N ^ p ^ M) = β at h r' a2
  have α0 : α ≠ 0 := fun o => by simp [o] at a1
  have fin : v (μ ^ p - ξ ^ (p - 1) * ξ') < 1 := by
    convert g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 a1.le p) h) (g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one a2.le (abv_pow_sub_pow_lt_one na a1.le x1.le r (p - 1))) (abv_mul_lt_one_of_le_one_of_lt_one (g2_p1 x1.le (p - 1)) r')) using 2
    rw [div_pow, ← pow_sub_one_mul pp.ne_zero α]
    field_simp
    ring
  refine ⟨μ, g2_xi ls ku p Y T v D ζ t x na cv z rt iv ht sx dx W' _ μ (fun a m => (mW ⟨a, tO m⟩).2 ((W2 _).2 ⟨(V2 _).2 ⟨h2 _ m, by simp [u1 ⟨a, tO m⟩ m, u2 ⟨a, tO m⟩ m]⟩, by simp [u1 ⟨a, tO m⟩ m]⟩)) L ?_, fin⟩
  exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 ((map_pow v μ p).symm.trans (g2_one na fin (by simp [x1, x2])))).le
theorem g2_of (s0 : S0) (nd : KummerNormalForm) (_ : ST) (_ : UnramifiedStepLemma) (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) (ms : MeanOfTwoLeadingTerms) (nm : LeadNormsLemma) (dv : LeadDivisionLemma) (xa : LeadingTermsFormGroup₂) : G2 := by
  rintro p _ Y T v D ζ t x na cv z rt iv ht sx dx ξ ⟨x1, O₁, f, t1, k1, l1⟩ ξ' hξ
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  obtain x1 | x1 := x1.lt_or_eq
  · exact ⟨0, (xa p Y T v D ζ t x na cv z rt iv ht sx dx).1, by
      rw [zero_pow pp.ne_zero, zero_sub, v.map_neg, mul_comm]
      exact abv_mul_lt_one_of_le_one_of_lt_one hξ.1 (by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) x1 (Nat.sub_pos_of_lt pp.one_lt).ne')⟩
  by_cases dp : ∃ n : ℤ, v (ξ' - n * ξ) < 1
  · exact ⟨ξ', hξ, g2_dep na vp x1.le hξ.1 dp.choose_spec⟩
  have id := g2_ind na vp x1 hξ.1 (not_exists.1 dp)
  obtain ⟨-, O₂, f', t2, k2, l2⟩ := hξ
  have rd := isLeadApproximation_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx
  have a1 := (rd O₁ (O₁ ⊓ O₂) inf_le_left f ξ l1).2
  have a2 := (rd O₂ (O₁ ⊓ O₂) inf_le_right f' ξ' l2).2
  obtain ⟨i, i1, hi⟩ := ((eventually_ge_atTop 1).and (dv p Y T v D ζ t x na cv z rt iv ht sx dx _ _ _ ξ ξ' a1 a2 id)).exists
  obtain ⟨A, A1, A2⟩ := g2_op a1.1 i
  obtain ⟨B, B1, B2⟩ := g2_op a2.1 i
  let O : OpenSubgroup Y.Q := ⟨(A ⊓ B).map (Subgroup.subtype _), (O₁ ⊓ O₂).isOpen.isOpenMap_subtype_val _ (A1.inter B1)⟩
  have le : O.toSubgroup ≤ (O₁ ⊓ O₂).toSubgroup := map_subtype_le _
  have mO : ∀ d : O.toSubgroup, inclusion le d ∈ A ⊓ B := fun ⟨_, d, m, rfl⟩ => m
  obtain ⟨s, sm⟩ := ((ls p Y T v D ζ t x na cv z rt iv ht sx dx).2 O).1
  have bd := abv_prime_mul_lt_one_of_primitiveRoot cv (z 1).1 (hi O s (fun d => ⟨fun ⟨o, m, e⟩ => ⟨o, e, (A2 o).1 m.1, (B2 o).1 m.2⟩, fun ⟨o, e, a, b⟩ => ⟨o, ⟨(A2 o).2 a, (B2 o).2 b⟩, e⟩⟩) sm)
  rw [← mul_assoc, ← pow_succ', add_comm] at bd
  obtain ⟨r1, b1⟩ := rd _ O le _ ξ a1
  obtain ⟨r2, b2⟩ := rd _ O le _ ξ' a2
  obtain ⟨e, c, q⟩ := g2_div b1.1 i fun d => (A2 _).1 (mO d).1
  obtain ⟨e', c', q'⟩ := g2_div b2.1 i fun d => (B2 _).1 (mO d).2
  have tO : t.range ≤ O := fun d m => ⟨⟨d, t1 m, t2 m⟩, ⟨(A2 _).2 ((dvd_zero _).trans (congrArg toAdd (k1 ⟨d, t1 m⟩ m)).symm.dvd), (B2 _).2 ((dvd_zero _).trans (congrArg toAdd (k2 ⟨d, t2 m⟩ m)).symm.dvd)⟩, rfl⟩
  have kl : ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) d, (e ^ p ^ i) d = 1 → e d = 1 := fun e d o =>
    (mul_eq_zero.1 ((toAdd_pow_prime_pow_apply e i d).symm.trans o)).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))
  have u1 : ∀ d : O.toSubgroup, d.1 ∈ t.range → e d = 1 := fun d m => kl e d (q ▸ k1 _ m)
  have u2 : ∀ d : O.toSubgroup, d.1 ∈ t.range → e' d = 1 := fun d m => kl e' d (q' ▸ k2 _ m)
  rw [← q] at r1 b1
  rw [← q'] at r2 b2
  clear_value O
  obtain ⟨U, h1, h2, h3⟩ := nm p Y t O e e' rt O.isOpen (fun o => by
    have := r1 x (0 + i) 1 (o ▸ sx) (by rw [dx, mul_one, map_pow]; exact pow_lt_one₀ (v.nonneg _) vp (by omega)) (isKummerRoot_pow_prime_pow z ⟨one_ne_zero, fun d => by simp [PadicInt.appr]⟩ i)
    simp [x1] at this) tO c c' fun a b => by
      by_contra n
      let φ : O.toSubgroup →* Multiplicative (ZMod p × ZMod p) := .mk' (fun d => ofAdd (PadicInt.toZMod (e d).toAdd, PadicInt.toZMod (e' d).toAdd)) fun a b => by simp [← ofAdd_add]
      obtain ⟨g, g0, hg⟩ := (AddSubgroup.toZModSubmodule p φ.range.toAddSubgroup').exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun o =>
        let ⟨d, w⟩ := o.ge (Submodule.mem_top (x := (a, b))); n ⟨d, Prod.ext_iff.1 w⟩)
      have g1 : ∀ r r', g (r, r') = g (1, 0) * r + g (0, 1) * r' := fun r r' => by
        rw [mul_comm, mul_comm _ r', ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
      obtain ⟨y, k⟩ := (ku p Y T v D ζ t x na cv z rt iv ht sx dx O e s 1 c sm).1
      obtain ⟨y', k'⟩ := (ku p Y T v D ζ t x na cv z rt iv ht sx dx O e' s 1 c' sm).1
      obtain ⟨α, hα⟩ := ZMod.natCast_zmod_surjective (g (1, 0))
      obtain ⟨β, hβ⟩ := ZMod.natCast_zmod_surjective (g (0, 1))
      have w := (abv_mul_logDeriv_le_abv_mul_deriv sm ((tower_mem_fixedField_iff T _ _).2 fun d m => (g2_kf z (isKummerRoot_mul z (isKummerRoot_pow z k α) (isKummerRoot_pow z k' β)) ⟨d, m⟩).2 (by
        rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        simpa [hα, hβ] using (g1 _ _).symm.trans (hg ⟨⟨d, m⟩, rfl⟩))) _).trans_lt bd
      rw [derivation_mul_div_mul_eq_add D (pow_ne_zero _ k.1) (pow_ne_zero _ k'.1), g2_dp D k.1, g2_dp D k'.1] at w
      have w' : v ((α : ℤ) * ξ + (β : ℤ) * ξ') < 1 := by
        convert abv_sub_lt_one_of_lt_one na w (g2_ad na (abv_mul_lt_one_of_le_one_of_lt_one (na.apply_natCast_le_one (n := α) (by simp) (map_one v)) (r1 s _ y sm bd (isKummerRoot_pow_prime_pow z k i))) (abv_mul_lt_one_of_le_one_of_lt_one (na.apply_natCast_le_one (n := β) (by simp) (map_one v)) (r2 s _ y' sm bd (isKummerRoot_pow_prime_pow z k' i)))) using 2
        push_cast
        ring
      rw [id, max_lt_iff] at w'
      have zz : ∀ γ : ℕ, v (γ : ℤ) < 1 → (γ : ZMod p) = 0 := fun γ o => (ZMod.natCast_eq_zero_iff _ _).2 (Int.natCast_dvd_natCast.1 (by_contra fun w => not_abv_intCast_lt_one_of_not_dvd na vp w o))
      exact g0 (LinearMap.ext fun r => (g1 r.1 r.2).trans (by simp [← hα, ← hβ, zz α w'.1, zz β w'.2]))
  exact g2_st s0 nd ls ku ms dv p Y T v D ζ t x na cv z rt iv ht sx dx O e e' i ξ ξ' U c c' tO u1 u2 b1 b2 id h1 h2 h3
end ProPGrothendieck.CurveTowers.F
