import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Mean
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup
open AbsoluteGrothendieck.L0 (Qb)
theorem lead_comp_inclusion (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) : ProPGrothendieck.CurveTowers.A.P.ForAllCoversWithEndomorphism fun p _ Y T v D ζ _ => ∀ (O O' : OpenSubgroup Y.Q) (h : O'.toSubgroup ≤ O.toSubgroup) (e : O.toSubgroup →* Multiplicative ℤ_[p]) ξ, IsLeadApproximation T v D ζ e ξ 1 →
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
theorem gh_sub (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) : ProPGrothendieck.CurveTowers.A.P.ForAllCoversWithEndomorphism fun p _ Y T v D ζ _ => ∀ (O : OpenSubgroup Y.Q) (e f : O.toSubgroup →* Multiplicative ℤ_[p]) μ ν, IsLeadApproximation T v D ζ e μ 1 → IsLeadApproximation T v D ζ f ν 1 → IsLeadApproximation T v D ζ (e / f) (μ - ν) 1 := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx O e f μ ν l l'
  replace ku := ku p Y T v D ζ t x na cv z rt iv ht sx dx
  obtain ⟨s, o⟩ := ((ls p Y T v D ζ t x na cv z rt iv ht sx dx).2 O).1
  refine ⟨l.1.div' l'.1, ?_⟩
  filter_upwards [l.2, l'.2] with m a b y k
  obtain ⟨w, q⟩ := (ku O f s m l'.1 o).1
  have := abv_sub_lt_one_of_lt_one na (a _ (div_mul_cancel e f ▸ isKummerRoot_mul z k q)) (b w q)
  rw [mul_div_assoc, derivation_mul_div_mul_eq_add D k.1 q.1] at this
  convert this using 2
  ring
theorem lead_radicial_step (s0 : S0) (nd : KummerNormalForm) (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) : ProPGrothendieck.CurveTowers.A.P.ForAllCoversWithEndomorphism fun p _ Y T v D ζ _ => ∀ (V : OpenSubgroup Y.Q) (e : V.toSubgroup →* Multiplicative ℤ_[p]) J s ξ, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af V) s →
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
  have r := (lead_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx V V le_rfl _ ξ l).1 s _ y sm b1 (isKummerRoot_pow_prime_pow z k J)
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
theorem gh_st (s0 : S0) (nd : KummerNormalForm) (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (ms : MeanOfTwoLeadingTerms) (dv : ProPGrothendieck.CurveTowers.A.P.OrdinaryDivisionLemma) : ProPGrothendieck.CurveTowers.A.P.ForAllCoversWithEndomorphism fun p _ Y T v D ζ _ => ∀ (R : Subgroup Y.Q) (P O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]) i ξ ξ' (U : Subgroup O.toSubgroup),
    Continuous e → Continuous e' → R ≤ O → (∀ d : O.toSubgroup, d.1 ∈ R → e d = 1) → (∀ d : O.toSubgroup, d.1 ∈ R → e' d = 1) → IsLeadApproximation T v D ζ (e ^ p ^ i) ξ 1 → IsLeadApproximation T v D ζ (e' ^ p ^ i) ξ' 1 →
    (∀ a b : ℤ, v (a * ξ + b * ξ') = max (v (a : T.KK)) (v (b : T.KK))) → IsOpen (U : Set O.toSubgroup) → (∀ d, d.1 ∈ R → d ∈ U) → EveryClassIsNormBelow P → O ≤ P →
    ∃ μ, (v μ ≤ 1 ∧ ∃ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]), R ≤ O ∧ IsLeadApproximation T v D ζ e μ 1) ∧ v (μ ^ p - ξ ^ (p - 1) * ξ') < 1 := by
  intro p _ Y T v D ζ t x na cv z rt iv ht sx dx R P O e e' i ξ ξ' U c c' tO u1 u2 l1 l2 id h1 h2 fq OP
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  have x1 : v ξ = 1 := by simpa using id 1 0
  have x2 : v ξ' = 1 := by simpa using id 0 1
  have rd := lead_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx O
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
  obtain ⟨V', lV, mV⟩ := up V V1
  obtain ⟨W', lW, mW⟩ := up W W1
  obtain ⟨s, sm⟩ := (ls' V').1
  obtain ⟨s', sm'⟩ := (ls' W').1
  have bd := hj V' s (fun d => ⟨fun m => let ⟨a, b, c⟩ := (V2 _).1 ((mV ⟨d, lV m⟩).1 m); ⟨⟨d, (mU _).2 a⟩, rfl, (pow_add_dvd_toAdd_pow_prime_pow_iff e j i _).2 b, (pow_add_dvd_toAdd_pow_prime_pow_iff e' j i _).2 c⟩, by
    rintro ⟨o, rfl, a, b⟩
    exact (mV (inclusion lU o)).2 ((V2 _).2 ⟨(mU _).1 o.2, (pow_add_dvd_toAdd_pow_prime_pow_iff e j i _).1 a, (pow_add_dvd_toAdd_pow_prime_pow_iff e' j i _).1 b⟩)⟩) sm
  let ι : V'.toSubgroup →* V := (inclusion lV).codRestrict V fun d => (mV _).1 d.2
  obtain ⟨f, fc, q⟩ := g2_div (e := e.comp (inclusion lV)) (c.comp (continuous_subtype_val.subtype_mk _)) j fun d => ((V2 _).1 (ι d).2).2.1
  obtain ⟨f', fc', q'⟩ := g2_div (e := e'.comp (inclusion lV)) (c'.comp (continuous_subtype_val.subtype_mk _)) j fun d => ((V2 _).1 (ι d).2).2.2
  let W₀ := W'.toSubgroup.subgroupOf V'.toSubgroup
  have W3 : IsOpen (W₀ : Set V'.toSubgroup) := W'.isOpen.preimage continuous_subtype_val
  have : CompactSpace V'.toSubgroup := isCompact_iff_compactSpace.1 V'.isClosed.isCompact
  have := W₀.quotient_finite_of_isOpen W3
  have := W₀.finiteIndex_of_finite_quotient
  obtain ⟨l, lc, hl⟩ := fq V' (fun a m => OP (lV m)) W₀ f' W3 fc'
  obtain ⟨η, G, y, w, d, σ, hσ, sp, lt, k, r⟩ := lead_radicial_step s0 nd ls ku p Y T v D ζ t x na cv z rt iv ht sx dx V' f (j + i) s ξ fc sm bd x1 (by
    rw [pow_add, pow_mul, q]; exact (rd V' lV _ ξ l1).2)
  have st : ∀ a : V'.toSubgroup, a ∈ W₀ ↔ T.af a y = y := fun a => by
    rw [g2_kf z k, ← pow_add_dvd_toAdd_pow_prime_pow_iff f 1 j, q, add_comm]
    exact (mW (inclusion lV a)).trans ((W2 _).trans (and_iff_right (ι a).2))
  have lin : ∀ a (c : Qb p) b, T.af a (c • b) = c • T.af a b := fun a c b => by rw [Algebra.smul_def, map_mul, T.lin.1, ← Algebra.smul_def]
  have dn : ∀ n : ℕ, T.af (d ^ n :) y = ζ 1 ^ n • y ∧ ∀ a, (σ ^ n) a = T.af (d ^ n :) a := fun n => by
    induction n with
    | zero => simp
    | succ n o => exact ⟨by rw [pow_succ, coe_mul, map_mul, RingAut.mul_apply, ← hσ, sp.2.2.2.2.2.2, lin, o.1, smul_smul, pow_succ'],
        fun a => by rw [pow_succ, pow_succ, coe_mul, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o.2, hσ]⟩
  have qe : ∀ a b : V'.toSubgroup, (a : V'.toSubgroup ⧸ W₀) = b ↔ T.af b y = T.af a y := fun a b => by
    rw [QuotientGroup.eq, st, coe_mul, map_mul, coe_inv, map_inv]
    exact (T.af a).symm_apply_eq
  have bj : Function.Bijective fun n : Fin p => ((d ^ n.1 : V'.toSubgroup) : V'.toSubgroup ⧸ W₀) := ⟨fun a b o => Fin.ext (sp.1.pow_inj a.2 b.2 (smul_left_injective _ k.1 ((dn a).1.symm.trans (((qe _ _).1 o).symm.trans (dn b).1)))),
    QuotientGroup.mk_surjective.forall.2 (fun a => ⟨⟨_, (PadicInt.appr_lt _ 1).trans_eq (pow_one p)⟩, (qe _ _).2 ((k.2 a).trans (dn _).1.symm)⟩)⟩
  let κ : W'.toSubgroup →* W₀ := (inclusion (show W'.toSubgroup ≤ V'.toSubgroup from fun d m => (mV ⟨d, lW m⟩).2 ((W2 _).1 ((mW _).1 m)).1)).codRestrict _ fun d => d.2
  have kc : Continuous (l.comp κ) := lc.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  obtain ⟨M, M1, M2⟩ := ((g2_ev vp (p ^ (j + i) * D s)).and (g2_ev vp (p ^ (j + i + 1) * D s'))).exists
  rw [← mul_assoc, ← pow_add] at M1 M2
  obtain ⟨g, kg⟩ := (ku' W' _ s' M kc sm').1
  have tf := act_prod_eq_transfer_mul_prod (T.af.comp V'.toSubgroup.subtype) _ l ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => T.lin.1 _ _) (w := g)
    (fun a => (kg.2 ⟨_, a.2⟩).trans (Algebra.smul_def _ _)) _ bj
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ n : Fin p, T.af (d ^ n.1 :) g := ⟨_, rfl⟩
  have kN : Km T ζ (MonoidHom.transfer l) M N := ⟨hN ▸ Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 kg.1, fun a => hN ▸ (tf a).trans (Algebra.smul_def _ _).symm⟩
  have r' := (rd V' lV _ ξ' l2).1 s _ N sm M1 (by
    convert isKummerRoot_pow_prime_pow z kN (j + i) using 1
    rw [pow_add, pow_mul, hl, q']
    rfl)
  have gal : IsGalois (fx (Qb p) T.af V')⟮y⟯ T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun a o => ⟨algebraMap (fx (Qb p) T.af V') _ ⟨a, (tower_mem_fixedField_iff T _ _).2 fun b _ => o b⟩, rfl⟩
  obtain ⟨⟨_, gy⟩, rfl : _ = g ^ p ^ M⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (fx (Qb p) T.af V')⟮y⟯) (g ^ p ^ M)).2 fun γ => by
    obtain ⟨a, m, o⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 _ V'.isOpen).2.2 γ.toRingEquiv fun b m => γ.commutes (algebraMap (fx (Qb p) T.af V') _ ⟨b, m⟩)
    exact (RingEquiv.congr_fun o _).trans ((g2_kf z (isKummerRoot_pow z kg _) ⟨a, ((st ⟨a, m⟩).2 ((RingEquiv.congr_fun o y).symm.trans (γ.commutes (AdjoinSimple.gen _ y))))⟩).2 (by simp))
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
  refine ⟨μ, ⟨?_, W', _, (fun a m => (mW ⟨a, tO m⟩).2 ((W2 _).2 ⟨(V2 _).2 ⟨h2 _ m, by simp [u1 ⟨a, tO m⟩ m, u2 ⟨a, tO m⟩ m]⟩, by simp [u1 ⟨a, tO m⟩ m]⟩)), L⟩, fin⟩
  exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 ((map_pow v μ p).symm.trans (g2_one na fin (by simp [x1, x2])))).le
theorem gh_of (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (ku : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (dv : ProPGrothendieck.CurveTowers.A.P.OrdinaryDivisionLemma) : ProPGrothendieck.CurveTowers.A.P.LeadSumsAndMeansUnramified := by
  rintro p _ Y T v D ζ t x na cv z rt iv ht sx dx P U X fq hP hX
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  have rd := lead_comp_inclusion ls ku p Y T v D ζ t x na cv z rt iv ht sx dx
  have sb := gh_sub ls ku p Y T v D ζ t x na cv z rt iv ht sx dx
  have ls' := (ls p Y T v D ζ t x na cv z rt iv ht sx dx).2
  have ku' := ku p Y T v D ζ t x na cv z rt iv ht sx dx
  have X0 : 0 ∈ X := by
    obtain ⟨s, hs⟩ := (ls' ⊤).1
    rw [hX]
    exact ⟨by simp, ⊤, 1, fun _ _ => trivial, ((ku' ⊤ 1 s 0 continuous_const hs).2 1).2 (fun _ _ => rfl) one_pos⟩
  have X1 : ∀ ξ ∈ X, ∀ ξ' ∈ X, ξ - ξ' ∈ X := by
    rw [hX]
    rintro ξ ⟨x1, O₁, f, t1, l1⟩ ξ' ⟨x2, O₂, f', t2, l2⟩
    refine ⟨?_, O₁ ⊓ O₂, _, fun d m => ⟨t1 m, t2 m⟩, sb _ _ _ _ _ (rd O₁ (O₁ ⊓ O₂) inf_le_left f ξ l1).2 (rd O₂ (O₁ ⊓ O₂) inf_le_right f' ξ' l2).2⟩
    have := na ξ (-ξ')
    rw [v.map_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le x1 x2)
  refine ⟨X0, X1, gm_val pp v na vp X (fun _ m => (hX ▸ m :).1) X0 X1 ?_⟩
  subst hX
  rintro ξ ⟨x1, O₁, f, t1, l1⟩ ξ' hξ
  obtain x1 | x1 := x1.lt_or_eq
  · exact ⟨0, X0, by
      rw [zero_pow pp.ne_zero, zero_sub, v.map_neg, mul_comm]
      exact abv_mul_lt_one_of_le_one_of_lt_one hξ.1 (by rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) x1 (Nat.sub_pos_of_lt pp.one_lt).ne')⟩
  by_cases dp : ∃ n : ℤ, v (ξ' - n * ξ) < 1
  · exact ⟨ξ', hξ, g2_dep na vp x1.le hξ.1 dp.choose_spec⟩
  have id := g2_ind na vp x1 hξ.1 (not_exists.1 dp)
  obtain ⟨-, O₂, f', t2, l2⟩ := hξ
  let O : OpenSubgroup Y.Q := ((O₁ ⊓ O₂) ⊓ P) ⊓ U.comap t rt.1
  have tO : t.range ⊓ U ≤ O := fun d m => ⟨⟨⟨t1 m, t2 m⟩, hP m⟩, by
    obtain ⟨⟨a, rfl⟩, b⟩ := m
    show t (t a) ∈ U
    rw [rt.2.1]; exact b⟩
  obtain ⟨s, o⟩ := (ls' O).1
  have xi : ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]) μ, IsLeadApproximation T v D ζ e μ 1 → ∃ e' : O.toSubgroup →* Multiplicative ℤ_[p], (∀ d : O.toSubgroup, d.1 ∈ t.range ⊓ U → e' d = 1) ∧ IsLeadApproximation T v D ζ e' μ 1 := fun e μ l => by
    let f := e.comp ((t.comp O.toSubgroup.subtype).codRestrict O.toSubgroup fun d => tO ⟨⟨d, rfl⟩, d.2.2⟩)
    have c : Continuous f := l.1.comp ((rt.1.comp continuous_subtype_val).subtype_mk _)
    refine ⟨e / f, fun d ⟨⟨a, b⟩, _⟩ => div_eq_one.2 (congrArg e (Subtype.ext (show d.1 = t d.1 by rw [← b, rt.2.1]))), ?_⟩
    simpa using sb O e f μ 0 l (((ku' O f s 0 c o).2 1).2 (fun d a => (congrArg e (Subtype.ext a)).trans e.map_one) one_pos)
  obtain ⟨e, u1, b1⟩ := xi _ _ (rd O₁ O (fun _ m => m.1.1.1) f ξ l1).2
  obtain ⟨e', u2, b2⟩ := xi _ _ (rd O₂ O (fun _ m => m.1.1.2) f' ξ' l2).2
  exact gh_st s0_holds (kummerNormalForm_of s0_holds) ls ku (meanOfTwoLeadingTerms_of s0_holds (kummerNormalForm_of s0_holds) (st_of s0_holds)) dv p Y T v D ζ t x na cv z rt iv ht sx dx _ P O e e' 0 ξ ξ' ⊤ b1.1 b2.1 tO u1 u2
    (by simpa using b1) (by simpa using b2) id isOpen_univ (fun _ _ => trivial) fq fun _ m => m.1.2
end ProPGrothendieck.CurveTowers.A.P
