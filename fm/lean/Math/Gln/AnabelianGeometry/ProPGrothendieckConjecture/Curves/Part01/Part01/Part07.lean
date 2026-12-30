import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem classes_dependent_on_inertia (a1 : A1) (d1 : D1) : ForAllCoverLayers fun p _ _ T v D _ O L => G.HasNoExactRegularForm v D L → IsFunctionFieldOfGenus (Qb p) L 1 → ∀ l : Fin 2 → O →* Multiplicative (ZMod p), (∀ i, Continuous (l i)) →
    (∀ i V (d : O), IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → l i d = 1) → ¬ ∀ c : Fin 2 → ℤ, (∀ d : O, d.1 ∈ DistinguishedElements T v → ∏ i, l i d ^ c i = 1) → ∀ i, (p : ℤ) ∣ c i := by
  intro p hp Y T v D x hF na vc hx hD O gd og gn l cl cu ind
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have oO := And.intro gd og
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let χ := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom
  have χ1 : ∀ a, χ a = 1 → a = 1 := fun a => ((AddChar.zmodChar_primitive_of_primitive_root p hζ).zmod_char_eq_one_iff p a.toAdd).1
  have χp : ∀ a, χ a ^ p = 1 := fun a => by rw [← map_pow, show a ^ p = 1 from toAdd.injective (by simp), map_one]
  have di : ∀ (l : O.toSubgroup → Multiplicative (ZMod p)) y, y ≠ 0 → (∀ d : O.toSubgroup, T.af d y = χ (l d) • y) → (∀ V (d : O.toSubgroup), IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → l d = 1) → y ^ p ∈ fx (Qb p) T.af O ∧ ((∀ d : O.toSubgroup, d.1 ∈ DistinguishedElements T v → l d = 1) ∨ _) := fun l y y0 k u => by
    have m : y ^ p ∈ fx (Qb p) T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k ⟨d, o⟩, _root_.smul_pow, χp, one_smul]
    exact ⟨m, (root_fixed_by_inertia_or_form_regular na vc a1 hF hx hD O oO y0 m fun V a d o b => by rw [k ⟨d, o⟩, u V ⟨d, o⟩ a b, map_one, one_smul]).imp_left fun f d i => χ1 _ (smul_left_injective _ y0 (((k d).symm.trans (f d d.2 i)).trans (one_smul _ y).symm))⟩
  have ex : ∀ i, ∃ y, y ≠ 0 ∧ (∀ d : O.toSubgroup, T.af d y = χ (l i d) • y) ∧ ReducesToRegularForm v D (fx _ T.af O) (p * D y / y) := fun i => by
    obtain ⟨y, y0, k⟩ := exists_ne_zero_resolvent_act_eq_smul T O (χ.comp (l i)) ((((IsLocallyConstant.iff_continuous _).2 (cl i)).comp χ).isOpen_fiber 1)
    obtain ⟨-, g, hg, g0, r⟩ := (di (l i) y y0 k (cu i)).2.resolve_left fun f => by
      have := ind (Pi.single i 1) (fun d hd => Finset.prod_eq_one fun j _ => by
        by_cases e : j = i
        · rw [e, f d hd, one_zpow]
        · simp [e]) i
      rw [Pi.single_eq_same, Int.natCast_dvd_ofNat, Nat.dvd_one] at this
      exact hp.out.ne_one this
    exact ⟨_, div_ne_zero y0 g0, fun d => by rw [map_div₀, k, (tower_mem_fixedField_iff T _ _).1 hg d d.2, smul_div_assoc]; rfl, r⟩
  choose y y0 k r using ex
  have m := fun i => (di (l i) _ (y0 i) (k i) (cu i)).1
  refine (d1 p Y T v D x hF na vc hx hD O oO.1 2 gn two_ne_zero).1 _ r ?_
  have := G.logarithmicFormsLemma_holds p T.KK v D _ Y.odd na vc x 2 (fun i => y i ^ p) oO.1.1 hD m fun c hc => ind c ((di (fun d => ∏ i, l i d ^ c i) (∏ i, y i ^ c i)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (y0 i)) (fun d => by
      simp only [map_prod, map_zpow₀, map_zpow, k, Algebra.smul_def, mul_zpow, Finset.prod_mul_distrib]) fun V d a b => by simp [fun i => cu i V d a b]).2.resolve_right fun f => f.1 (by
      rw [mul_div_assoc, a5_log D _ y c y0, Finset.mul_sum]
      simpa only [logDeriv_pow_prime (y0 _), mul_div_assoc, mul_left_comm] using hc))
  simpa only [logDeriv_pow_prime (y0 _)] using this
theorem pow_mem_fx_and_fixed_iff_of_Km {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {ζ : ℕ → Qb p} (z : IsPrimitiveRoot (ζ 1) (p ^ 1)) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {y : T.KK} (k : Km T ζ e 1 y) :
    y ^ p ∈ fx (Qb p) T.af O ∧ ∀ d : O, T.af d y = y ↔ PadicInt.toZMod (e d).toAdd = 0 := by
  rw [pow_one] at z
  refine ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, _root_.smul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_smul], fun d => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (e d).toAdd)
  have := congrArg PadicInt.toZMod hw
  rw [map_sub, map_natCast, map_mul, pow_one, map_natCast, ZMod.natCast_self, zero_mul, sub_eq_zero] at this
  rw [k.2, this, ZMod.natCast_eq_zero_iff, ← z.pow_eq_one_iff_dvd, Algebra.smul_def, mul_eq_right₀ k.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
theorem markedFrameLemma_of_ordinaryKummerFormExists (_ : P.LayersAreSmooth) (ku : P.OrdinaryKummerFormExists) (ds : P.OrdinaryDiscs) (_ : P.A0) (a1 : P.A1) (a3 : P.A3) (a4 : P.A4) (d1 : P.D1) (b0 : P.B0) (rc : P.ClassesWithTwoPoles) : P.MarkedFrameLemma := by
  intro p hp Y T v D x hF na vc hx hD ζ r S hζ mk
  have ot := oneBranchPlaceInDisc_top_of_goodOrdinary mk
  obtain ⟨g1, gn, gd, og, C, c1, c2⟩ := mk
  have p0 := hp.out.ne_zero
  have ur : ∀ O : OpenSubgroup Y.Q, Gd v D (fx _ T.af O) x → oneBranchPlaceInDisc T v x O → ∀ {ζ : Qb p} {G y}, IsPrimitiveRoot ζ p → G ∈ fx (Qb p) T.af O → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → IsUnramifiedOverLayer T O y :=
    fun O g o ζ G y k1 k2 k3 k4 => isUnramifiedOverLayer_of_pow_sub_one_lt_one na vc ds b0 hF hx hD O g o (k4 ▸ add_mem (one_mem _) ((fx (Qb p) T.af O).smul_mem k2)) (by
      rw [k4, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) k3).trans_lt (pow_lt_one₀ (norm_nonneg _) (norm_sub_one_pos_and_lt_one k1).2 p0))
  have cc : ∀ i q, ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ Kv (T.af (cu S i q)) V := fun i q => ⟨(C i).comap (T.af q⁻¹).toRingHom, place_of_place_of_mem_iff (T.af q⁻¹) (T.lin.1 _) (fun _ => .rfl) (c1 i).1, fun a => by
    change T.af q⁻¹ _ ∈ C i ↔ T.af q⁻¹ _ ∈ C i
    rw [← gal_mul, cu, mul_assoc, inv_mul_cancel_left, gal_mul]
    exact ((c1 i).2.1 _).2 ⟨_, rfl⟩ _⟩
  have cd : ∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → ∃ i q t, d = q * S.c i t * q⁻¹ := fun V d a b => by
    by_cases n : d = 1
    · exact ⟨0, 1, 1, by simp [n]⟩
    obtain ⟨i, q, e⟩ := c2 V d a n b
    obtain ⟨t, ht⟩ := ((c1 i).2.1 (q⁻¹ * (d * q))).1 fun z => by rw [← e, ← gal_mul, mul_inv_cancel_left, gal_mul, b, e]
    exact ⟨i, q, t, by rw [ht]; group⟩
  have nor : ∀ U : OpenSubgroup Y.Q, (∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ U) → U.toSubgroup.Normal := fun U h => normal_of_isClosed_of_cu_mem S _ U.isClosed fun i q => (cc i q).elim fun V a => h V _ a.1 a.2
  have iso : ∀ d a, v (T.af d a) = v a := fun d a => by
    let Z : Subgroup Y.Q :=
      { carrier := {d | ∀ a, v (T.af d a) = v a}
        mul_mem' := fun {s t} h k a => by rw [map_mul, RingAut.mul_apply, h, k]
        one_mem' := fun a => by rw [map_one]; rfl
        inv_mem' := fun {s} h a => by rw [← h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 a) (by simp)
    have t := open_subgroup_index_prime_induction (· = ⊤) Z rfl (fun V d hV s dV dn dp e => absurd ?_ dV) (Z ⊔ N.toSubgroup) (Subgroup.isOpen_mono le_sup_right N.isOpen) (le_sup_left (a := Z))
    · obtain ⟨z, hz, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (t.ge (Subgroup.mem_top d))
      rw [map_mul, RingAut.mul_apply, hz, hN hn]
    have k := index_prime_step_unramified_or_radicial na vc hV dV dn dp (e ▸ gd.1)
    rw [e] at k
    obtain ⟨c, hc, u⟩ := exists_conj_valuation_extension na vc hV (d := d) fun a ha => k.elim (fun ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ =>
      a3 p Y T v D x hF na vc hx hD ⊤ gd ζ _ G y k1 k2 k3 k4 (ur ⊤ gd ot k1 k2 k3 k4) rfl d trivial a (k5.ge ha)) fun k => by
        by_cases a0 : a = 0
        · simp [a0]
        exact abv_eq_of_abv_sub_lt₂ na (k a ha a0)
    simpa using V.mul_mem (s u) (V.inv_mem hc)
  have lay : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → (Gd v D (fx (Qb p) T.af U) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af U)) ∧ (∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ U) ∧ ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ U := fun O hO =>
    open_subgroup_index_prime_induction (fun U => (Gd v D (fx (Qb p) T.af U) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af U)) ∧ (∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ U) ∧ ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ U) (DistinguishedElements T v)
      ⟨⟨gd, og⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (fun V d hV s dV dn dp e => by
    rcases index_prime_step_unramified_or_radicial na vc hV dV dn dp e.1.1.1 with ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ | k
    · let O : OpenSubgroup Y.Q := ⟨_, Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers d)) hV⟩
      have u := ur O e.1.1 (oneBranchPlaceInDisc_of_Gd na vc ot hx iso O (nor O e.2.1) e.1.1 e.2.2) k1 k2 k3 k4
      have f : ∀ c ∈ O, T.af c y = y → c ∈ V := fun c o h => mem_of_forall_fixedField_act_eq T V hV c fun z m =>
        RingHom.eqOn_field_closure (f := (T.af c).toRingHom) (g := .id _) (by
          rintro _ (⟨a, rfl⟩ | rfl)
          exacts [(tower_mem_fixedField_iff T _ _).1 a.2 c o, h]) (k5.ge m)
      exact ⟨(a4 p Y T v D x hF na vc hx hD O e.1.1 ζ _ G y k1 k2 k3 k4 u rfl _ k5.symm).imp_right fun f => f e.1.2, fun U c a b => f c (e.2.1 U c a b) (u U a c (e.2.1 U c a b) b),
        fun W c a b => f c (e.2.2 W c a b) (((a1 p Y T v D x hF na vc hx hD O e.1.1 ζ _ G y k1 k2 k3 k4 u).2 rfl W a).2 c (e.2.2 W c a b) b)⟩
    · obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v na V hV d fun a ha va => by
        by_cases a0 : a = 0
        · simp [a0]
        exact (k a ha a0).trans_le va
      exact absurd (by simpa using V.mul_mem (s c1) c2) dV) O O.isOpen hO
  obtain ⟨I, e, n, c⟩ := fr_in T.af T.lin.2 na iso
  change _ = DistinguishedElements T v at e
  have cl : ∀ d, (∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → d ∈ U) → d ∈ DistinguishedElements T v := fun d h => e.le (mem_of_forall_openSubgroup_mem_of_isClosed Y I c fun U o => h U (e.ge.trans o))
  have cI : ∀ V d, IsPlaceTrivialOnConstants (Qb p) V → Kv (T.af d) V → d ∈ DistinguishedElements T v := fun V d a b => cl d fun U o => (lay U o).2.1 V d a b
  have uI : ∀ i q, cu S i q ∈ DistinguishedElements T v := fun i q => (cc i q).elim fun V a => cI V _ a.1 a.2
  have gU := fun U o => genus_one_of_unramified gn U (nor U (lay U o).2.1) (lay U o).2.1
  have up := fun U o => not_two_independent_classes_trivial_on_inertia a1 d1 p Y T v D x hF na vc hx hD U (lay U o).1.1 iso cI (gU U o)
  let ρ : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := AddMonoidHom.toMultiplicative PadicInt.toZMod.toAddMonoidHom
  have cρ : Continuous ρ := HyperbolicCurves.gr_lc.continuous
  have ρ1 : ρ (ofAdd 1) = ofAdd 1 := map_one PadicInt.toZMod
  have cnt : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : U.toSubgroup, d.1 ∈ DistinguishedElements T v → l d = 1} = p := fun U o => by
    have u := up U o
    have w := classes_dependent_on_inertia a1 d1 p Y T v D x hF na vc hx hD U (lay U o).1.1 (lay U o).1.2 (gU U o)
    rw [← e] at u w ⊢
    refine card_character_subgroup_eq_prime (bfL Y I U) (fun f m g k a b => u f g a b m k) fun z => ?_
    obtain ⟨l, a, b, l1, l2, l3, l4⟩ := exists_two_independent_classes_trivial_on_cusps S U
    refine w (fun i => ρ.comp (l i)) (fun i => cρ.comp (l1 i).1) (fun i V d s t => ?_) fun k h => ?_
    · obtain ⟨j, q, t, h⟩ := cd V d s t
      rw [MonoidHom.comp_apply, (l1 i).2 j q t d h, map_one]
    have m : ρ.comp (l 0) ^ k 0 * ρ.comp (l 1) ^ k 1 = 1 := z.le ⟨((cρ.comp (l1 0).1).zpow _).mul ((cρ.comp (l1 1).1).zpow _), fun d o => (Fin.prod_univ_two _).symm.trans (h d o)⟩
    have m0 : ((k 0 : ℤ) : ZMod p) = 0 := by simpa [l2, l3, ρ1] using congrArg toAdd (DFunLike.congr_fun m a)
    have m1 : ((k 1 : ℤ) : ZMod p) = 0 := by simpa [l4, m0, ρ1] using congrArg toAdd (DFunLike.congr_fun m b)
    exact Fin.forall_fin_two.2 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 m0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 m1⟩
  have rt : ∀ U : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ U, s⁻¹ * q ∈ DistinguishedElements T v) → ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = DistinguishedElements T v ∧ t.range ≤ U := fun U s => by
    rw [← e] at cnt s ⊢
    obtain ⟨t, t1, t2, t3⟩ := exists_retraction_rank_one_ker_eq Y I n c cnt U (top_unique fun q _ => by
      obtain ⟨u, m, l⟩ := s q
      rw [← mul_inv_cancel_left u q]
      exact Subgroup.mul_mem_sup m l)
    exact ⟨t, g1 ▸ t1, by rw [t2], t3⟩
  obtain ⟨t, t1, t2, -⟩ := rt ⊤ fun q => ⟨q, trivial, e.le (by simp)⟩
  have K := ku p Y T v D ζ t x na vc hζ t1 iso (Set.ext_iff.1 t2) gd.1 hD
  refine ⟨⟨gd, iso, fun U o => (lay U o).1.1, rt, fun W d a b => cl d fun U o => (lay U o).2.2 W d a b, fun σ f s1 s2 s3 => cl f fun U o => by_contra fun fU => ?_⟩, uI, ?_,
    fun U o => ⟨(lay U o).1.2, gU U o, cnt U o⟩⟩
  · have nU := nor U (lay U o).2.1
    have gU := (lay U o).1.1
    obtain ⟨l, l1, l2⟩ := ((rc p Y r S U).2 fun i q => o (uI i q)).2 0 1 0 (f ^ 2) fun h => fU (by
      obtain ⟨k, hk⟩ := Y.pro U
      obtain ⟨j, hj⟩ := (hp.out.odd_of_ne_two Y.odd).pow (n := k)
      have := U.toSubgroup.pow_index_mem f
      rw [hk, hj, pow_succ, pow_mul] at this
      exact (mul_mem_cancel_left (pow_mem (by simpa using h.2) j)).1 this)
    obtain ⟨y, hy⟩ := (K U l x 1 l1 gU.1).1
    obtain ⟨y1, y2⟩ := pow_mem_fx_and_fixed_iff_of_Km (hζ 1).1 hy
    obtain ⟨N, ϖ, -, N1, -, N2⟩ := gU.1.2.1 {⟨_, y1⟩}
    obtain ⟨j, hj⟩ := (N2 _ (N1 _ (Finset.mem_singleton_self _))).1 (pow_ne_zero _ hy.1)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ j) hp.out.pos
    rw [← norm_zpow, ← hw, ← vc, map_pow (algebraMap _ _)] at hj
    have w0 : algebraMap _ T.KK w ^ p ≠ 0 := v.ne_zero_iff.1 (hj ▸ v.ne_zero (pow_ne_zero _ hy.1))
    have z1 : (y / algebraMap _ _ w) ^ p ∈ fx (Qb p) T.af U := by rw [div_pow]; exact div_mem y1 (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    have z2 : v ((y / algebraMap _ _ w) ^ p) = 1 := by rw [div_pow, map_div₀, ← hj, div_self (v.ne_zero (pow_ne_zero _ hy.1))]
    have z3 : ∀ d, T.af d (y / algebraMap _ _ w) = y / algebraMap _ _ w ↔ T.af d y = y := fun d => by rw [map_div₀, T.lin.1, div_left_inj' ((pow_ne_zero_iff p0).1 w0)]
    generalize y / algebraMap _ _ w = z at z1 z2 z3
    have s4 : ∀ d a, T.af d (σ a) = σ (T.af d a) := fun d a => (DFunLike.congr_fun (s1 d).eq a).symm
    have z4 : σ (z ^ p) ≠ 0 := v.ne_zero_iff.1 (by rw [s2, z2]; exact one_ne_zero)
    obtain ⟨V, v1, v2⟩ := cc 0 f
    have := isUnramifiedOverLayer_of_pow_sub_one_lt_one na vc ds b0 hF hx hD U gU (oneBranchPlaceInDisc_of_Gd na vc ot hx iso U nU gU (lay U o).2.2) (y := T.af f z / σ z) (by
      rw [div_pow, ← map_pow, ← map_pow]
      exact div_mem (af_mem_fx_of_normal nU f z1) ((tower_mem_fixedField_iff T _ _).2 fun d m => by rw [s4, (tower_mem_fixedField_iff T _ _).1 z1 d m])) (by
      rw [div_pow, ← map_pow, ← map_pow, div_sub_one z4, map_div₀, s2, z2, div_one, v.map_sub]
      exact s3 _ z2.le) V v1 _ (o (uI 0 f)) v2
    rw [map_div₀, s4, (z3 _).2 ((y2 ⟨_, o (uI 0 f)⟩).2 (by rw [(l2 0 f _ rfl).2 (by simpa using fU) (by simpa [sq] using fU)]; simp)),
      div_left_inj' (by rwa [map_pow, pow_ne_zero_iff p0] at z4), ← gal_mul, show cu S 0 f * f = f * cu S 0 1 by simp [cu], gal_mul, (T.af f).injective.eq_iff, z3] at this
    have := (y2 ⟨_, o (uI 0 1)⟩).1 this
    rw [(l2 0 1 _ rfl).1 (by simp)] at this
    simp at this
  obtain ⟨l, a, b, l1, l2, l3, l4⟩ := exists_two_independent_classes_trivial_on_cusps S ⊤
  obtain ⟨i, d, di, h⟩ : ∃ (i : _) (d : (⊤ : OpenSubgroup Y.Q).toSubgroup), d.1 ∈ DistinguishedElements T v ∧ ρ (l i d) ≠ 1 := by
    by_contra! h
    exact up ⊤ (fun _ _ => trivial) (ρ.comp (l 0)) (ρ.comp (l 1)) a b ⟨cρ.comp (l1 0).1, h 0⟩ ⟨cρ.comp (l1 1).1, h 1⟩ ((congrArg ρ l2).trans ρ1) ((congrArg ρ l3).trans ρ.map_one) ((congrArg ρ l4).trans ρ1)
  obtain ⟨⟨y, hy⟩, k⟩ := K ⊤ (l i) x 1 (l1 i).1 gd.1
  obtain ⟨y1, y2⟩ := pow_mem_fx_and_fixed_iff_of_Km (hζ 1).1 hy
  refine ⟨p * D y / y, le_antisymm ?_ (not_lt.1 ((root_fixed_by_inertia_or_form_regular na vc a1 hF hx hD ⊤ ⟨gd, og⟩ hy.1 y1 fun V s c o t => ?_).resolve_left fun f => h ((y2 d).1 (f d d.2 di))).1), fun _ _ => trivial, l i, ⟨y, hy, rfl⟩,
    by simpa using (k 1).1 y hy (by simpa [hD] using absValue_natCast_prime_lt_one vc), fun j q d h => ⟨False.elim, fun _ => (l1 i).2 j q _ d h⟩⟩
  · simpa only [one_mul, hD, map_one, logDeriv_pow_prime hy.1] using kummerBound_le gd.1 y1 (pow_ne_zero _ hy.1) 1
  · obtain ⟨j, q, t, h⟩ := cd V c s t
    exact (y2 ⟨c, o⟩).2 (by rw [(l1 i).2 j q t _ h]; simp)
end ProPGrothendieck.CurveTowers.A.P
