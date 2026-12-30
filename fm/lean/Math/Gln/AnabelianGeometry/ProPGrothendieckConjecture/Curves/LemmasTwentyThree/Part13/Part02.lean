import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity oneBranchPlaceInDisc IsUnramifiedOverLayer)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {C : Fin (r + 1) → ValuationSubring T.KK}
theorem oneBranchPlaceInDisc_of_hasFormWithZeros (mk : HasFormWithZerosAtFirstCusp T S v D x C) : oneBranchPlaceInDisc T v x ⊤ := fun W V V' d d' w s s' n k n' k' a m => by
  obtain ⟨-, -, -, -, -, ⟨-, u2⟩, u1, -⟩ := mk
  obtain ⟨i, q, e⟩ := u2 V d s.1 n k
  obtain ⟨j, o, e'⟩ := u2 V' d' s'.1 n' k'
  have t : ∀ q, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, T.af q a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ (W.valuation a < 1 → W.valuation (T.af q a) < 1) := fun q a m => by
    rw [(tower_mem_fixedField_top_iff T a).1 (A.P.mem_field_of_mem_Lr m)]; exact ⟨m, id⟩
  obtain rfl := u1 i j W w (A.P.specializes_of_map _ (T.lin.1 q) e (t q) s) (A.P.specializes_of_map _ (T.lin.1 o) e' (t o) s')
  have := (e' a).trans (e a).symm
  rwa [(tower_mem_fixedField_top_iff T a).1 m, (tower_mem_fixedField_top_iff T a).1 m] at this
variable (b0 : A.P.B0) (hF : CentralizerFixesRootsOfUnity T) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (hx : x ∈ fx (Qb p) T.af ⊤) (hD : D x = 1)
include b0 hF na vc hx hD
theorem unramified_of_pow_eq_one_add_smul (O : OpenSubgroup Y.Q) (g : Gd v D (fx _ T.af O) x) (o : oneBranchPlaceInDisc T v x O) {ζ : Qb p} {G y : T.KK} (k1 : IsPrimitiveRoot ζ p) (k2 : G ∈ fx (Qb p) T.af O) (k3 : v G ≤ 1)
    (k4 : y ^ p = 1 + (ζ - 1) ^ p • G) : IsUnramifiedOverLayer T O y :=
  A.P.isUnramifiedOverLayer_of_pow_sub_one_lt_one na vc A.P.discs_statement_holds b0 hF hx hD O g o (k4 ▸ add_mem (one_mem _) ((fx (Qb p) T.af O).smul_mem k2)) (by
    rw [k4, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) k3).trans_lt (pow_lt_one₀ (norm_nonneg _) (norm_sub_one_pos_and_lt_one k1).2 hp.out.ne_zero))
theorem abv_action_eq_of_oneBranchPlaceInDisc (gd : Gd v D (fx (Qb p) T.af ⊤) x) (ot : oneBranchPlaceInDisc T v x ⊤) (d : Y.Q) (a : T.KK) : v (T.af d a) = v a := by
  have a1 := A.P.a1_of A.P.discs_statement_holds (A.P.a0_of A.P.discs_statement_holds)
  have a3 := A.P.a3_of A.P.discs_statement_holds a1
  let Z : Subgroup Y.Q :=
    { carrier := {d | ∀ a, v (T.af d a) = v a}
      mul_mem' := fun {s t} h k a => by rw [map_mul, RingAut.mul_apply, h, k]
      one_mem' := fun a => by rw [map_one]; rfl
      inv_mem' := fun {s} h a => by rw [← h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 a) (by simp)
  have t := A.P.open_subgroup_index_prime_induction (· = ⊤) Z rfl (fun V d hV s dV dn dp e => absurd ?_ dV) (Z ⊔ N.toSubgroup) (Subgroup.isOpen_mono le_sup_right N.isOpen) (le_sup_left (a := Z))
  · obtain ⟨z, hz, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (t.ge (Subgroup.mem_top d))
    rw [map_mul, RingAut.mul_apply, hz, hN hn]
  have k := A.P.index_prime_step_unramified_or_radicial na vc hV dV dn dp (e ▸ gd.1)
  rw [e] at k
  obtain ⟨c, hc, u⟩ := A.P.exists_conj_valuation_extension na vc hV (d := d) fun a ha => k.elim (fun ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ =>
    a3 p Y T v D x hF na vc hx hD ⊤ gd ζ _ G y k1 k2 k3 k4 (unramified_of_pow_eq_one_add_smul b0 hF na vc hx hD ⊤ gd ot k1 k2 k3 k4) rfl d trivial a (k5.ge ha)) fun k => by
      by_cases a0 : a = 0
      · simp [a0]
      exact abv_eq_of_abv_sub_lt₂ na (k a ha a0)
  simpa using V.mul_mem (s u) (V.inv_mem hc)
omit b0 in
theorem mem_of_Kv_zpowers_sup_step_over_inertia {V : Subgroup Y.Q} {d : Y.Q} (hV : IsOpen (V : Set Y.Q)) (s : DistinguishedElements T v ⊆ V) (dV : d ∉ V) (dn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (dp : d ^ p ∈ V)
    (e : Gd v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)))
    (ur : ∀ {ζ : Qb p} {G y : T.KK}, IsPrimitiveRoot ζ p → G ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → y ∈ fx (Qb p) T.af V → IsUnramifiedOverLayer T (Subgroup.zpowers d ⊔ V) y) :
    (Gd v D (fx (Qb p) T.af V) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af V)) ∧ (∀ U c, IsPlaceTrivialOnConstants (Qb p) U → c ∈ Subgroup.zpowers d ⊔ V → Kv (T.af c) U → c ∈ V) ∧
      ∀ W c, IsSpecialFibrePoint₂ p v W → c ∈ Subgroup.zpowers d ⊔ V → Kv (T.af c) W → c ∈ V := by
  have a1 := A.P.a1_of A.P.discs_statement_holds (A.P.a0_of A.P.discs_statement_holds)
  have a4 := A.P.a4_of A.P.discs_statement_holds a1 (A.P.a3_of A.P.discs_statement_holds a1)
  rcases A.P.index_prime_step_unramified_or_radicial na vc hV dV dn dp e.1.1 with ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ | k
  · let O : OpenSubgroup Y.Q := ⟨_, Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers d)) hV⟩
    have u : IsUnramifiedOverLayer T O y := ur k1 k2 k3 k4 (k5.le (IntermediateField.mem_adjoin_simple_self _ y))
    have f : ∀ c ∈ O, T.af c y = y → c ∈ V := fun c o h => mem_of_forall_fixedField_act_eq T V hV c fun z m =>
      RingHom.eqOn_field_closure (f := (T.af c).toRingHom) (g := .id _) (by
        rintro _ (⟨a, rfl⟩ | rfl)
        exacts [(tower_mem_fixedField_iff T _ _).1 a.2 c o, h]) (k5.ge m)
    exact ⟨(a4 p Y T v D x hF na vc hx hD O e.1 ζ _ G y k1 k2 k3 k4 u rfl _ k5.symm).imp_right fun f => f e.2, fun U c a o b => f c o (u U a c o b),
      fun W c a o b => f c o (((a1 p Y T v D x hF na vc hx hD O e.1 ζ _ G y k1 k2 k3 k4 u).2 rfl W a).2 c o b)⟩
  · obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v na V hV d fun a ha va => by
      by_cases a0 : a = 0
      · simp [a0]
      exact (k a ha a0).trans_le va
    exact absurd (by simpa using V.mul_mem (s c1) c2) dV
omit b0 hF na vc hx hD in
theorem exists_pow_mem_and_normal_zpowers_sup (N : Subgroup Y.Q) (o : IsOpen (N : Set Y.Q)) [nN : N.Normal] (h : N ≠ ⊤) : ∃ d, d ∉ N ∧ d ^ p ∈ N ∧ (Subgroup.zpowers d ⊔ N).Normal := by
  have := N.quotient_finite_of_isOpen o
  obtain ⟨e, he⟩ := Y.pro ⟨N, o⟩
  have pg : IsPGroup p (Y.Q ⧸ N) := .of_card (n := e) he
  have : Nontrivial (Y.Q ⧸ N) := by
    obtain ⟨q, hq⟩ : ∃ q, q ∉ N := by
      by_contra! a
      exact h (top_unique fun q _ => a q)
    exact ⟨⟨(q : Y.Q ⧸ N), 1, fun a => hq ((QuotientGroup.eq_one_iff q).1 a)⟩⟩
  have nt := pg.center_nontrivial
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p ((pg.to_subgroup (Subgroup.center (Y.Q ⧸ N))).card_eq_or_dvd.resolve_left fun a =>
    not_subsingleton _ ((Nat.card_eq_one_iff_unique.1 a).1))
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective z.1
  have z1 : z.1 ≠ 1 := fun a => hp.out.ne_one (by rw [← hz, orderOf_eq_one_iff]; exact Subtype.ext a)
  have zp : z.1 ^ p = 1 := congrArg Subtype.val ((congrArg (z ^ ·) hz.symm).trans (pow_orderOf_eq_one z))
  have e1 : Subgroup.zpowers d ⊔ N = (Subgroup.zpowers z.1).comap (QuotientGroup.mk' N) := le_antisymm
    (sup_le (Subgroup.zpowers_le.2 (Subgroup.mem_comap.2 (hd ▸ Subgroup.mem_zpowers _))) fun n m => Subgroup.mem_comap.2 (by rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 m]; exact one_mem _)) fun y m => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 m)
      rw [← mul_inv_cancel_left (d ^ k) y]
      exact Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers d k) (QuotientGroup.eq.1 (by rw [QuotientGroup.mk_zpow, hd]; exact hk))
  refine ⟨d, fun a => z1 (hd ▸ (QuotientGroup.eq_one_iff d).2 a), (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow, hd, zp]), ?_⟩
  rw [e1]
  have : (Subgroup.zpowers z.1).Normal := ⟨fun n m g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 m
    rw [Subgroup.mem_center_iff.1 (zpow_mem z.2 k) g, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers _ k⟩
  exact this.comap _
theorem normal_layer_over_inertia_contains_stabilizers (gd : Gd v D (fx (Qb p) T.af ⊤) x) (og : G.HasNoExactRegularForm v D (fx (Qb p) T.af ⊤)) (ot : oneBranchPlaceInDisc T v x ⊤) : ∀ (n : ℕ) (N : Subgroup Y.Q), N.index = n → IsOpen (N : Set Y.Q) → N.Normal → DistinguishedElements T v ⊆ N →
    (Gd v D (fx (Qb p) T.af N) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af N)) ∧ (∀ U c, IsPlaceTrivialOnConstants (Qb p) U → Kv (T.af c) U → c ∈ N) ∧ ∀ W c, IsSpecialFibrePoint₂ p v W → Kv (T.af c) W → c ∈ N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn o nN s
    by_cases t : N = ⊤
    · subst t
      exact ⟨⟨gd, og⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    obtain ⟨d, dV, dp, nM⟩ := exists_pow_mem_and_normal_zpowers_sup N o t
    have := N.quotient_finite_of_isOpen o
    have := N.finiteIndex_of_finite_quotient
    have oM : IsOpen ((Subgroup.zpowers d ⊔ N : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_right o
    have lt : N < Subgroup.zpowers d ⊔ N := lt_of_le_of_ne le_sup_right fun a => dV (a ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers d))
    obtain ⟨e, e1, e2⟩ := ih _ (hn ▸ Subgroup.index_strictAnti lt) _ rfl oM nM (s.trans (show (N : Set Y.Q) ⊆ _ from lt.le))
    obtain ⟨f, f1, f2⟩ := mem_of_Kv_zpowers_sup_step_over_inertia hF na vc hx hD o s dV (by rw [Subgroup.normalizer_eq_top]; trivial) dp e fun k1 k2 k3 k4 _ =>
      unramified_of_pow_eq_one_add_smul b0 hF na vc hx hD ⟨_, oM⟩ e.1 (A.P.oneBranchPlaceInDisc_of_Gd na vc ot hx (abv_action_eq_of_oneBranchPlaceInDisc b0 hF na vc hx hD gd ot) ⟨_, oM⟩ nM e.1 e2) k1 k2 k3 k4
    exact ⟨f, fun U c a b => f1 U c a (e1 U c a b) b, fun W c a b => f2 W c a (e2 W c a b) b⟩
theorem stabilizer_mem_inertia_and_layers_good_ordinary (gd : Gd v D (fx (Qb p) T.af ⊤) x) (og : G.HasNoExactRegularForm v D (fx (Qb p) T.af ⊤)) (ot : oneBranchPlaceInDisc T v x ⊤) : (∃ I : Subgroup Y.Q, (I : Set Y.Q) = DistinguishedElements T v ∧ I.Normal ∧ IsClosed (I : Set Y.Q)) ∧
    (∀ U c, IsPlaceTrivialOnConstants (Qb p) U → Kv (T.af c) U → c ∈ DistinguishedElements T v) ∧ (∀ W c, IsSpecialFibrePoint₂ p v W → Kv (T.af c) W → c ∈ DistinguishedElements T v) ∧ ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Gd v D (fx (Qb p) T.af U) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af U) := by
  obtain ⟨I, e, n, c⟩ := fr_in T.af T.lin.2 na (abv_action_eq_of_oneBranchPlaceInDisc b0 hF na vc hx hD gd ot)
  change _ = DistinguishedElements T v at e
  have cl : ∀ d, (∀ N : Subgroup Y.Q, IsOpen (N : Set Y.Q) → N.Normal → DistinguishedElements T v ⊆ N → d ∈ N) → d ∈ DistinguishedElements T v := fun d h => e.le (A.P.mem_of_forall_openSubgroup_mem_of_isClosed Y I c fun U o => by
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have := U.toSubgroup.finiteIndex_of_finite_quotient
    exact U.toSubgroup.normalCore_le (h _ (U.toSubgroup.normalCore.isOpen_of_isClosed_of_finiteIndex (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
      (e.ge.trans (show (I : Set Y.Q) ⊆ _ from Subgroup.normal_le_normalCore.2 o))))
  have nr := fun N o nN s => normal_layer_over_inertia_contains_stabilizers b0 hF na vc hx hD gd og ot _ N rfl o nN s
  have cI : ∀ U c, IsPlaceTrivialOnConstants (Qb p) U → Kv (T.af c) U → c ∈ DistinguishedElements T v := fun U c a b => cl c fun N o nN s => (nr N o nN s).2.1 U c a b
  refine ⟨⟨I, e, n, c⟩, cI, fun W c a b => cl c fun N o nN s => (nr N o nN s).2.2 W c a b, fun U hU => ?_⟩
  exact A.P.open_subgroup_index_prime_induction (fun U => Gd v D (fx (Qb p) T.af U) x ∧ G.HasNoExactRegularForm v D (fx (Qb p) T.af U)) (DistinguishedElements T v) ⟨gd, og⟩ (fun V d hV s dV dn dp e =>
    (mem_of_Kv_zpowers_sup_step_over_inertia hF na vc hx hD hV s dV dn dp e fun _ _ _ _ hy V' pl c _ k => (tower_mem_fixedField_iff T _ _).1 hy c (s (cI V' c pl k))).1) U U.isOpen hU
end ProPGrothendieck.CurveTowers.W
