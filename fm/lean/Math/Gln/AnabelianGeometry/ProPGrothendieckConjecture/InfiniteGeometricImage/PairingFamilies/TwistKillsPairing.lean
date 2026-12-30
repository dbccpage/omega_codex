import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TranslationInvariantMass

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q}
theorem v2_lr (o : IsOpen (O : Set Y.Q)) {l : Y.Q → ℤ_[p]} (hl : IsZeroExtendedHom O l) {a r} (ma : a ∈ O) (mr : r ∈ O) (c : Commute r a) (r1 : r ≠ 1) (n : l a ≠ 0) : l r ≠ 0 := by
  obtain ⟨e, -, k⟩ := exists_padicInt_embedding_range_eq_centralizer r1
  obtain ⟨s, rfl⟩ := (k a).1 c.symm
  obtain ⟨t, rfl⟩ := (k r).1 rfl
  have z : ∀ {s}, e s ∈ O → ∀ v : ℤ_[p], e (ofAdd (s.toAdd * v)) ∈ O ∧ l (e (ofAdd (s.toAdd * v))) = v * l (e s) := fun {s} m v => by
    have c : Continuous fun v : ℤ_[p] => e (ofAdd (s.toAdd * v)) := e.continuous.comp (continuous_const.mul continuous_id : Continuous fun v : ℤ_[p] => s.toAdd * v)
    refine PadicInt.denseRange_natCast.induction_on v (((O.isClosed_of_isOpen o).preimage c).inter (isClosed_eq (hl.1.comp c) (continuous_id.mul continuous_const))) fun k => ?_
    rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, ofAdd_toAdd, u_n hl m, nsmul_eq_mul]
    exact ⟨pow_mem m k, rfl⟩
  obtain ⟨v, q | q⟩ := ValuationRing.cond s.toAdd t.toAdd
  · have := (z ma v).2
    rw [q, ofAdd_toAdd] at this
    exact this ▸ mul_ne_zero (fun w => r1 (by rw [← ofAdd_toAdd t, ← q, w, mul_zero, ofAdd_zero, map_one])) n
  · have := (z mr v).2
    rw [q, ofAdd_toAdd] at this
    exact right_ne_zero_of_mul (this ▸ n)
theorem v2_tw (h : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) {f : Y.Q → ℤ_[p]} (hf : IsZeroExtendedHom U f) {a b c} (mc : c ∈ O) (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (H : ∀ C, IsOpenCharacteristicSubgroup C → ∃ t, ∃ r ∈ C, HasMultiplier₂ t 1 ∧ (∀ y, y⁻¹ * t y ∈ C) ∧ r ≠ 1 ∧ Commute r a ∧ t a = a ∧ t c = c ∧ t b = r⁻¹ * b * r) : I O a b = 0 := by_contra fun n => by
  have ma : a ∈ O := by_contra fun m => n (u_off h o m b)
  have mb : b ∈ O := by_contra fun w => n ((u_ho h o ma).2.1 b w)
  have hl := u_ho h o mb
  have st : ∀ W ≤ O, IsOpen (W : Set Y.Q) → ∀ g ∈ O, a⁻¹ * (c * a * c⁻¹) ∈ W → g⁻¹ * b * g ∈ W → I W (a⁻¹ * (c * a * c⁻¹)) (g⁻¹ * b * g) = 0 := fun W l oW g mg mx mz => by
    obtain ⟨C, cr, cW⟩ := exists_Cr_subset_of_isOpen Y oW W.one_mem
    obtain ⟨t, r, r1, t1, t2, r2, r3, t3, t4, t5⟩ := H C cr
    have ke : ∀ V : Subgroup Y.Q, W ≤ V → ∀ y, t y ∈ V ↔ y ∈ V := fun V k y => by rw [← V.mul_mem_cancel_right (y := y) (k (cW (t2 y)))]; simp
    have rO := l (cW r1)
    have lt : ∀ y, I O b (t y) = I O b y := fun y => by
      have := (h O o).2.2.1 t 1 t1 ⟨o, ke O l⟩ y b
      rw [(h O o).2.1, (h O o).2.1 b, ← one_mul (I O y b), ← Units.val_one, ← this, t5]
      by_cases m : t y ∈ O
      · rw [(v2_ho (u_ho h o m) rO mb).2]
      · rw [u_off h o m, u_off h o m]
    refine pairing_eq_zero_of_translation_invariant h oW l hl mx mz ?_ ?_ (v2_lr o hl ma rO r3 r2 (by rwa [(h O o).2.1, neg_ne_zero])) fun N V oV hV y m => ⟨g⁻¹ * r * g * y * ((g * y)⁻¹ * t (g * y)),
      mul_mem (mul_mem (cW ((normal_of_Cr cr).conj_mem' r r1 g)) m) (cW (t2 _)), ?_, ?_⟩
    · rw [(v2_ho hl ma (mul_mem (mul_mem mc ma) (inv_mem mc))).1, ← inv_inv c, inv_inv c⁻¹, (v2_ho hl (inv_mem mc) ma).2, sub_self]
    · rw [(v2_ho hl mg mb).2, self_eq_neg.1 ((h O o).2.1 b b)]
    · have gy := mul_mem mg (l m)
      have gr := mul_mem (mul_mem (inv_mem mg) rO) mg
      rw [hl.2.2 _ (mul_mem gr (l m)) _ (l (cW (t2 _))), hl.2.2 _ gr _ (l m), (v2_ho hl mg rO).2, (v2_ho hl gy ((ke O l _).2 gy)).1, lt]; ring
    · have := (h V oV).2.2.1 t 1 t1 ⟨oV, fun y => by rw [hV, hV, lt, ke W le_rfl]⟩ (a⁻¹ * (c * a * c⁻¹)) (y⁻¹ * (g⁻¹ * b * g) * y)
      simpa [t3, t4, t5, mul_assoc] using this
  refine n (pairing_eq_zero_of_translation_invariant h o le hf ma mb fa fb fc fun N V oV hV g m => ⟨g * c, mul_mem m mc, hf.2.2 _ (le m) _ (le mc), ?_⟩)
  have cj : ∀ y ∈ O, ∀ z, y⁻¹ * z * y ∈ V ↔ z ∈ V := fun y k z => by
    rw [hV, hV, O.mul_mem_cancel_right k, O.mul_mem_cancel_left (inv_mem k)]
    exact and_congr_right fun w => by rw [(v2_ho hf (le k) (le w)).2]
  have aV := (hV a).2 ⟨ma, by simp [fa]⟩
  have zV := (cj g m b).2 ((hV b).2 ⟨mb, by simp [fb]⟩)
  have kc : IsOpenInvariant (conj c) V := ⟨oV, by simpa using cj _ (inv_mem mc)⟩
  have cV : c * a * c⁻¹ ∈ V := (kc.2 a).2 aV
  have := st V (fun y w => ((hV y).1 w).1) oV g m (mul_mem (inv_mem aV) cV) zV
  rw [(h V oV).2.1, neg_eq_zero, (v2_ho (u_ho h oV zV) aV cV).1, sub_eq_zero, (h V oV).2.1, (h V oV).2.1 _ a, neg_inj] at this
  rw [← this]
  simpa [mul_assoc] using ((h V oV).2.2.1 _ 1 (hasMultiplier_conj_one c) kc a ((g * c)⁻¹ * b * (g * c))).symm
theorem v2_le (h : IsIntersectionPairingFamily I) {G : Subgroup (MulAut Y.Q)} (cG : ∀ k ∈ G, Continuous k) (fo : ∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) {F F'} (v : IsVertexSubgroup G F) (v' : IsVertexSubgroup G F') {a b} (a1 : a ≠ 1) (m : a ∈ F) (m' : a ∈ F') (mb : b ∈ F')
    (np : ∀ O', IsOpenCharacteristicSubgroup O' → ∃ O ≤ O', ∃ n : ℕ, IsOpenCharacteristicSubgroup O ∧ ¬ PairingVanishesOn O (a ^ n) (b ^ n)) : F' ≤ F := by
  obtain ⟨S, s0, s1, s2, x, mx, y, my, xy⟩ := v
  obtain ⟨S', -, s1', s2', -⟩ := v'
  obtain ⟨e, ei, ec⟩ := exists_padicInt_embedding_range_eq_centralizer a1
  obtain ⟨c, mc, ac⟩ : ∃ c ∈ F, ¬ Commute a c := by
    by_contra! k
    obtain ⟨s, rfl⟩ := (ec x).1 (k x mx).symm
    obtain ⟨t, rfl⟩ := (ec y).1 (k y my).symm
    exact xy ((Commute.all s t).map e)
  have := v2_in (Y := Y)
  let T := stabilizer _ a ⊓ stabilizer _ c ⊓ (S' ⊓ (stabilizer _ a ⊓ stabilizer _ b) ⊔ In Y)
  have i : T.relIndex S ≠ 0 := Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero ((v2_or S a).1 ((s2 a).1 m)) ((v2_or S c).1 ((s2 c).1 mc))) (mt (Subgroup.relIndex_eq_zero_of_le_right s0) (relIndex_sup_inner_ne_zero s1' (by
    rw [Subgroup.inf_relIndex_left]; exact Subgroup.relIndex_inf_ne_zero ((v2_or S' a).1 ((s2' a).1 m')) ((v2_or S' b).1 ((s2' b).1 mb)))))
  by_cases k : T ⊓ S ≤ S'
  · exact fun z w => (s2 z).2 ((v2_or S z).2 (Subgroup.relIndex_ne_zero_trans (mt (Subgroup.relIndex_eq_zero_of_le_right k) ((v2_or S' z).1 ((s2' z).1 w))) (by rwa [Subgroup.inf_relIndex_right])))
  obtain ⟨s, ⟨⟨⟨sa, sc⟩, w⟩, sS⟩, ns⟩ := SetLike.not_le_iff_exists.1 k
  rw [sup_comm] at w
  obtain ⟨_, ⟨q, rfl⟩, s', ⟨u1, u2, u3⟩, es⟩ := Subgroup.mem_sup_of_normal_left.1 w
  change s a = a at sa
  change s c = c at sc
  have cs := cG s (s0 sS)
  have sb : s b = q * b * q⁻¹ := by rw [← es]; exact congrArg (conj q) u3
  have qa : Commute q a := mul_inv_eq_iff_eq_mul.1 ((congrArg (conj q) u2).symm.trans (by rw [← es] at sa; exact sa))
  obtain ⟨τ, rfl⟩ := (ec q).1 qa
  have τ1 : τ ≠ 1 := fun z => ns (by simpa [← es, z] using u1)
  have sq : s (e τ) = e τ := by
    obtain ⟨α, rfl⟩ := (ec a).1 rfl
    obtain ⟨u, hu⟩ := (ec (s (e (ofAdd 1)))).1 (sa ▸ (((Commute.all _ α).map e).map s))
    have k := VirtuallySolubleAction.map_ofAdd_mul_eq_of_eq (f := s.toMonoidHom.comp e.toMonoidHom) (g := e.toMonoidHom) (cs.comp e.continuous) e.continuous (a := 1) (b := u.toAdd) hu
    simp only [mul_one] at k
    have : u.toAdd = 1 := mul_left_cancel₀ (fun z => a1 ((congrArg e z).trans (map_one e))) ((congrArg toAdd (ei ((k α.toAdd).symm.trans sa))).trans (mul_one _).symm)
    simpa [this] using k τ.toAdd
  have fx : ∀ {z}, s z = z → ∀ j : ℕ, (s ^ j) z = z := fun o j => pow_mem (show s ∈ stabilizer _ _ from o) j
  have pb : ∀ j : ℕ, (s ^ j) b = e τ ^ j * b * (e τ ^ j)⁻¹ := fun j => j.rec (by simp) fun j o => by
    rw [pow_succ', MulAut.mul_apply, o]; simp [sb, sq, pow_succ, mul_assoc]
  obtain ⟨U, oU, aU, hU⟩ := v2_f ac
  obtain ⟨O', cr', l'⟩ := exists_Cr_subset_of_isOpen Y oU U.one_mem
  obtain ⟨O, l, n, cr, z⟩ := np O' cr'
  obtain ⟨f, f1, f2, f3, j, f4⟩ := hU (b ^ n)
  have yU : c ^ j * a * (c ^ j)⁻¹ ∈ U := by_contra fun k => f4 (f1.2.1 _ k)
  refine (z ((pairing_zero_iff h cr.1).2 (v2_tw h cr.1 (fun _ w => l' (l w)) f1 ((index_ne_zero_and_pow_index_mem cr).2 (c ^ j * a * (c ^ j)⁻¹)) (by rw [u_n f1 aU, f2, smul_zero]) f3
    (by rw [u_n f1 yU]; exact smul_ne_zero (index_ne_zero_and_pow_index_mem cr).1 f4) fun C cC => ?_))).elim
  obtain ⟨u, hu⟩ := exists_hasMultiplier_of_continuous h cs
  obtain ⟨k, k0, k1⟩ := (fo s (s0 sS) u hu).exists_pow_eq_one
  have := normal_of_Cr cC
  obtain ⟨d, d0, d1, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cC (continuous_coe_pow cs (k * C.index)))
  rw [← pow_mul] at d1
  refine ⟨_, (e τ ^ (k * C.index * d))⁻¹, inv_mem (by rw [mul_right_comm, pow_mul]; exact (index_ne_zero_and_pow_index_mem cC).2 _), by simpa [mul_assoc, pow_mul u, k1] using hasMultiplier_pow hu (k * C.index * d), d1, inv_ne_one.2 fun w => τ1 ?_,
    (qa.pow_pow _ _).inv_left, by rw [map_pow, fx sa], by simp [fx sa, fx sc], by rw [map_pow, pb, conj_pow, inv_inv]⟩
  exact (pow_eq_one_iff_left (mul_ne_zero (mul_ne_zero k0.ne' (index_ne_zero_and_pow_index_mem cC).1) d0)).1 (ei ((map_pow e _ _).trans (w.trans (map_one e).symm)))
theorem v2_v1 (v1 : V1) : V2 := by
  intro p _ Y G cp i0 fo ar F F' v v' ne
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  have cG : ∀ k ∈ G, Continuous k := let ⟨_, _, _, _, _, _, κ, cκ, eG⟩ := cp; by rintro _ m; obtain ⟨e, rfl⟩ := eG.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨⟨a, m, m'⟩, a1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 ne
  obtain ⟨b, nb, og⟩ := ar a (node_of_mem_vertex_of_inner_le cp.1 cG v m fun z => a1 (Subtype.ext z))
  simp only [Og, not_forall] at og
  obtain ⟨O, cr, g, n, np⟩ := og
  have np' := mt (pairing_zero_iff h cr.1).2 np
  have an : a ^ n ≠ 1 := fun z => np' (u_cm h cr.1 (z ▸ Commute.one_left _))
  have bn : VirtuallySolubleAction.HoldsForPowersOnAllLayers p G (b ^ n) := ⟨fun z => np' (u_cm h cr.1 (by simp [z])), fun O i c w => by rw [← pow_mul] at w ⊢; exact nb.2 O _ c w⟩
  obtain ⟨g', -, F'', v'', x1, x2, x3⟩ := v1 p Y G cp i0 fo O _ _ cr.1 (node_of_mem_vertex_of_inner_le cp.1 cG v (pow_mem m n) an) (nd_apply_of_continuous (Subgroup.le_normalizer (cp.1 ⟨g, rfl⟩)) (hasMultiplier_conj_one g).1 bn) np
  simp only [← conj_pow] at x3
  have e : ∀ F, IsVertexSubgroup G F → a ∈ F → F = F'' := fun F v m =>
    have l := v2_le h cG fo v v'' an (pow_mem m n) x1 x2 x3
    (v2_le h cG fo v'' v an x1 (pow_mem m n) (l x2) x3).antisymm l
  exact (e F v m).trans (e F' v' m').symm
theorem v2_of (_ : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (_ : K0) (v1 : V1) : V2 := v2_v1 v1
end ProPGrothendieck.SO.U
