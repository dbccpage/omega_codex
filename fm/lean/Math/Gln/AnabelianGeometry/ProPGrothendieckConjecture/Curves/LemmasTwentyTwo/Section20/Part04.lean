import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers.T.B
open AbsoluteGrothendieck.L0 (Qb)
theorem norm_primitiveRoot_sub_one_pow_eq_norm_prime {p k : ℕ} [hp : Fact p.Prime] {ζ : Qb p} (z : IsPrimitiveRoot ζ (p ^ (k + 1))) : ‖ζ - 1‖ ^ (p ^ k * (p - 1)) = ‖(p : Qb p)‖ := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have le : ∀ {a b : Qb p}, IsPrimitiveRoot a (p ^ (k + 1)) → IsPrimitiveRoot b (p ^ (k + 1)) → ‖b - 1‖ ≤ ‖a - 1‖ := fun {a b} s t => by
    obtain ⟨i, -, rfl⟩ := s.eq_pow_of_pow_eq_one t.pow_eq_one
    obtain ⟨r, e⟩ := sub_one_dvd_pow_sub_one (⟨a, (r2_n1 (NeZero.ne _) s.pow_eq_one).le⟩ : unitBallValuationSubring₂ p) i
    rw [show a ^ i - 1 = (a - 1) * r from congrArg Subtype.val e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) r.2
  rw [← Polynomial.eval_one_cyclotomic_prime_pow k, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots z, Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp.out, ← z.card_primitiveRoots, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun μ m => have s := isPrimitiveRoot_of_mem_primitiveRoots m; by simpa [norm_sub_rev _ μ] using (le s z).antisymm (le z s)
theorem tameStatement_holds : TM := by
  rintro p hp Y T v D x - na vc xL dx ζ a₀ b₀ t z sf auxiliaryFullCondition gd og - kt N ⟨⟨B₀, hN⟩, hL, nm⟩ nu xN n A k c pn hc
  classical
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have rk : ∀ σ : T.KK ≃ₐ[N] T.KK, (∀ a ∈ fx (Qb p) T.af ⊤, σ a = a) → σ ∈ i.range := fun σ h => by
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv h
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a).symm⟩
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm ?_ fun σ h => rk σ fun a m => ?_]
    · infer_instance
    · rintro _ ⟨q, rfl⟩
      exact AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
    rw [← hL] at m
    induction m using adjoin_induction with
    | mem a m => exact σ.commutes ⟨a, m⟩
    | algebraMap c => rw [← hb, show b σ = 1 from h]; rfl
    | add _ _ _ _ s t => rw [map_add, s, t]
    | inv _ _ s => rw [map_inv₀, s]
    | mul _ _ _ _ s t => rw [map_mul, s, t]
  have H := ((both_charts_of_good_reduction s0_holds p ⟨Y.Q, Y.g, a₀, b₀, Y.odd, Y.pro, sf⟩ T v D x auxiliaryFullCondition na vc xL dx ⊤ gd).2 x (.inl rfl)).1
  have di := fun y => fixed_by_inertia_or_reducesToRegularForm (Y := ⟨Y.Q, Y.g, a₀, b₀, Y.odd, Y.pro, sf⟩) (T := T) na vc s0_holds kummerNormalForm_holds y_A1 auxiliaryFullCondition xL dx ⊤ ⟨gd, og⟩ (y := y)
  have qv := (y_A5 p ⟨Y.Q, Y.g, a₀, b₀, Y.odd, Y.pro, sf⟩ T v D x auxiliaryFullCondition na vc xL dx ⟨gd, og⟩).1
  have n0 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  obtain ⟨lf, rs⟩ := abv_map_sub_self_lt_one_of_fixes_tame_roots H hL n0 xN Y.odd nu
  have ba := c4_k0 Y.odd
  have q1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have m0 : 0 < (p - 1) * n := Nat.mul_pos q1 (Nat.pos_of_ne_zero fun o => pn (o ▸ dvd_zero p))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) m0
  obtain ⟨χ, h1, -, g, -, h2⟩ := r2_char ba (Z := ⊤) ⟨inferInstance, fun U => ⟨0, by simp⟩⟩ (_root_.natCast_mem _ p) (n := 1) (d := (p - 1) * n) (by simpa using ba.2.2.2.2.1) (by simp)
    (hp.out.dvd_mul.not.2 (not_or.2 ⟨Nat.not_dvd_of_pos_of_lt q1 (Nat.sub_one_lt hp.out.ne_zero), pn⟩)) hδ
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have gz : (g ^ (p - 1)) (ζ 1) = ζ 1 := by
    have := z1.autToPow_spec (maxUnramified p) (g ^ (p - 1))
    rwa [map_pow, ZMod.units_pow_card_sub_one_eq_one, Units.val_one, ZMod.val_one, pow_one, eq_comm] at this
  replace h2 := h2.pow m0 rfl
  rw [← map_pow] at h2
  generalize g ^ (p - 1) = g at gz h2
  obtain ⟨τ₀, e₀⟩ := lf g
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift (abvValuationSubring v na) ((fx (Qb p) T.af ⊤).toSubfield.toIntermediateField fun a : N => NL a a.2) τ₀ fun a o l => (abvValuationSubring_valuation_lt_one_iff na _).2
    (rs τ₀ (fun c o => (e₀ c).trans (congrArg _ (g.commutes ⟨c, ba.2.2.1 c o⟩))) a o l)
  replace t1 : ∀ a, v a ≤ 1 → v (τ a - a) < 1 := fun a l => (abvValuationSubring_valuation_lt_one_iff na _).1 (t1 a l)
  have bt : b τ = MeasureValuedCocycles.rs _ g := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb τ c).trans ((t2 _ ((fx (Qb p) T.af ⊤).algebraMap_mem c)).trans (e₀ c)))
  have sm : ∀ (j : ℕ) y, τ (ζ 1 ^ j • y) = ζ 1 ^ j • τ y := fun j y => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hb, bt, map_pow, show MeasureValuedCocycles.rs _ g (ζ 1) = ζ 1 from gz]
  have ij : Function.Injective i := fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])
  choose α hα using fun q => this.conj_mem _ ⟨q, rfl⟩ τ
  have ev : ∀ q y, T.af (α q) (τ y) = τ (T.af q y) := fun q y => by simp [← hi, hα]
  have am : ∀ q r, α (q * r) = α q * α r := fun q r => ij (by simp [hα])
  have u1 : ∀ q, t (α q) = t q := fun q => ((t.eq_iff (x := α q) (y := q)).2 (kt.ge (τ.surjective.forall.2 fun y l => by
    have o : v y ≤ 1 := not_lt.1 fun o => by
      have := W.HasSameLeadingTerm₂.eq na (show v (τ y * (τ y⁻¹ - y⁻¹) - 1 - -1) < _ by
        rw [sub_neg_eq_add, sub_add_cancel, map_mul, v.map_neg, map_one]; exact mul_lt_one_of_nonneg_of_lt_one_right l (v.nonneg _) (t1 _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o.le)))
      rw [mul_sub, ← map_mul τ, mul_inv_cancel₀ (v.pos_iff.1 (one_pos.trans o)), map_one, sub_sub_cancel_left, v.map_neg, v.map_neg, map_one, map_mul, map_inv₀, mul_inv_eq_one₀ (one_pos.trans o).ne'] at this
      exact l.not_gt (this ▸ o)
    rw [← qv q, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left, ev]
    simpa using CurveTowers.T.K.absoluteValue_sub_lt_of_lt₂ na (t1 _ ((qv q y).trans_le o)) ((qv q _).trans_lt (t1 y o)))) :)
  have zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q q', i q' = τ ^ p * i q * (τ ^ p)⁻¹ → φ q' = φ q := fun φ o => by
    have pi : ∀ a b : Multiplicative (ZMod p), ζ 1 ^ a.toAdd.val = ζ 1 ^ b.toAdd.val → a = b := fun a b e => Multiplicative.toAdd.injective (ZMod.val_injective p (z1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e))
    obtain ⟨y, y0, hy⟩ := exists_ne_zero_resolvent_act_eq_smul T ⊤ (((AddChar.zmodChar p z1.pow_eq_one).toMonoidHom.comp φ).comp (Subgroup.subtype _)) (Subgroup.isOpen_mono (H₁ := φ.ker.comap (Subgroup.subtype _))
      (fun d m => (congrArg (AddChar.zmodChar p z1.pow_eq_one).toMonoidHom m).trans (map_one _)) (IsOpen.preimage continuous_subtype_val o))
    replace hy : ∀ d, T.af d y = ζ 1 ^ (φ d).toAdd.val • y := fun d => hy ⟨d, trivial⟩
    have yL : ∀ y, (∀ d, T.af d y = ζ 1 ^ (φ d).toAdd.val • y) → y ^ p ∈ fx (Qb p) T.af ⊤ := fun y h => (tower_mem_fixedField_top_iff T _).2 fun d => by rw [map_pow, h, smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]
    obtain ⟨y, y1, hy⟩ : ∃ y, v y = 1 ∧ ∀ d, T.af d y = ζ 1 ^ (φ d).toAdd.val • y := by
      obtain ⟨c, e⟩ := exists_abv_eq_norm_const gd.1 (yL y hy) (pow_ne_zero _ y0)
      obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
      rw [norm_pow, ← vc, map_pow, pow_left_inj₀ (v.nonneg _) (v.nonneg _) hp.out.ne_zero] at e
      exact ⟨y / algebraMap _ _ c, by rw [map_div₀, ← e, div_self (v.pos y0).ne'], fun d => by rw [map_div₀, T.lin.1, hy, smul_div_assoc]⟩
    replace y0 : y ≠ 0 := v.pos_iff.1 (y1 ▸ one_pos)
    have w0 := div_ne_zero ((map_ne_zero τ).2 y0) y0
    have wL : (τ y / y) ^ p ∈ fx (Qb p) T.af ⊤ := by rw [div_pow, ← map_pow]; exact div_mem (algEquiv_mem_and_abv_eq H hL n0 xN τ _ (yL y hy)).1 (yL y hy)
    have w1 : v ((τ y / y) ^ p - 1) < 1 := by rw [div_pow, ← map_pow, div_sub_one (pow_ne_zero _ y0), map_div₀, map_pow v, y1, one_pow, div_one]; exact t1 _ (by simp [y1])
    have u2 : ∀ d, t d = 1 → φ (α d) = φ d := fun d m => by
      have := (di _ w0 wL).resolve_right (fun o => o.1 (by
        rw [← logDeriv_pow_prime_eq (Y := ⟨Y.Q, Y.g, a₀, b₀, Y.odd, Y.pro, sf⟩) (T := T) w0, map_div₀, abv_eq_one_of_abv_sub_one_lt_one na w1, div_one]
        simpa [dx] using (gd.1.2.2.2.2 _ (sub_mem wL (one_mem _))).2.trans_lt (by simpa [dx] using w1))) (α d) trivial (kt.le ((u1 d).trans m))
      rw [map_div₀, ev, hy, hy, sm, Algebra.smul_def, Algebra.smul_def, mul_div_mul_comm, mul_eq_right₀ w0, div_eq_one_iff_eq ((map_ne_zero _).2 (pow_ne_zero _ (z1.ne_zero hp.out.ne_zero)))] at this
      exact (pi _ _ ((algebraMap _ T.KK).injective this)).symm
    have it : ∀ (j : ℕ) q, t (α^[j] q) = t q ∧ i (α^[j] q) = τ ^ j * i q * (τ ^ j)⁻¹ ∧ φ (α^[j] q) = φ q * (φ (α q) / φ q) ^ j := fun j q => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', u1, hα, ih.2.1, pow_succ' τ]
        refine ⟨ih.1, by group, ?_⟩
        rw [← mul_inv_cancel_left q (α^[j] q), am, map_mul, u2 (_ * _) (by simp [ih.1]), map_mul, ih.2.2, map_inv, inv_mul_cancel_left, pow_succ', ← mul_assoc, mul_div_cancel]
    intro q q' e
    rw [ij (e.trans (it p q).2.1.symm), (it p q).2.2, show (φ (α q) / φ q) ^ p = 1 from Multiplicative.toAdd.injective (by simp), mul_one]
  obtain ⟨γ, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => (τ ^ p) ^ p ^ k) atTop)
  have cH := (InfiniteGalois.fixingSubgroup_isClosed (maxUnramified p)).preimage bc
  let f := MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK
  let C := (maxUnramified p).fixingSubgroup.comap b ⊓ Subgroup.centralizer (i.range : Set _)
  have m : γ ∈ C := ⟨cH.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem (pow_mem (show τ ∈ (maxUnramified p).fixingSubgroup.comap b from fun c => bt ▸ g.commutes c) _) _),
    mem_centralizer_range_of_mapClusterPt_pow Y i (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t) ij this zc d⟩
  have zb : ∀ δ ∈ C, ∀ B' : Set T.KK, (∀ a ∈ B', δ a = a) → f δ ∈ InertialCentralizer T N B' := fun δ m B' h => by
    refine ⟨?_, (_root_.mem_fixingSubgroup_iff _).2 ?_⟩
    · rintro _ ⟨q, rfl⟩
      refine RingEquiv.ext fun a => ?_
      show T.af q (δ a) = δ (T.af q a)
      rw [← hi, ← hi]
      exact DFunLike.congr_fun (m.2 _ ⟨q, rfl⟩) a
    · rintro a ((o | o) | ⟨c, o, rfl⟩)
      · exact δ.commutes ⟨a, o⟩
      · exact h a o
      · exact (hb δ c).symm.trans (congrArg _ (m.1 ⟨c, ba.2.2.1 c o⟩))
  obtain ⟨ε, e1, e2⟩ := c4_lim p (C := C) (cH.inter (Set.isClosed_centralizer _)) m
  replace e2 := fun V u j => by simpa only [one_mul, inv_one, mul_one] using e2 1 V u j
  have pr : ∀ (σ σ' : T.KK ≃ₐ[N] T.KK) (j : ℕ) (ω : Qb p), σ ∈ (maxUnramified p).fixingSubgroup.comap b → IsPrimitiveRoot ω n → b σ δ = ω * δ → (σ'⁻¹ * σ ^ p ^ j) (algebraMap _ _ δ) = algebraMap _ _ δ → IsPrimitiveRoot (ω ^ p ^ j) n ∧ b σ' δ = ω ^ p ^ j * δ := fun σ σ' j ω s r u w => by
    refine ⟨r.pow_of_coprime _ ((hp.out.coprime_iff_not_dvd.2 pn).pow_left j), ((algebraMap _ T.KK).injective ((hb _ _).trans ((σ'.symm_apply_eq.1 w).symm.trans (hb _ _).symm))).trans ?_⟩
    rw [map_pow]
    induction p ^ j with
    | zero => simp
    | succ l ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, show b σ ω = ω from s ⟨ω, ba.2.2.1 ω (Te_of_pow_eq_one pn r.pow_eq_one)⟩, u, pow_succ, mul_assoc]
  have nb : {σ : T.KK ≃ₐ[N] T.KK | σ (algebraMap _ _ δ) = algebraMap _ _ δ} ∈ 𝓝 1 := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨{_}, fun _ h => h _ (Finset.mem_singleton_self _)⟩
  obtain ⟨j, w⟩ := (MapClusterPt.frequently d (p := fun g => γ⁻¹ * g ∈ {σ : T.KK ≃ₐ[N] T.KK | σ (algebraMap _ _ δ) = algebraMap _ _ δ}) ((continuous_const_mul γ⁻¹).continuousAt.preimage_mem_nhds (by simpa using nb))).exists
  rw [← pow_mul, ← pow_succ'] at w
  obtain ⟨r1, r2⟩ := pr τ γ _ _ (fun c => bt ▸ g.commutes c) (IsPrimitiveRoot.coe_units_iff.2 h2) (bt ▸ h1 g) w
  obtain ⟨j', -, w⟩ := e2 _ nb 0
  obtain ⟨r1, r2⟩ := pr γ ε _ _ m.1 r1 r2 w
  have c1 : ‖c ^ p ^ (A + k)‖ = ‖δ‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) m0.ne').1 (by
    rw [← norm_pow δ, hδ, norm_pow, ← pow_mul, show p ^ (A + k) * ((p - 1) * n) = n * p ^ A * (p ^ k * (p - 1)) by ring, pow_mul, hc, norm_primitiveRoot_sub_one_pow_eq_norm_prime (z _).1])
  have δ0 : δ ≠ 0 := ne_zero_pow m0.ne' (hδ ▸ Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨f (ε ^ p ^ (A + k)), map_pow f _ _ ▸ pow_mem (Subgroup.mem_sInf.2 ?_) _, _, _, (hb _ c).symm, r1, ?_⟩
  · rintro G ⟨-, nH, ⟨j, hj⟩, B', hB⟩
    obtain ⟨l, kj, hk⟩ := e2 {σ | ∀ a ∈ B', σ a = a} ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨B', fun _ h => h⟩) j
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le kj
    have m3 := hB (zb _ (mul_mem (inv_mem e1) (pow_mem m (p ^ (j + l)))) _ fun a o => o.elim False.elim (hk a))
    have m4 : f γ ^ p ^ j ∈ G := hj ▸ Subgroup.pow_index_mem (G.subgroupOf (InertialCentralizer T N ∅)) ⟨_, zb _ m _ fun _ => False.elim⟩
    rwa [map_mul, map_pow, pow_add, pow_mul, G.mul_mem_cancel_right (pow_mem m4 _), map_inv, inv_mem_iff] at m3
  have := norm_iterate_div_sub_inv_zpow_lt_one ba.2.2.1 ((maxUnramified p).fixingSubgroupEquiv ⟨_, e1.1⟩) (x := -1) (ne_zero_pow (pow_ne_zero _ hp.out.ne_zero) (norm_ne_zero_iff.1 (c1 ▸ norm_ne_zero_iff.2 δ0)))
    (r2_n1 (right_ne_zero_of_mul m0.ne') r1.pow_eq_one) r2 (by rw [norm_mul, c1, zpow_neg_one, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 δ0)])
  rwa [zpow_neg_one, inv_inv, ← map_pow, show ∀ u, (maxUnramified p).fixingSubgroupEquiv u c = u.1 c from fun _ => rfl, Subgroup.coe_pow, ← map_pow] at this
end ProPGrothendieck.CurveTowers.V
