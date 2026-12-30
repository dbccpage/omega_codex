import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂ valuation_map_eq_one_iff)
theorem eq_of_pow_eq_one_of_valuation_sub_lt_one₂ {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {N : ℕ} (n : v N = 1) {a b : k} (x : a ^ N = 1) (y : b ^ N = 1) (h : v (a - b) < 1) : a = b := by_contra fun o => by
  have N0 : N ≠ 0 := fun e => by simp [e] at n
  have u : ∀ {a : k}, a ^ N = 1 → v a = 1 := fun e => (pow_eq_one_iff_left N0).1 (by rw [← map_pow, e, map_one])
  have b0 : b ≠ 0 := fun e => by simpa [e] using u y
  refine n.not_lt (lt_of_eq_of_lt (congrArg v (show _ = ∑ i ∈ Finset.range N, (1 - (a / b) ^ i) by rw [Finset.sum_sub_distrib, geom_sum_eq (mt (div_eq_one_iff_eq b0).1 o), div_pow, x, y]; simp)) (v.map_sum_lt one_ne_zero fun i _ => ?_))
  rw [← mul_neg_geom_sum, map_mul, one_sub_div b0, map_div₀, u y, div_one, v.map_sub_swap]
  exact mul_lt_one_of_lt_of_le h (v.map_sum_le fun j _ => by simp [u x, u y])
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem co_c {W : ValuationSubring F} (w : IsSpecialFibrePoint₂ p v W) {c : Qb p} (h : ‖c‖ = 1) : W.valuation (algebraMap _ F c) = 1 := (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).2 ⟨by simp [← norm_pos_iff, h], w.2.2.1 c h.le, map_inv₀ (algebraMap (Qb p) F) c ▸ w.2.2.1 _ (by simp [h])⟩
theorem co_n {W : ValuationSubring F} (w : IsSpecialFibrePoint₂ p v W) {n : ℕ} (h : p.Coprime n) : W.valuation n = 1 := by
  simpa using co_c w (c := n) (by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h])
theorem exists_unit_const_avoiding_points {ι : Type} [Fintype ι] {Z : ι → ValuationSubring F} (w : ∀ i, IsSpecialFibrePoint₂ p v (Z i)) (x : F) : ∃ c : Qb p, ∀ i, (Z i).valuation (algebraMap _ F c) = 1 ∧ 1 ≤ (Z i).valuation (x - algebraMap _ F c) := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p * Fintype.card ι + 1)
  have z1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero _)).1 (by rw [← norm_pow, z.1, norm_one])
  by_contra! h
  choose f k using fun j : Fin (p * Fintype.card ι + 1) => h (ζ ^ j.1)
  obtain ⟨a, b, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.1.pos))
  have u : ∀ j : ℕ, algebraMap _ F (ζ ^ j) ^ (p * Fintype.card ι + 1) = 1 := fun j => by rw [← map_pow, pow_right_comm, z.1, one_pow, map_one]
  exact n (Fin.ext (z.pow_inj a.2 b.2 ((algebraMap _ F).injective (eq_of_pow_eq_one_of_valuation_sub_lt_one₂ _ (co_n (w (f b)) (by simp)) (u _) (u _) (sub_sub_sub_cancel_left _ _ x ▸
    (Z (f b)).valuation.map_sub_lt (k b (co_c (w _) (by simp [z1]))) (e ▸ k a (co_c (w _) (by simp [z1]))))))))
end
set_option maxHeartbeats 400000 in
theorem clusters_of_cuspidalFrameLemma (bf : CuspidalFrameLemma) (b0 : A.P.B0) (ds : A.P.OrdinaryDiscs) : CLo := by
  classical
  intro p hp Y T v D x hF na vc hx hD ζ γ r S V z mk t re tk ⟨W, A₀⟩ s τ dk sz s0 ⟨_, _, ⟨_, _, _, y₀, ξ, _, _, _, _, l0, v0, κ, h, _, h1, h2⟩, x', ⟨_, x1, x2⟩, x3, _⟩ U E y m iU eu km mL lm
  obtain ⟨iso, -, gd, st⟩ := bf p Y T v D x hF na vc hx hD ζ γ r S V z mk
  obtain ⟨w, us, -⟩ : IsSpecialFibrePoint₂ p v W ∧ IsParameterAt _ W s ∧ _ := dk
  have g := gd U.toOpenSubgroup iU
  have g0 := mk.2.2.2.1
  have le := tower_fixedField_top_le T U.toSubgroup
  have nl := fun q a => af_mem_fx_of_normal (T := T) U.isNormal' q (a := a)
  have dl : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, D a ∈ fx (Qb p) T.af U.toSubgroup ∧ v (D a) ≤ v a := fun a m => by simpa [hD] using g.1.2.2.2.2 a m
  have cg : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, ∀ b ∈ fx (Qb p) T.af U.toSubgroup, v (a - b) < 1 → v (D a) = 1 → v (D b) = 1 := fun a m b n l e =>
    (abv_eq_of_abv_sub_lt₂ na (by rw [e, v.map_sub, ← map_sub]; exact (dl _ (sub_mem m n)).2.trans_lt l)).trans e
  have d1 := cg _ (le x1) _ (le us.1) (by simpa using x2) x3
  have d0 : D s ≠ 0 := fun o => by simp [o] at d1
  have m1 : W.valuation (m / D s) = 1 := by
    rw [show nb S ⊤ = 1 from Nat.card_eq_one_iff_unique.2 ⟨⟨Quotient.ind₂ fun a b => (CompatibilityTheory.DoubleCoset.eq ⊤ (S.c 0).toMonoidHom.range a b).2 ⟨b * a⁻¹, trivial, 1, one_mem _, by simp⟩⟩, ⟨⟦1⟧⟩⟩] at h2
    simp only [pow_zero, pow_one, Finset.card_empty, Nat.cast_one, Nat.cast_zero, sub_self, zpow_zero, mul_one, Algebra.smul_def] at h2 v0
    have hh := W.valuation.map_eq_of_sub_lt (y := h) (h1.trans_eq (map_one _).symm)
    have e : v (algebraMap _ _ κ * (h * D s)) = ‖κ‖ := by simp [vc, d1, abv_eq_one_of_valuation_eq_one w (hh.trans (map_one _))]
    have k1 := e.symm.trans ((abv_eq_of_abv_sub_lt₂ na (h2.trans_eq e.symm)).symm.trans v0)
    obtain ⟨n, a, b⟩ := (lm.2.and l0.2).exists
    obtain ⟨u, o⟩ := CurveTowers.U.exists_km_of_continuous_openSubgroup (T := T) z ⊤ τ lm.1 n
    have q : W.valuation (algebraMap _ _ κ * h) = 1 := by rw [map_mul, co_c w k1, hh, map_one, mul_one]
    refine (W.valuation.map_eq_of_sub_lt (q ▸ valuation_lt_one_of_absValue_lt_one w ?_)).trans q
    rw [div_sub' d0, map_div₀, d1, div_one, mul_comm, mul_assoc]
    exact st_tr na (st_tr na (v.map_sub .. ▸ a u o) (v0 ▸ b u o)) (k1 ▸ h2)
  refine ⟨m1, ?_⟩
  obtain ⟨e1, e2⟩ := ds p Y T v D x hF na vc hx hD _ g
  obtain ⟨A, ⟨u, uA⟩, φ, eA, uu, -, f, -⟩ := e2 W w
  replace f : ∀ a ∈ ModelLocalRing (fx (Qb p) T.af U.toSubgroup) x W, ∃ b ∈ W, b * D u = D a := fun a o => (f ⟨a, eA.ge o⟩).2.2.2.elim fun b q => ⟨b, mem_valuationSubring_of_mem_Lr w (eA.le b.2), q.1⟩
  have u1 : v (D u) = 1 := ((dl u uu.1).2.trans (w.1 _ (mem_valuationSubring_of_mem_Lr w (eA.le uA)))).antisymm (by
    obtain ⟨b, o, l⟩ := g.2.2 W w s (le us.1) ((W.valuation_le_one_iff _).1 us.2.1.le)
    obtain ⟨c, q, e⟩ := f b o
    rw [← cg _ (le us.1) b (mem_field_of_mem_Lr o) l d1, ← e, map_mul]; exact mul_le_of_le_one_left (v.nonneg _) (w.1 c q))
  have u0 : u ≠ 0 := fun o => by simp [o] at u1
  have un : IsParameterAt (fx (Qb p) T.af U.toSubgroup) W s := by
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have := Fintype.ofFinite (Y.Q ⧸ U.toSubgroup)
    obtain ⟨Z, z⟩ : ∃ Z : Y.Q → ValuationSubring T.KK, ∀ q a, T.af q a ∈ W ↔ a ∈ Z q := ⟨fun q => W.comap (T.af q).toRingHom, fun _ _ => .rfl⟩
    have w' : ∀ o, IsSpecialFibrePoint₂ p v (Z o) := fun o => ⟨fun a m => iso o a ▸ w.1 _ ((z o a).2 m), fun a l => (z o a).1 (w.2.1 _ ((iso o a).trans_lt l)), fun c l => (z o _).1 ((T.lin.1 o c).symm ▸ w.2.2.1 c l),
      ((T.af o).surjective.exists.1 w.2.2.2).imp fun a b => ⟨iso o a ▸ b.1, mt (z o a).2 b.2⟩⟩
    have ic : ∀ q ∉ U.toSubgroup, ∃ a ∈ fx (Qb p) T.af U.toSubgroup, a ∈ W ∧ T.af q a ∉ W := fun q n => by_contra fun o => by
      push Not at o
      have it : ∀ (k : ℕ), ∀ a ∈ fx (Qb p) T.af U.toSubgroup, T.af q a ∈ W → T.af (q ^ (k + 1)) a ∈ W := fun k a b c => k.rec (by simpa) fun k i => by rw [pow_succ', gal_mul]; exact o _ (nl _ _ b) i
      obtain ⟨c, cU, j⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T U.toOpenSubgroup W (Z q) fun a b => ⟨fun c => (z q a).1 (o a b c), fun c => (tower_mem_fixedField_iff T _ _).1 b _ (U.toSubgroup.pow_index_mem q) ▸
        Nat.succ_pred_eq_of_ne_zero U.toSubgroup.index_ne_zero_of_finite ▸ it _ a b ((z q a).2 c)⟩
      exact n ((mul_mem_cancel_right cU).1 (iU (st W (q * c) w fun a => by rw [gal_mul, z, j])))
    let R : Option (Y.Q ⧸ U.toSubgroup) → ValuationSubring T.KK := fun o => o.elim W fun q => Z q.out
    have av : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, W.valuation a < 1 → ∃ b ∈ fx (Qb p) T.af U.toSubgroup, W.valuation b = W.valuation a ∧ ∀ q : Y.Q ⧸ U.toSubgroup, (Z q.out).valuation (1 - b) ≤ 1 ∧ (1 < (Z q.out).valuation a → (Z q.out).valuation (1 - b) < 1) := fun a o l => by
      obtain ⟨c, k⟩ := exists_unit_const_avoiding_points (Z := R) (fun o => by cases o; exacts [w, w' _]) a
      have n : a - algebraMap _ _ c ≠ 0 := fun e => by simpa [e] using (k none).2
      refine ⟨_, div_mem o (sub_mem o (IntermediateField.algebraMap_mem _ c)), by rw [map_div₀, W.valuation.map_sub_eq_of_lt_right (l.trans_eq (k none).1.symm), show W.valuation _ = 1 from (k none).1, div_one], fun q => ?_⟩
      rw [one_sub_div n, sub_sub_cancel_left, map_div₀, Valuation.map_neg, show (Z q.out).valuation _ = 1 from (k (some q)).1, one_div]
      exact ⟨inv_le_one_of_one_le₀ (k (some q)).2, fun l => inv_lt_one_of_one_lt₀ (l.trans_eq (Valuation.map_sub_eq_of_lt_left _ ((k (some q)).1.trans_lt l)).symm)⟩
    have : ∀ q : Y.Q ⧸ U.toSubgroup, ∃ a ∈ fx (Qb p) T.af U.toSubgroup, W.valuation a < 1 ∧ (q ≠ 1 → 1 < (Z q.out).valuation a) := fun q => (em (q = 1)).elim (fun o => ⟨0, zero_mem _, by simp, (· o |>.elim)⟩) fun o => by
      have n : q.out ∉ U.toSubgroup := fun i => o (q.out_eq.symm.trans ((QuotientGroup.eq_one_iff _).2 i))
      obtain ⟨a, a1, a2, a3⟩ := ic _ n
      obtain ⟨b, b1, b2, b3⟩ := ic _ (mt inv_mem_iff.1 n)
      have b4 := (Z q.out).valuation_le_one_iff _ |>.2 ((z _ (T.af q.out⁻¹ b)).1 (by rwa [← gal_mul, mul_inv_cancel, map_one]))
      rw [z] at a3
      rw [← ValuationSubring.valuation_le_one_iff] at a2 a3 b3
      refine ⟨_, div_mem a1 (nl q.out⁻¹ _ b1), ?_, fun _ => ?_⟩ <;> rw [map_div₀]
      exacts [(div_lt_one₀ (zero_lt_one.trans (not_le.1 b3))).2 (a2.trans_lt (not_le.1 b3)), (one_lt_div₀ ((Valuation.pos_iff _).2 fun e => b3 (by rw [e]; simp))).2 (b4.trans_lt (not_le.1 a3))]
    choose a a1 a2 a3 using this
    choose b b1 b2 b3 using fun q => av _ (a1 q) (a2 q)
    obtain ⟨c, c1, c2, c3⟩ := av u uu.1 uu.2.1
    obtain ⟨e, eL, e1, e2⟩ : ∃ e ∈ fx (Qb p) T.af U.toSubgroup, W.valuation (1 - e) < 1 ∧ ∀ q : Y.Q ⧸ U.toSubgroup, q ≠ 1 → (Z q.out).valuation e < 1 := ⟨∏ q, (1 - b q), prod_mem fun q _ => sub_mem (one_mem _) (b1 q),
      Finset.prod_induction _ (fun i => W.valuation (1 - i) < 1) (fun i j k l => by
        rw [show 1 - i * j = (1 - i) + (1 - j) - (1 - i) * (1 - j) by ring]
        exact W.valuation.map_sub_lt (W.valuation.map_add_lt k l) ((map_mul ..).trans_lt (CompatibilityTheory.mul_lt_one_of_lt_of_le k l.le))) (by simp) fun q _ => by simpa [b2] using a2 q, fun q n => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
      exact CompatibilityTheory.mul_lt_one_of_lt_of_le ((b3 q q).2 (a3 q n)) (Finset.prod_le_one' fun i _ => (b3 i q).1)⟩
    have iL := add_mem (mul_mem c1 eL) (pow_mem (sub_mem (one_mem _) eL) 2)
    have ev := W.valuation.map_one_sub_of_lt e1
    rw [sub_sub_cancel] at ev
    have N : W.valuation (∏ q : Y.Q ⧸ U.toSubgroup, T.af q.out (c * e + (1 - e) ^ 2)) = W.valuation u := by
      rw [map_prod, Finset.prod_eq_single 1 (fun q _ n => (valuation_map_eq_one_iff (e := (T.af q.out).toRingHom) (z _) _).2 (by
        rw [show c * e + (1 - e) ^ 2 = 1 - e * (1 - c + (1 - e)) by ring]
        exact Valuation.map_one_sub_of_lt _ ((map_mul ..).trans_lt (CompatibilityTheory.mul_lt_one_of_lt_of_le (e2 q n) (Valuation.map_add_le _ (c3 q).1 (Valuation.map_one_sub_of_lt _ (e2 q n)).le))))) (by simp),
        (tower_mem_fixedField_iff T _ _).1 iL _ ((QuotientGroup.eq_one_iff _).1 (Quotient.out_eq _)), Valuation.map_add_eq_of_lt_left] <;> rw [map_mul, ev, mul_one, c2]
      rw [sq, map_mul]
      exact (mul_le_mul_left (uu.2.2 _ (sub_mem (one_mem _) eL) e1) _).trans_lt (mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 u0) e1)
    refine ⟨le us.1, us.2.1, fun a o l => (uu.2.2 a o l).trans (N ▸ us.2.2 _ ((tower_mem_fixedField_top_iff T _).2 fun d => ?_) (N.trans_lt uu.2.1))⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm d) fun q : Y.Q ⧸ U.toSubgroup => T.af q.out _]
    refine Finset.prod_congr rfl fun q _ => ?_
    obtain ⟨k, o⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup (d * q.out)
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, o, gal_mul, gal_mul, (tower_mem_fixedField_iff T _ _).1 iL _ k.2]
  have su := a1_par w g hD un uu u0 u1 f
  have dw : ∀ a ∈ fx (Qb p) T.af U.toSubgroup, a ∈ W → D a / D s ∈ W := fun a o i => by
    obtain ⟨b, j, l⟩ := g.2.2 W w a o i
    obtain ⟨c, q, e⟩ := f b j
    rw [show D a / D s = D (a - b) / D s + c * (D s / D u)⁻¹ by rw [map_sub, ← e, inv_div]; ring]
    exact add_mem (w.2.1 _ (by rw [map_div₀, d1, div_one]; exact (dl _ (sub_mem o (mem_field_of_mem_Lr j))).2.trans_lt l)) (mul_mem q ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ ..).1 su).2.2)
  have yL := (kummerRoot_pow_mem_and_fixed_by_ker z km).1
  rw [pow_one] at yL
  have cv := mk.2.2.2.2.2.1.1 0
  obtain ⟨W', w', s'⟩ := e1 _ cv.1
  obtain ⟨o, -, j⟩ := exists_conj_valuationSubring_of_eq_on_fixedField T ⊤ W W' fun a b => ⟨mem_of_place_in_unique_disc na vc g0 w w' ((sz _).1 s0) (specializes_of_le_field le s') b, mem_of_place_in_unique_disc na vc g0 w' w (specializes_of_le_field le s') ((sz _).1 s0) b⟩
  have s2 := specializes_of_map (V := (V 0).comap (T.af o).toRingHom) _ (T.lin.1 o) (fun _ => .rfl) (fun a m => ⟨map_mem_localRing_of_mem _ (T.lin.1 o) j (nl o) ((tower_mem_fixedField_top_iff T x).1 hx o) m, (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af o).toRingHom) j a).2⟩) s'
  have cU : cu S 0 o⁻¹ ∈ U.toSubgroup := iU (tk.le (re.2.2.1 0 _))
  have kv : Kv (T.af (cu S 0 o⁻¹)) ((V 0).comap (T.af o).toRingHom) := fun a => show T.af o _ ∈ V 0 ↔ T.af o a ∈ V 0 by
    rw [← gal_mul, cu, inv_inv, mul_assoc, mul_inv_cancel_left, gal_mul]; exact (cv.2 _).2 ⟨_, rfl⟩ _
  have ny : T.af (cu S 0 o⁻¹) y ≠ y := fun e => PadicInt.prime_p.not_unit (isUnit_of_dvd_unit (by simpa using prime_pow_dvd_sub_of_kummerRoot_action z km ⟨_, cU⟩ zero_le_one (by simpa using e)) (eu _ ⟨_, cU⟩ rfl))
  have ne : ∀ d, T.af d y ≠ y → d ≠ 1 := fun d n e => n (by rw [e, map_one]; rfl)
  have b := b0 p Y T v D x hF na vc hx hD _ g y W _ s _ cU yL w un s2 kv ny fun V' q => or_iff_not_imp_right.2 fun h => by
    push Not at h
    obtain ⟨c, -, c1, c2⟩ := h
    exact oneBranchPlaceInDisc_of_Gd na vc (CurveTowers.W.oneBranchPlaceInDisc_of_hasFormWithZeros mk) hx iso _ U.isNormal' g (fun W d a b => iU (st W d a b)) W _ V' _ c w s2 q (ne _ ny) kv (ne c c2) c1
  have m0 : m ≠ 0 := fun o => by simp [o] at m1
  suffices ∀ n < p, (fun a => D a / m)^[n] (p * D y / y / m) ∈ fx (Qb p) T.af U.toSubgroup ∧ W.valuation ((fun a => D a / m)^[n] (p * D y / y / m) * s ^ (n + 1)) = 1 from fun n l => (this n l).2
  intro n l
  induction n with
  | zero => exact ⟨div_mem (logDeriv_pow_prime (D := D) km.1 ▸ div_mem (dl _ yL).1 yL) (le mL), by rw [← mul_one (W.valuation _), ← m1, ← map_mul, m1, ← b]; congr 1; simp; field_simp⟩
  | succ n ih =>
    obtain ⟨i, k⟩ := ih (n.lt_succ_self.trans l)
    rw [Function.iterate_succ_apply']
    generalize (fun a => D a / m)^[n] _ = a at i k
    have q : W.valuation ((n + 1 : ℕ) * (a * s ^ (n + 1))) = 1 := by rw [map_mul, k, co_n w (Nat.coprime_of_lt_prime n.succ_ne_zero l hp.1), mul_one]
    refine ⟨div_mem (dl a i).1 (le mL), ?_⟩
    rw [show D a / m * s ^ (n + 1 + 1) = (s * (D (a * s ^ (n + 1)) / D s) - (n + 1 : ℕ) * (a * s ^ (n + 1))) / (m / D s) by simp [D.leibniz_pow]; field_simp; ring, map_div₀, m1, div_one, Valuation.map_sub_eq_of_lt_right, q]
    exact q ▸ valuation_mul_lt_one_of_lt_one_of_mem us.2.1 (dw _ (mul_mem i (pow_mem (le us.1) _)) ((W.valuation_le_one_iff _).1 k.le))
end ProPGrothendieck.CurveTowers.W
