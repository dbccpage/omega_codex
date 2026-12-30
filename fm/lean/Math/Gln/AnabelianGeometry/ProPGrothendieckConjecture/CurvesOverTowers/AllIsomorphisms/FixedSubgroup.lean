import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.RankBound.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Transport

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
open scoped Topology Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} (p2 : p ≠ 2)
include p2
theorem gr_fix {M : Type} [AddCommGroup M] {h : X.Au → M} (H : A.IsHomExtendedByZero (pure 0) h) : ∀ᶠ g in nearIdentityFilter X, cj M g h = h := by
  obtain ⟨B, o, mB⟩ := exists_op_mem_iff_hom_eq_zero H
  obtain ⟨D, -, rfl⟩ := exists_level_group_eq_of_op p2 o
  obtain ⟨S, f, e, -⟩ := D.lv
  have : Finite (A.J ⧸ D.J.subgroupOf A.J) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_Op p2 o)
  filter_upwards [eventually_nearIdentityFilter_mem_fixing f, eventually_nearIdentityFilter_mem_fixing (Set.finite_iUnion fun q : A.J ⧸ D.J.subgroupOf A.J => f.image q.out.1), show ∀ᶠ g in nearIdentityFilter X, A.NormalisesGroupAndCusps g from Nr_Nm p2 A, show ∀ᶠ g in nearIdentityFilter X, D.NormalisesGroupAndCusps g from Nr_Nm p2 D] with g a b c d
  refine funext fun s => (em (s ∈ A.J)).elim (fun m => ?_) fun m => (H.2.1 _ (mt (classModule_conj_mem_J_iff c).1 m)).trans (H.2.1 s m).symm
  obtain ⟨q, k⟩ : ∃ q : A.J ⧸ D.J.subgroupOf A.J, q.out.1⁻¹ * s ∈ D.J := ⟨(⟨s, m⟩ : A.J), (QuotientGroup.eq (s := D.J.subgroupOf A.J) (b := ⟨s, m⟩)).1 (Quotient.out_eq _)⟩
  have z : ∀ u ∈ D.J, h (q.out.1 * u) = h q.out.1 := fun u k => by rw [H.1 _ q.out.2 _ (o.1 k), ((mB u).1 k).2, add_zero]
  have r : q.out.1⁻¹ * (g⁻¹ * q.out.1 * g) ∈ D.J := e.ge (mem_Fx_iff_forall_apply_eq.2 fun x u => u.elim (fun u => by
    simp only [AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 a x u, mem_Fx_iff_forall_apply_eq.1 (inv_mem b) _ (Set.mem_iUnion.2 ⟨q, x, u, rfl⟩)]; exact q.out.1.symm_apply_apply x) (mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 (mul_mem (inv_mem q.out.2) ((classModule_conj_mem_J_iff c).2 q.out.2))) x))
  have := (z _ (mul_mem r ((classModule_conj_mem_J_iff d).2 k))).trans (z _ k).symm
  simpa [conjAction_apply_eq, mul_assoc] using this
theorem gr_core (zw : FixedClassesHaveNoForm) (iv : PointsGiveOneSection) (uf : FrobeniusOnFaithfulPart) (fd : FrobeniusPowersDense₂) (vs : VerticesSplit) {e : X.Au → ℤ_[p]} (he : A.IsPadicClass p e) (ne : ∀ᶠ g in nearIdentityFilter X, cj ℤ_[p] g e = e) (hy : A.IsHyperbolic₂) (c4 : A.C = ∅ ∨ A.C4) (se : e.Surjective) {V : X.ValuationRings} (pl : IsPlaceTrivialOnConstants ℚ_[p] V) :
    ∃ U₀ S, A.IsCoveringWithSameCusps U₀ ∧ S.Finite ∧ ∀ n : ℕ, ∃ U : CurveWithCusps X, A.IsCoveringWithSameCusps U ∧ (∀ s, s ∈ U.J ↔ s ∈ U₀.J ∧ (p : ℤ_[p]) ^ n ∣ e s) ∧ n ≤ {h : X.Au → ZMod 2 | U.IsHomExtendedByZero (pure 0) h ∧ ∀ g ∈ X.PointwiseFixingSubgroup S, g • V = V → cj (ZMod 2) g h = h}.encard := by
  have ze := zw p X p2 A e he ne
  have sj : ∀ {e : X.Au → ℤ_[p]}, A.IsPadicClass p e → e.Surjective → ∃ s ∈ A.J, e s = 1 := fun he se => (se 1).imp fun s o => ⟨by_contra fun n => one_ne_zero (o.symm.trans (he.2.1 s n)), o⟩
  obtain ⟨s₀, j₀, e₀⟩ := sj he se
  obtain ⟨r, c, a, d, r0, ev, ha, sa, a₀, zf⟩ : ∃ (r c : ℕ) (a : _) (d : Fin r → _), r ≠ 0 ∧ A.RankCuspCondition r c ∧ A.IsPadicClass p a ∧ a.Surjective ∧ a s₀ = 0 ∧ IsZeroFamilyOffCusps A a d := by
    obtain ⟨r, c, r0, ev⟩ := (ev_holds p X p2 A).1 hy
    obtain ⟨k, β, -, hβ⟩ := (smallTowerSecondLemma_holds p X p2 A).1
    obtain ⟨F, F0, hF⟩ := goodClassesGenericAtPoint_holds p X p2 A r c k β hy c4 ev hβ
    obtain ⟨α, o⟩ := (k2_dn F0 0).exists
    obtain ⟨d, zf⟩ := hF α o
    generalize ∑ i, α i • β i = a at zf
    obtain ⟨l1, l2⟩ := localExpansionLemma_holds p X p2 A (a + -a s₀ • e) r d A (fun i => ⟨⟨fun η z => by
      obtain ⟨c, φ, lo⟩ := (zf i).1.2.2.2.2.2 e he
      obtain ⟨rfl, rfl⟩ := ze.2 _ _ _ _ _ _ lo
      have o := (zf i).1.1 η z
      exact ⟨o.1, o.2.1, by simpa only [mul_zero, smul_zero, add_zero] using l2_add p2 o.2.2.1 lo (-a s₀), o.2.2.2⟩, (zf i).1.2⟩, (zf i).2⟩) (curveWithCusps_le_self A)
    obtain ⟨j, a', h1, h2, h3⟩ := l1 r0
    obtain ⟨d', z, -⟩ := l2 j a' h1 h3
    exact ⟨_, c, a', d', by simpa using r0, (ev_holds p X p2 A).2 r c A ev (curveWithCusps_le_self A), h1, h2, by simpa [j₀, e₀, hp.out.ne_zero] using congrFun h3 s₀, z⟩
  obtain ⟨s₁, j₁, a₁⟩ := sj ha sa
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p p2 2).1
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i => ((IsAlgClosed.exists_pow_nat_eq (ser (th (th (d i).φ)) (d i).z) two_pos).elim fun w o => (VX_holds p X p2 A 2 η a 0 (d i) p2.symm zη ((zf i).1.1 η zη) w o).elim fun _ q =>
    (q 0).mono fun m u χ k => (u χ k).imp fun v (o : _ ∧ _ ∧ _) => And.intro o.1 o.2.1 :)).exists
  obtain ⟨γ, hγ⟩ := exists_ringHom_prod_zmod_chineseRemainder (l := 2) p2.symm 0 (m + 1) (2 ^ 0 * p ^ m * p) (by rw [pow_succ, mul_assoc])
  obtain ⟨χ, eχ⟩ : ∃ χ : X.Au → _, χ = fun s => γ (a s, (0 : X.Au → ℤ_[2]) s) := ⟨_, rfl⟩
  have hχ : A.IsHomExtendedByZero (pure 0) χ := eχ ▸ Hm_pair_congruence_class ha (l2_h0 (pure_le_nhds 0)) γ hγ
  choose v vx vp using fun i => hm i χ fun s _ t => by rw [← hγ, ← map_intCast γ t, eχ]; rfl
  have χ0 : ∀ i : ℕ, χ (s₀ ^ i) = 0 := fun i => by rw [Hm_map_pow hχ j₀, eχ]; simp only [a₀]; exact smul_eq_zero_of_right _ γ.map_zero
  have χ1 : χ s₁ = 1 := eχ ▸ ((hγ _ _ 1 1).2 ⟨by simp [a₁], by simp⟩).trans γ.map_one
  have eδ : ∀ i : ℕ, e (s₀ ^ i) = i := fun i => by rw [Hm_map_pow he j₀, e₀, nsmul_one]
  obtain ⟨B, oB, mB⟩ := exists_op_mem_iff_hom_eq_zero hχ
  obtain ⟨U₀, l₀, rfl⟩ := exists_level_group_eq_of_op p2 oB
  obtain ⟨O, hO⟩ := fd p p2
  have pv := fun i => (vx i).2.2.1.2.1.1.1
  obtain ⟨S, fS, hS⟩ := ((ne.and ((gr_fix p2 hχ).and (show ∀ᶠ g in nearIdentityFilter X, A.NormalisesGroupAndCusps g from Nr_Nm p2 A))).and (show ∀ᶠ g in nearIdentityFilter X, _ from Nr_res_mem_of_closed_relIndex_ne_zero O.isClosed (D := ⊤) (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite) X)).and
    (eventually_all.2 fun i => (eventually_nearIdentityFilter_mem_fixing (Set.toFinite {(v i).t, (v i).y, X.c (v i).ρ})).and ((show ∀ᶠ g in nearIdentityFilter X, _ from Nr_exists_mul_smul_place_eq p2 U₀ (pv i)).and (show ∀ᶠ g in nearIdentityFilter X, _ from iv p X p2 A e he ne V _ pl (pv i))))
  refine ⟨U₀, S, l₀, fS, fun n => ?_⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hε := hom_comp_of_toZModPow_eq_zero he (toZModPow n).toAddMonoidHom fun _ => id
  obtain ⟨B, oA, mA⟩ := exists_op_mem_iff_hom_eq_zero hε
  obtain ⟨A₁, l₁, rfl⟩ := exists_level_group_eq_of_op p2 oA
  replace mA : ∀ s, s ∈ A₁.J ↔ s ∈ A.J ∧ (p : ℤ_[p]) ^ n ∣ e s := fun s => (mA s).trans (and_congr_right' pow_dvd_iff_toZModPow_eq_zero₂.symm)
  obtain ⟨U, lU, eU⟩ := exists_level_group_eq_of_op p2 (op_inf_group_of_le l₁ oB)
  have mU : ∀ s, s ∈ U.J ↔ s ∈ U₀.J ∧ s ∈ A₁.J := fun s => eU ▸ .rfl
  refine ⟨U, ⟨((Op_iff_of_Le l₁ _).1 lU.1).1, lU.2.trans l₁.2⟩, fun s => by rw [mU, mA]; exact and_congr_right fun o => and_iff_right (oB.1 o), ?_⟩
  have up : ∀ s ∈ A.J, ∃ u ∈ A₁.J, χ u = χ s := fun s j => ⟨s * s₀ ^ (-toZModPow n (e s)).val, (mA _).2 ⟨mul_mem j (pow_mem j₀ _), by rw [pow_dvd_iff_toZModPow_eq_zero₂, he.1 _ j _ (pow_mem j₀ _), eδ]; simp⟩, by rw [hχ.1 _ j _ (pow_mem j₀ _), χ0, add_zero]⟩
  choose b hb using fun i => vs p X p2 A e a (d i) _ χ (v i) n A₁ ze (zf i).1 hχ (vx i) (vp i) l₁ mA ((vx i).2.2.2.2.1.elim fun s o => (up s o.1).elim fun u q => ⟨u, q.1, by rw [q.2]; exact o.2⟩)
  replace hb := fun i (k : ℕ) => hb i _ (pow_mem j₀ k) (χ0 k)
  have ix : A₁.J.relIndex A.J = p ^ n := by
    let f : A.J →* Multiplicative (ZMod (p ^ n)) := .mk' (fun s => .ofAdd (toZModPow n (e s))) fun s t => hε.1 _ s.2 _ t.2
    rw [Subgroup.relIndex, show A₁.J.subgroupOf A.J = f.ker from Subgroup.ext fun s => (mA s).trans ((and_iff_right s.2).trans pow_dvd_iff_toZModPow_eq_zero₂), Subgroup.index_ker,
      MonoidHom.range_eq_top.2 fun z => ⟨⟨_, pow_mem j₀ z.toAdd.val⟩, show Multiplicative.ofAdd (toZModPow n (e _)) = z by simp [eδ]⟩]; simp
  obtain ⟨o, jo, o1⟩ := up s₁ j₁
  have id := fun s (m : s ∈ A₁.J) => Set.indicator_of_mem m χ
  have ad : ∀ {M : Type} [AddCommGroup M] {F} {l : X.Au → M}, A.IsHomExtendedByZero F l → ∀ s ∈ A.J, ∀ t ∈ A.J, ∀ u ∈ A.J, l (s * t * u⁻¹) = l s + l t - l u := fun H s a t b u c => by
    rw [eq_sub_iff_add_eq, ← H.1 _ (mul_mem (mul_mem a b) (inv_mem c)) _ c, inv_mul_cancel_right, H.1 _ a _ b]
  have po : Odd p := hp.out.odd_of_ne_two p2
  obtain ⟨u1, u2⟩ := uf p X p2 A₁ U 2 (2 ^ 0 * p ^ m) _ o (r * p ^ n) (fun x => ⟨_, _, _, s₀ ^ (finProdFinEquiv.symm x).2.1 • (v (finProdFinEquiv.symm x).1).V, _⟩) Nat.prime_two
    (by rw [pow_zero, one_mul, ← pow_succ]; exact po.pow.not_two_dvd_nat) (hom_indicator_of_le hχ l₁) lU (fun s => by rw [mU, and_comm, mB]; exact and_congr_right fun q => by rw [id s q, and_iff_right (oA.1 q)]) jo ((id o jo).trans (o1.trans χ1))
    (fun x => ⟨(hb _ _).1, fun y s q W w w' => finProdFinEquiv.symm.injective (by
      generalize finProdFinEquiv.symm x = x at w ⊢; generalize finProdFinEquiv.symm y = y at w' ⊢
      obtain ⟨i, k⟩ := x; obtain ⟨i', k'⟩ := y
      obtain ⟨W, w₀, rfl⟩ := (hb i k).2.1.le w
      replace w' := Set.mem_smul_set_iff_inv_smul_mem.1 ((hb i' k').2.1.le w')
      simp only [smul_smul] at w'
      have jj := mul_mem (inv_mem (pow_mem j₀ k')) (mul_mem (oA.1 q) (pow_mem j₀ k))
      obtain rfl := (zf i).2 i' _ jj W (vp i ((hb i k).2.2 w₀)) (vp i' ((hb i' k).2.2 w'))
      have z := ((mA _).1 ((hb i 0).1.2.2.1.2.2.2.2 _ (l1_le (vx i).2.1 jj) W (by simpa using w₀) (by simpa using w')).1).2
      have z' := he.1 _ (pow_mem j₀ k') _ jj
      rw [mul_inv_cancel_left, he.1 _ (oA.1 q) _ (pow_mem j₀ k), eδ, eδ] at z'
      have := congrArg (toZModPow n) z'
      rw [map_add, map_add, pow_dvd_iff_toZModPow_eq_zero₂.1 z, pow_dvd_iff_toZModPow_eq_zero₂.1 ((mA s).1 q).2, zero_add, add_zero, map_natCast, map_natCast] at this
      rw [Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 this) k.2 k'.2)])⟩) c (ix ▸ (ev_holds p X p2 A).2 r c A₁ ev l₁)
  have fx : ∀ h, IsFaithfulTorsionCharacter U 2 (2 ^ 0 * p ^ m * p) o h ∧ 2 • h = 0 → ∀ g ∈ X.PointwiseFixingSubgroup S, g • V = V → cj RatModInt₂ g h = h := fun h ⟨dh, h2⟩ g₀ m₀ gV => by
    obtain ⟨S', f', k'⟩ := gr_fix p2 dh.1.1
    obtain ⟨O', w⟩ := exists_openSubgroup_res_lift_stabilizer pl (fS.union f')
    obtain ⟨τ, t1, j, t2⟩ := hO _ ((hS g₀ m₀).1.2 trivial) O'
    obtain ⟨g', x1, x2, rfl⟩ := w τ t1
    rw [← show cj RatModInt₂ g' h = h from k' g' (Fx_le_Fx_of_subset Set.subset_union_right x1), ← m3_mul, show cj RatModInt₂ g' h = h from k' g' (Fx_le_Fx_of_subset Set.subset_union_right x1)]
    obtain ⟨⟨⟨g1, g2, g3⟩, -⟩, g4⟩ := hS _ (mul_mem m₀ (Fx_le_Fx_of_subset Set.subset_union_left x1))
    replace gV : (g₀ * g') • V = V := by rw [mul_smul, x2, gV]
    rw [← map_mul] at t2
    generalize g₀ * g' = g at g1 g2 g3 g4 gV t2
    have ce : ∀ s, e (g * s * g⁻¹) = e s := fun s => by simpa [conjAction_apply_eq, mul_assoc] using (congrFun g1 (g * s * g⁻¹)).symm
    have cχ : ∀ s, χ (g * s * g⁻¹) = χ s := fun s => by simpa [conjAction_apply_eq, mul_assoc] using (congrFun g2 (g * s * g⁻¹)).symm
    have n1 : A₁.NormalisesGroupAndCusps g := ⟨fun s => by rw [mA, mA, g3.1, ce], l₁.2 ▸ g3.2⟩
    have := u2 g j n1 (funext fun s => by classical exact if_congr (classModule_conj_mem_J_iff n1) (congrFun g2 s) rfl) t2 (fun x => by
      dsimp only
      generalize finProdFinEquiv.symm x = x
      obtain ⟨f, ⟨u, ju, uV⟩, z⟩ := g4 x.1
      have jd := pow_mem j₀ x.2
      have jj := mul_mem (mul_mem jd (oB.1 ju)) (inv_mem ((g3.1 _).2 jd))
      have z1 := ad hχ _ jd _ (oB.1 ju) _ ((g3.1 _).2 jd)
      rw [cχ, ((mB u).1 ju).2, add_zero, sub_self] at z1
      refine ⟨_, (mU _).2 ⟨(mB _).2 ⟨jj, z1⟩, (mA _).2 ⟨jj, by rw [ad he _ jd _ (oB.1 ju) _ ((g3.1 _).2 jd), ce, z gV u (oB.1 ju) uV]; simp⟩⟩, ?_, ?_, ?_, X.c.injective ((c_res_eq_apply_c _ _).trans (mem_Fx_iff_forall_apply_eq.1 f _ (.inr (.inr rfl))))⟩
      · exact (congrArg _ (mem_Fx_iff_forall_apply_eq.1 f _ (.inl rfl))).trans (mem_Fx_singleton_iff.1 ((vx _).2.1 jj))
      · exact (congrArg _ (mem_Fx_iff_forall_apply_eq.1 f _ (.inr (.inl rfl)))).trans (((vx _).2.2.2.2.2 _ jj (by rw [z1, smul_zero])).1 z1)
      · conv_rhs => rw [← uV]
        simp only [smul_smul]; congr 1; group) h dh
    obtain ⟨w, q⟩ := po.pow (n := 2 * j)
    rwa [q, add_nsmul, one_nsmul, mul_nsmul, ← map_nsmul, h2, map_zero, nsmul_zero, zero_add] at this
  obtain ⟨κ, hκ, κ0⟩ : ∃ κ : ZMod 2 →+ RatModInt₂, Function.Injective κ ∧ ∀ x, 2 • x = 0 → ∃ y, κ y = x := by
    have o : addOrderOf ((1 / (2 : ℕ) : ℚ) : RatModInt₂) = 2 := AddCircle.addOrderOf_period_div two_pos
    refine ⟨ZMod.lift 2 ⟨zmultiplesHom _ ((1 / (2 : ℕ) : ℚ) : RatModInt₂), addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [o])⟩, (ZMod.lift_injective _).2 fun i q => (ZMod.intCast_zmod_eq_zero_iff_dvd i 2).2 (o ▸ addOrderOf_dvd_iff_zsmul_eq_zero.2 q), fun x q => ?_⟩
    obtain ⟨i, -, rfl⟩ := (AddCircle.nsmul_eq_zero_iff two_pos).1 q
    exact ⟨(i : ℤ), (ZMod.lift_coe ..).trans (by rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul]; congr 1; simp; ring)⟩
  choose! l hl using κ0
  refine le_trans ?_ (Set.encard_le_encard_of_injOn (s := {h | IsFaithfulTorsionCharacter U 2 (2 ^ 0 * p ^ m * p) o h ∧ 2 • h = 0}) (f := (l ∘ ·)) (fun h q => ?_) fun h q h' q' w => funext fun s => by
    rw [← hl _ (congrFun q.2 s), ← hl _ (congrFun q'.2 s)]; exact congrArg κ (congrFun w s))
  · rw [← (Set.finite_of_ncard_ne_zero (u1 ▸ pow_ne_zero _ two_ne_zero)).cast_ncard_eq, u1, Nat.cast_le]
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans ((Nat.le_mul_of_pos_left _ r0.bot_lt).trans ((Nat.le_mul_of_pos_right _ (Nat.totient_pos.2 (by have := hp.out.pos; positivity))).trans Nat.lt_two_pow_self.le))
  have k := fun s => hl _ (congrFun q.2 s)
  have z : ∀ s, h s = 0 → l (h s) = 0 := fun s w => hκ ((k s).trans (w.trans κ.map_zero.symm))
  exact ⟨⟨fun s a t b => hκ (by simp only [Function.comp, map_add, k]; exact q.1.1.1.1 s a t b), fun s a => z s (q.1.1.1.2.1 s a), fun W w => (q.1.1.1.2.2 {0} rfl).elim fun H u => ⟨H, u.1, fun s m => Set.mem_of_eq_of_mem (z s (u.2 s m)) w⟩⟩,
    fun g a b => congrArg (l ∘ ·) (fx h q g a b)⟩
omit p2 hp
theorem gr_of (zw : FixedClassesHaveNoForm) (iv : PointsGiveOneSection) (uf : FrobeniusOnFaithfulPart) (fd : FrobeniusPowersDense₂) (vs : VerticesSplit) : FixedClassCoveringFamily := by
  intro p hp X p2 A e he ne V hy e0 pl
  obtain ⟨D, l, c4⟩ : ∃ D, A.IsCoveringWithSameCusps D ∧ (D.C = ∅ ∨ D.C4) := A.C.eq_empty_or_nonempty.elim (fun o => ⟨A, curveWithCusps_le_self A, .inl o⟩) fun ⟨_, o⟩ => (exists_Le_C4 p2 hy o).imp fun _ q => ⟨q.1, .inr q.2⟩
  obtain ⟨s, n⟩ := Function.ne_iff.1 e0
  have j : s ∈ A.J := by_contra fun o => n (he.2.1 s o)
  obtain ⟨k, k0, -, m⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_ne_zero_of_Op p2 l.1) j
  obtain ⟨c, c0, f, sf, hf, ef⟩ := exists_surjective_class_eq_mul (hom_indicator_of_le he l) (s := s ^ k) (by rw [Set.indicator_of_mem (s := (D.J : Set X.Au)) m.1, Hm_map_pow he j]; exact smul_ne_zero k0.ne' n)
  obtain ⟨U₀, S, l₀, fS, H⟩ := gr_core p2 zw iv uf fd vs hf (((show ∀ᶠ g in nearIdentityFilter X, _ from ne).and (show ∀ᶠ g in nearIdentityFilter X, D.NormalisesGroupAndCusps g from Nr_Nm p2 D)).mono fun g o => funext fun u => mul_left_cancel₀ c0
    ((ef _).symm.trans ((congrFun ((cj_indicator o.2).trans (congrArg _ o.1)) u).trans (ef u)))) (Hy_of_Le l hy) c4 sf pl
  have tr : ∀ {U}, D.IsCoveringWithSameCusps U → A.IsCoveringWithSameCusps U := fun o => ⟨((Op_iff_of_Le l _).1 o.1).1, o.2.trans l.2⟩
  refine ⟨U₀, S, tr l₀, fS, fun N => (H N).elim fun U o => ⟨c.valuation + N, U, tr o.1, fun u => (o.2.1 u).trans (and_congr_right fun q => ?_), o.2.2⟩⟩
  rw [← Set.indicator_of_mem (l₀.1.1 q) e, ef, pow_add]
  have := unitCoeff_spec c0
  generalize c.valuation = i, unitCoeff c0 = w at this ⊢
  rw [this, mul_assoc, Units.dvd_mul_left, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))]
end ProPGrothendieck.CurvesOverTowers
