import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Polynomial Module
open scoped Pointwise nonZeroDivisors
theorem isIntegral_iff_forall_valuationSubring {R E : Type} [CommRing R] [Field E] [Algebra R E] {a : E} : IsIntegral R a ↔ ∀ W : ValuationSubring E, (∀ r, algebraMap R E r ∈ W) → a ∈ W := by
  refine ⟨fun h W k => ?_, fun h => by_contra fun n => ?_⟩
  · let _ : Algebra R W := ((algebraMap R E).codRestrict W k).toAlgebra
    have : IsScalarTower R W E := .of_algebraMap_eq fun _ => rfl
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 h.tower_top
    exact y.2
  · have : IsIntegrallyClosedIn (integralClosure R E).toSubring E := Subring.isIntegrallyClosedIn_iff.2 fun a h => isIntegral_trans (A := integralClosure R E) a h
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R E).toSubring) n
    exact b (h V fun r => a isIntegral_algebraMap)
theorem l1_cl {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [CharP E p] (Φ : Subfield E) (B : Finset E) {u : E} (ub : u ∈ B) (hΦ : ∀ g ∈ B, g ∈ Φ) {O : ValuationSubring E} (uo : u ∉ O)
    (hB : ∀ g ∈ B, ∀ W : ValuationSubring E, u ∈ W → g ∈ W) : ∃ a ∈ Φ, a ≠ 0 ∧ ∀ W : ValuationSubring E, u ∈ W → a ∈ W ∧ (W.valuation a < 1 ↔ ∀ g ∈ B, W.valuation g < 1) := by
  classical
  let _ := ZMod.algebra E p
  have c0 : ∀ (T : Subring E) c, algebraMap (ZMod p) E c ∈ T := fun T c => by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    rw [map_intCast]; exact intCast_mem _ _
  have c1 : ∀ T : Subring E, u ∈ T → ∀ q : (ZMod p)[X], aeval u q ∈ T := fun T m q => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (c0 T _) (pow_mem m _)
  let _ : Algebra (ZMod p)[X] E := (aeval u).toRingHom.toAlgebra
  have : FaithfulSMul (ZMod p)[X] E := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 fun a => uo (isIntegral_iff_forall_valuationSubring.1 a.isIntegral O (c0 O.toSubring)))
  let K := FractionRing (ZMod p)[X]
  let _ : Algebra K E := FractionRing.liftAlgebra _ E
  have := FractionRing.isScalarTower_liftAlgebra (ZMod p)[X] E
  have : CharP K p := (algebraMap K E).charP (algebraMap K E).injective p
  have ig : ∀ g : B, IsIntegral (ZMod p)[X] g.1 := fun g => isIntegral_iff_forall_valuationSubring.2 fun W k => hB g g.2 W (by simpa [RingHom.algebraMap_toAlgebra] using k X)
  have : ∀ g : B, ∃ e : ℕ, IsSeparable K (g.1 ^ p ^ e) := fun g => by
    obtain ⟨e, q, a, b⟩ := exists_separable_of_irreducible p (minpoly.irreducible (ig g).tower_top (A := K)) hp.out.ne_zero
    exact ⟨e, a.of_dvd (minpoly.dvd _ _ (by rw [← expand_aeval, b, minpoly.aeval]))⟩
  choose e he using this
  let F := adjoin K (Set.range fun g : B => g.1 ^ p ^ e g)
  have : FiniteDimensional K F := finiteDimensional_adjoin (by rintro _ ⟨g, rfl⟩; exact (he g).isIntegral)
  have : Algebra.IsSeparable K F := (isSeparable_adjoin_iff_isSeparable K E).2 (by rintro _ ⟨g, rfl⟩; exact he g)
  let S := integralClosure (ZMod p)[X] F
  have := IsIntegralClosure.isDedekindDomain (ZMod p)[X] K F S
  have := ClassGroup.fintypeOfAdmissibleOfFinite (S := S) K F (cardPowDegreeIsAdmissible (Fq := ZMod p))
  have ii : ∀ a : F, a ∈ S ↔ IsIntegral (ZMod p)[X] a.1 := fun a => (isIntegral_algHom_iff (⟨algebraMap F E, fun _ => rfl⟩ : F →ₐ[(ZMod p)[X]] E) Subtype.val_injective).symm
  let y : B → S := fun g => ⟨⟨_, subset_adjoin _ _ ⟨g, rfl⟩⟩, (ii _).2 ((ig g).pow _)⟩
  let I : (Ideal S)⁰ := ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_of_ne_zero fun o => uo (by
    have : u ^ p ^ e ⟨u, ub⟩ = 0 := congrArg (·.1.1) (Ideal.span_eq_bot.1 o (y ⟨u, ub⟩) ⟨_, rfl⟩)
    rw [(pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)).1 this]; exact zero_mem _)⟩
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff (I ^ Fintype.card (ClassGroup S)).2).1 ((map_pow _ I _).trans pow_card_eq_one)
  refine ⟨a.1.1, (adjoin_le_iff (T := Φ.toIntermediateField fun c => ?_)).2 (by rintro _ ⟨g, rfl⟩; exact pow_mem (hΦ g g.2) _) a.1.2, fun o => ?_, fun W m => ?_⟩
  · obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (A := (ZMod p)[X]) c
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (c1 Φ.toSubring (hΦ u ub) b) (c1 Φ.toSubring (hΦ u ub) c)
  · rw [show a = 0 from Subtype.ext (Subtype.ext o), Submodule.span_zero_singleton] at ha
    exact nonZeroDivisors.coe_ne_zero _ ha
  have k : ∀ s : S, s.1.1 ∈ W := fun s => isIntegral_iff_forall_valuationSubring.1 ((ii _).1 s.2) W (c1 W.toSubring m)
  let j : S →+* W := ((algebraMap F E).comp (algebraMap S F)).codRestrict W k
  have k' : ∀ s : S, s ∈ (IsLocalRing.maximalIdeal W).comap j ↔ W.valuation s.1.1 < 1 := fun s => W.valuation_lt_one_iff (j s)
  refine ⟨k a, ?_⟩
  rw [← k', ← Submodule.span_singleton_le_iff_mem, ← ha, SubmonoidClass.coe_pow, Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero, Ideal.span_le, Set.range_subset_iff, Subtype.forall]
  exact forall₂_congr fun g n => (k' _).trans (by rw [map_pow, pow_lt_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.out.ne_zero)])
variable {p : ℕ} {X : S.CharPTower p}
theorem l1_ne {W s} (h : X.IsParameterAtPlace W s) : W.valuation s ≠ 0 := fun o => h.1.1 (top_unique fun a _ => by_contra fun n => n (by
  have := h.2.2.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 fun l => n ((W.valuation_le_one_iff a).1 l)))
  rw [o, le_zero_iff, map_eq_zero, inv_eq_zero] at this
  rw [this]; exact zero_mem _))
theorem placesInDistinctOrbits_vecCons {n : ℕ} {S : Fin n → ValuationSubring X.E} {W} (h : PlacesInDistinctOrbits X ⊤ S) (o : PlaceCondition X ⊤ S W) : PlacesInDistinctOrbits X ⊤ (Matrix.vecCons W S) :=
  Fin.forall_fin_succ.2 ⟨⟨o.1, Fin.forall_fin_succ.2 ⟨fun _ _ _ => rfl, fun j γ _ e => (o.2 j γ⁻¹ trivial (inv_smul_eq_iff.2 e.symm)).elim⟩⟩,
    fun i => ⟨(h i).1, Fin.forall_fin_succ.2 ⟨fun γ m e => (o.2 i γ m e).elim, fun j γ m e => congrArg _ ((h i).2 j γ m e)⟩⟩⟩
def principalDivisorSubgroup₂ {I : Type} (S : I → ValuationSubring X.E) : AddSubgroup (I → ℤ) where
  carrier := {d | ∃ a, HasDivisor₂ X ⊤ S d a}
  zero_mem' := ⟨1, fun _ _ => smul_one _, fun _ _ _ => by simp, fun _ _ => map_one _⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun γ m => by rw [smul_mul', h.1 γ m, k.1 γ m], fun i s m => by rw [map_mul, h.2.1 i s m, k.2.1 i s m, Pi.add_apply, zpow_add₀ (l1_ne m)],
    fun W m => by rw [map_mul, h.2.2 W m, k.2.2 W m, one_mul]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨a⁻¹, fun γ m => by rw [smul_inv'', h.1 γ m], fun i s m => by rw [map_inv₀, h.2.1 i s m, Pi.neg_apply, zpow_neg], fun W m => by rw [map_inv₀, h.2.2 W m, inv_one]⟩
theorem exists_function_with_divisor_two_places (l0 : L0) : ForAllCurvesWithFunction fun _ X _ => ∀ O P, PlacesInDistinctOrbits X ⊤ ![O, P] → ∃ m ≠ (0 : ℤ), ∃ a, HasDivisor₂ X ⊤ ![O, P] ![-m, m] a := by
  intro p X t pp p2 ok tm t0 O P ds
  obtain ⟨a1, a2, -, a3⟩ := l0 p X t pp p2 ok tm t0
  replace a3 := (a3 ⊤).2
  have := Fact.mk pp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  have r2 : finrank X.k (DivisorSectionSpace X ⊤ ![O, P] ![3, -1]) = 2 := by have := (a3 _ _ ![3, -1] ds).2 (by simp); simp at this; exact_mod_cast this
  obtain ⟨B, b1, b2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 (Module.finite_of_finrank_pos (r2 ▸ two_pos)))
  replace r2 := (congrArg (fun U : Submodule X.k X.E => finrank X.k U) b2).symm.trans r2
  obtain ⟨u, ub, u0⟩ : ∃ u ∈ B, u ≠ 0 := by
    by_contra! o
    rw [Submodule.span_eq_bot.2 o] at r2; simp at r2
  obtain ⟨s, hs⟩ := (a1 P (ds 1).1).1
  have vP : ∀ g ∈ B, P.valuation g < 1 := fun g m => by
    have := (P.valuation_le_one_iff _).2 (show g * s ^ (-1 : ℤ) ∈ P from (b1 m).2.1 1 s hs)
    rw [map_mul, zpow_neg_one, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 (l1_ne hs)), one_mul] at this
    exact this.trans_lt hs.2.2.1
  have mv : ∀ g ∈ B, ∀ (γ : X.F) (W : ValuationSubring X.E), g ∈ γ • W ↔ g ∈ W := fun g m γ W => by
    rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := γ) (S := W) (x := g), (b1 m).1 γ trivial]
  have gW : ∀ g ∈ B, ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ γ : X.F, γ • O ≠ W) → g ∈ W := fun g m W w o => by
    by_cases k : ∃ γ : X.F, γ • P = W
    · obtain ⟨γ, rfl⟩ := k
      exact (mv g m γ P).2 ((P.valuation_le_one_iff _).1 (vP g m).le)
    · exact (b1 m).2.2 W ⟨w, Fin.forall_fin_two.2 ⟨fun γ _ => o γ, fun γ _ e => k ⟨γ, e⟩⟩⟩
  have uo : u ∉ O := fun o => by
    obtain ⟨c, rfl⟩ := a2 u fun W w => by_contra fun n => n (gW u ub W w (by rintro γ rfl; exact n ((mv u ub γ O).2 o)))
    have := (P.valuation_le_one_iff _).2 ((ds 1).1.2 _ (isAlgebraic_algebraMap c).inv)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 u0))] at this
    exact (vP _ ub).not_ge this
  obtain ⟨a, m, a0, ha⟩ := l1_cl (FixedPoints.subfield X.F X.E) B ub (fun g m γ => (b1 m).1 γ trivial) uo fun g m W o => by
    obtain rfl | w := eq_or_ne W ⊤
    · trivial
    refine gW g m W ⟨w, fun z k => isIntegral_iff_forall_valuationSubring.1 k.isIntegral W fun c => (W.valuation_le_one_iff _).1 (not_lt.1 fun l => ?_)⟩ (by rintro γ rfl; exact uo ((mv u ub γ O).1 o))
    obtain ⟨n, n0, e⟩ := ok.1 c
    have := pow_lt_pow_right₀ l (Nat.one_lt_pow n0 pp.one_lt)
    rw [pow_one, ← map_pow, ← map_pow, e] at this
    exact this.false
  obtain ⟨i, hi⟩ := (a1 O (ds 0).1).2.2.2.1 a a0
  obtain ⟨j, hj⟩ := (a1 P (ds 1).1).2.2.2.1 a a0
  have dv : HasDivisor₂ X ⊤ ![O, P] ![i, j] a := ⟨fun γ _ => m γ, Fin.forall_fin_two.2 ⟨hi, hj⟩, fun W w => by
    obtain ⟨k1, k2⟩ := ha W ((b1 ub).2.2 W w)
    refine ((W.valuation_le_one_iff _).2 k1).eq_of_not_lt fun l => ?_
    have r1 : finrank X.k (DivisorSectionSpace X ⊤ ![W, O, P] ![-1, 3, -1]) = 1 := by
      have := (a3 _ _ ![-1, 3, -1] (placesInDistinctOrbits_vecCons ds w)).2 (by simp [Fin.sum_univ_three]); simp [Fin.sum_univ_three] at this; exact_mod_cast this
    have := Module.finite_of_finrank_pos (r1 ▸ one_pos)
    have := Submodule.finrank_mono (show Submodule.span X.k (B : Set X.E) ≤ DivisorSectionSpace X ⊤ ![W, O, P] ![-1, 3, -1] from Submodule.span_mono fun g n => ⟨(b1 n).1,
      Fin.forall_fin_succ.2 ⟨fun s k => (W.valuation_le_one_iff _).1 (show W.valuation (g * s ^ (-1 : ℤ)) ≤ 1 by
        rw [map_mul, zpow_neg_one, map_inv₀]; exact mul_inv_le_one_of_le₀ (k.2.2.2 g (k2.1 l g n)) zero_le), (b1 n).2.1⟩, fun V k => (b1 n).2.2 V ⟨k.1, fun i => k.2 i.succ⟩⟩)
    omega⟩
  obtain rfl : i = -j := by simpa [add_eq_zero_iff_eq_neg] using (a3 _ _ _ ds).1 a dv
  refine ⟨j, ?_, a, dv⟩
  rintro rfl
  exact ((ha P ((P.valuation_le_one_iff _).1 (vP u ub).le)).2.2 vP).ne (hj s hs)
theorem l1_of (l0 : L0) : L1 := by
  intro p X t pp p2 ok tm t0 n S d ds hd
  obtain _ | n := n
  · exact ⟨1, one_ne_zero, (Subsingleton.elim 0 (1 • d) ▸ (principalDivisorSubgroup₂ S).zero_mem :)⟩
  have : ∀ i, Pi.single i 1 - Pi.single 0 1 ∈ (AddCommGroup.torsion _).comap (QuotientAddGroup.mk' (principalDivisorSubgroup₂ S)) := fun i => by
    obtain rfl | i0 := eq_or_ne i 0
    · rw [sub_self]; exact zero_mem _
    obtain ⟨m, m0, a, h⟩ := exists_function_with_divisor_two_places l0 p X t pp p2 ok tm t0 (S 0) (S i) (Fin.forall_fin_two.2 ⟨⟨(ds 0).1, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun γ o e => (i0 ((ds 0).2 i γ o e).symm).elim⟩⟩,
      (ds i).1, Fin.forall_fin_two.2 ⟨fun γ o e => (i0 ((ds i).2 0 γ o e)).elim, fun _ _ _ => rfl⟩⟩)
    refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m, m0, (map_zsmul _ _ _).symm.trans ((QuotientAddGroup.eq_zero_iff _).2 ⟨a, h.1, fun j => ?_, fun W w => h.2.2 W ⟨w.1, Fin.forall_fin_two.2 ⟨w.2 0, w.2 i⟩⟩⟩)⟩
    obtain rfl | j0 := eq_or_ne j 0
    · simpa [i0] using h.2.1 0
    obtain rfl | ji := eq_or_ne j i
    · simpa [j0] using h.2.1 1
    exact fun s _ => by simpa [j0, ji] using h.2.2 _ ⟨(ds j).1, Fin.forall_fin_two.2 ⟨fun γ o e => j0 ((ds 0).2 j γ o e).symm, fun γ o e => ji ((ds i).2 j γ o e).symm⟩⟩
  have := sum_mem fun i (_ : i ∈ Finset.univ) => zsmul_mem (this i) (d i)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd, zero_smul, sub_zero] at this
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single] at this
  obtain ⟨M, M0, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 this
  exact ⟨M, M0.ne', (QuotientAddGroup.eq_zero_iff _).1 ((map_nsmul _ _ _).trans h)⟩
end ProPGrothendieck.CurveTowers.A.H
