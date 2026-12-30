import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Kita
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.A AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (L : IntermediateField k F) {a b : F}
theorem o2_lin [IsGalois L F] : Lin k (MulSemiringAction.toRingAut (F ≃ₐ[L] F) F) ∧ Fix (MulSemiringAction.toRingAut (F ≃ₐ[L] F) F) L.val :=
  ⟨⟨fun f c => f.commutes (algebraMap k L c), fun z => stabilizer_isOpen_of_isIntegral (K := L) z⟩, fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).symm⟩
theorem derivation_prod_div_prod_eq_sum_logDeriv (D : Derivation k F F) {I : Type} (s : Finset I) {f : I → F} (h : ∀ i, f i ≠ 0) : D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n ih => rw [Finset.prod_insert n, Finset.sum_insert n, derivation_mul_div_mul_eq_add D (h i) (Finset.prod_ne_zero_iff.2 fun j _ => h j), ih]
variable [CharZero k] [IsAlgClosed k] {L}
theorem exists_rootOfUnity_smul_of_pow_eq_pow {n : ℕ} (n0 : n ≠ 0) (h : a ^ n = b ^ n) : ∃ c : k, c ^ n = 1 ∧ a = c • b := by
  by_cases b0 : b = 0
  · exact ⟨1, one_pow _, by simpa [b0, n0] using h⟩
  have : NeZero n := ⟨n0⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  obtain ⟨i, -, e⟩ := (z.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one (ξ := a / b) (by rw [div_pow, h, div_self (pow_ne_zero _ b0)])
  exact ⟨ζ ^ i, by rw [pow_right_comm, z.pow_eq_one, one_pow], by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ b0]⟩
theorem exists_rootOfUnity_map_eq_smul_of_pow_mem {n : ℕ} (n0 : n ≠ 0) (h : a ^ n ∈ L) (δ : F ≃ₐ[L] F) : ∃ c : k, c ^ n = 1 ∧ δ a = c • a := exists_rootOfUnity_smul_of_pow_eq_pow n0 ((map_pow δ a n).symm.trans (δ.commutes ⟨_, h⟩))
omit [CharZero k] in
theorem map_root_eq_self_of_fix_place (x : F) [Algebra.IsAlgebraic k⟮x⟯ F] (O : Place k F) (δ : F ≃ₐ[L] F) (h : ∀ z, δ z ∈ O.1 ↔ z ∈ O.1) {c : k} (e : δ a = c • a) (a0 : a ≠ 0) (m : b ∈ L)
    (o : O.1.valuation a = O.1.valuation b) : δ a = a := by
  have pl := place_of_ne_top_of_isAlgClosed O.2.2 O.2.1
  have w1 : O.1.valuation (a / b) = 1 := by rw [map_div₀, ← o, div_self ((map_ne_zero _).2 a0)]
  obtain ⟨c₀, h0⟩ := place_exists_residue x pl ((O.1.valuation_le_one_iff _).1 w1.le)
  have h1 := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (δ : F →+* F)) h _).2 h0
  rw [RingHom.coe_coe, map_sub, map_div₀, e, show δ b = b from δ.commutes ⟨b, m⟩, show δ (algebraMap k F c₀) = _ from δ.commutes (algebraMap k L c₀), Algebra.smul_def, mul_div_assoc] at h1
  have h2 := place_residue_unique pl h1 (place_valuation_mul_sub_lt_one pl (c := c) (by simp) h0)
  have c0 : c₀ ≠ 0 := fun z => by simp [z, w1] at h0
  rw [e, (mul_eq_right₀ c0).1 h2.symm, one_smul]
theorem genus_unramified_normal_extension [IsGalois L F] {g : ℕ} (gn : IsFunctionFieldOfGenus k L g) (E : IntermediateField L F) [FiniteDimensional L E] (st : ∀ δ : F ≃ₐ[L] F, ∀ a ∈ E, δ a ∈ E)
    (un : ∀ (O : Place k F) (δ : F ≃ₐ[L] F), (∀ z, δ z ∈ O.1 ↔ z ∈ O.1) → ∀ a ∈ E, δ a = a) : ∃ g' : ℕ, IsFunctionFieldOfGenus k (E.restrictScalars k) g' ∧ (g' : ℤ) - 1 = relfinrank L (E.restrictScalars k) * (g - 1) := by
  obtain ⟨i1, i2, i3, rfl⟩ := gn
  obtain ⟨M', _, j1, j2, _, j3, j', i, S', h1, -, h2, h3⟩ := riemannHurwitzOpenSubgroup_holds k L _ F _ L.val E.fixingSubgroup E.fixingSubgroup ∅ (o2_lin L).1 (o2_lin L).2 E.fixingSubgroup_isOpen
    ⟨fun δ m γ z => (congrArg γ (m ⟨_, st γ⁻¹ z z.2⟩)).trans (γ.apply_symm_apply z)⟩ le_rfl (fun f hf z => DFunLike.congr_fun hf z.1) fun O _ _ _ f hf z => un O f (fun y => (hf y).symm) z z.2
  obtain rfl : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by simpa using (h2 W).1 hW
  have e : fx k (MulSemiringAction.toRingAut (F ≃ₐ[L] F) F) E.fixingSubgroup = E.restrictScalars k := by
    ext z
    rw [mem_fixedField_iff_of_linear_action k _ F _ (o2_lin L).1, mem_restrictScalars, ← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup E]
    rfl
  refine ⟨_, e ▸ genus_fixedField_of_range_eq (o2_lin L).1 _ j' (fun z => ⟨fun h => (h1 z).1 fun d => h d.1 d.2, fun h d hd => (h1 z).2 h ⟨d, hd⟩⟩) ⟨j1, j2, j3, rfl⟩, ?_⟩
  have le : L ≤ E.restrictScalars k := fun z m => E.algebraMap_mem ⟨z, m⟩
  rw [relfinrank_eq_finrank_of_le le, show extendScalars le = E from rfl, finrank_eq_fixingSubgroup_index]
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h3
  linarith
end
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {a b x : F} {ζ : Qb p}
theorem divisorDivisible_iff_valuation_eq_pow [IsGalois L F] {g n : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) L g) (n0 : n ≠ 0) (f : F) : CurvesPositiveChar.DividesOrders L n f ↔ f ≠ 0 ∧ f ∈ L ∧ ∀ P : Place (Qb p) F, ∃ u ∈ L, P.1.valuation f = P.1.valuation u ^ n := by
  obtain ⟨_, _, _, -⟩ := gn
  obtain ⟨o1, o2, -⟩ := CompactGroupGalois.compact_group_place_orbits _ _ _ F _ _ (o2_lin L).1 (o2_lin L).2
  refine and_congr_right fun f0 => ⟨fun ⟨m, d⟩ => ⟨m, fun P => ?_⟩, fun ⟨m, r⟩ => ⟨m, fun V => ?_⟩⟩
  · obtain ⟨V, hV⟩ := o2 P
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨k, hk⟩ := d V
    have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V (f := ⟨f, m⟩) ht fun o => f0 (congrArg Subtype.val o)
    rw [hk, mul_comm, zpow_mul, zpow_natCast, ← map_zpow₀, ← map_pow, ← (valuation_comap_isEquiv_of_comap_eq _ hV).eq_iff, Valuation.comap_apply, map_pow, Valuation.comap_apply] at this
    exact ⟨_, (t ^ k).2, this⟩
  · obtain ⟨P, hV⟩ := o1 V
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨w, mw, hu⟩ := r P
    have e : V.1.valuation ⟨f, m⟩ = V.1.valuation (⟨w, mw⟩ ^ n) := (valuation_comap_isEquiv_of_comap_eq _ hV).eq_iff.1 (by rw [map_pow]; exact hu)
    have w0 : (⟨w, mw⟩ : L) ≠ 0 := fun o => by
      rw [o, zero_pow n0, map_zero, map_eq_zero] at e
      exact f0 (congrArg Subtype.val e)
    rw [map_pow, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V ht w0, ← zpow_natCast, ← zpow_mul] at e
    exact ⟨_, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_eq_of_val V ht e).trans (mul_comm _ _)⟩
theorem o2_der (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (dx : D x = 1) (σ : F ≃ₐ[Qb p] F) (h : σ x = x) (a : F) : D (σ a) = σ (D a) := by
  have := O.eq_d0 al (Derivation.mk' (σ.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ σ.toLinearMap) (fun a b => by simp) - D) (show σ.symm (D (σ x)) - D x = 0 by simp [h, dx]) a
  exact σ.symm_apply_eq.1 (sub_eq_zero.1 this)
def isInertialMap (v : AbsoluteValue F ℝ) (δ : F → F) : Prop := ∀ a, v a ≤ 1 → v (δ a - a) < 1
theorem inertial_fixes_conjugate (τ : F ≃ₐ[Qb p] F) (t : ∀ a, v (τ a) = v a) (m : ∀ a ∈ L, τ a ∈ L) (h : ∀ δ : F ≃ₐ[L] F, isInertialMap v δ → δ a = a) (δ : F ≃ₐ[L] F) (i : isInertialMap v δ) : δ (τ a) = τ a :=
  τ.symm_apply_eq.1 (h (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv.trans (δ.toRingEquiv.trans τ.symm.toRingEquiv)) fun c => τ.symm_apply_eq.2 (δ.commutes ⟨_, m _ c.2⟩)) fun b o => by
    rw [← t, map_sub]
    exact lt_of_eq_of_lt (congrArg (v <| · - τ b) (τ.apply_symm_apply _)) (i _ (t b ▸ o)))
variable (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na vc
theorem o2_E [IsGalois L F] {n : ℕ} (n0 : n ≠ 0) {A : Set F} [Finite A] (h : ∀ a ∈ A, a ^ n ∈ L ∧ ∀ δ : F ≃ₐ[L] F, isInertialMap v δ → δ a = a) (sm : IsSmoothWithCoordinate v D L x) : FiniteDimensional L (adjoin L A) ∧
    IsSmoothWithCoordinate v D ((adjoin L A).restrictScalars (Qb p)) x ∧ ∀ δ : F ≃ₐ[L] F, (∀ a ∈ adjoin L A, δ a ∈ adjoin L A) ∧ ((∀ a ∈ adjoin L A, v a ≤ 1 → v (δ a - a) < 1) → ∀ a ∈ adjoin L A, δ a = a) := by
  have k : ∀ δ : F ≃ₐ[L] F, (∀ a ∈ adjoin L A, δ a ∈ adjoin L A) ∧ ((∀ a ∈ adjoin L A, v a ≤ 1 → v (δ a - a) < 1) → ∀ a ∈ adjoin L A, δ a = a) := fun δ => by
    refine ⟨(adjoin_le_iff (T := (adjoin L A).comap (δ : F →ₐ[L] F))).2 fun a m => ?_, fun i a m => ?_⟩
    · obtain ⟨c, -, e⟩ := exists_rootOfUnity_map_eq_smul_of_pow_mem n0 (h a m).1 δ
      show δ a ∈ (adjoin L A).restrictScalars (Qb p)
      exact e ▸ ((adjoin L A).restrictScalars (Qb p)).smul_mem (subset_adjoin L A m)
    · obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean v na
      obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R _ δ fun z o l => (r2 _).2 (i z o ((r1 z).1 l))
      rw [← t2 a m]
      induction m using adjoin_induction with
      | mem z o => exact (h z o).2 τ fun b l => (r2 _).1 (t1 b ((r1 b).2 l))
      | algebraMap z => exact τ.commutes z
      | add _ _ _ _ s t => rw [map_add, s, t]
      | inv _ _ s => rw [map_inv₀, s]
      | mul _ _ _ _ s t => rw [map_mul, s, t]
  have fd : FiniteDimensional L (adjoin L A) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have : Normal L (adjoin L A) := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨a, m, rfl⟩
    exact (k σ).1 a m
  have : IsGalois L (adjoin L A) := {}
  have ap := AlgEquiv.restrictNormalHom_apply (adjoin L A)
  refine ⟨fd, CurvesPositiveChar.smooth_restrictScalars_of_normal_of_trivial_inertia na _ vc (fun σ o => ?_) sm, k⟩
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := adjoin L A) F σ
  exact AlgEquiv.ext fun a => Subtype.ext ((ap τ a).trans ((k τ).2 (fun a m l => ap τ ⟨a, m⟩ ▸ o ⟨a, m⟩ l) a a.2))
theorem o2_nr (z : IsPrimitiveRoot ζ p) {t : ℝ} (l : ‖ζ - 1‖ ≤ t) (h : v (a ^ p - 1) ≤ t ^ p) : v (a - 1) ≤ t := by
  by_contra! c
  have z' := z.map_of_injective (algebraMap (Qb p) F).injective
  have z1 : v (algebraMap _ F ζ - 1) = ‖ζ - 1‖ := by rw [← vc, map_sub (algebraMap (Qb p) F), map_one]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have e := z'.pow_sub_pow_eq_prod_sub_mul a 1 hp.out.pos
  rw [one_pow] at e
  rw [e, map_prod, Finset.prod_congr rfl (g := fun _ => v (a - 1)) fun ξ m => ?_, Finset.prod_const, z'.card_nthRootsFinset] at h
  · exact (pow_lt_pow_left₀ c ((norm_nonneg _).trans l) hp.out.ne_zero).not_ge h
  obtain ⟨i, -, rfl⟩ := z'.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hp.out.pos _).1 m)
  have := abv_pow_sub_pow_le_abv_sub na (map_one v).le (g2_one na (z1.trans_lt (norm_sub_one_pos_and_lt_one z).2) (map_one v)).le i
  rw [one_pow, v.map_sub 1 (algebraMap _ F ζ), z1] at this
  exact abv_eq_of_abv_sub_lt₂ na (by rw [mul_one, sub_sub_sub_cancel_left]; exact (this.trans l).trans_lt c)
theorem o2_K (z : IsPrimitiveRoot ζ p) (sm : IsSmoothWithCoordinate v D L x) (dx : D x = 1) (m : a ∈ L) {t : ℝ} (l : ‖ζ - 1‖ < t) (t1 : t < 1) (h : v (a ^ p - 1) ≤ t ^ p) : v (D (a ^ p) / a ^ p) < t ^ p := by
  have k := o2_nr na vc z l.le h
  have a1 := g2_one na (k.trans_lt t1) (map_one v)
  have d := (sm.2.2.2.2 _ (sub_mem m (one_mem _))).2
  rw [map_sub, D.map_one_eq_zero, sub_zero, dx, map_one, mul_one] at d
  obtain ⟨κ, e, k1, -⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  have e := congrArg v e
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
  have t0 := (norm_sub_one_pos_and_lt_one z).1
  rw [abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc, k1, mul_one, norm_pow, show ∀ s : ℝ, s ^ p = s * s ^ (n + 1) from fun s => by rw [hn]; ring, mul_right_inj' t0.ne'] at e
  rw [g2_dp D (fun o => by simp [o] at a1), map_mul, map_div₀, a1, div_one, e, show t ^ p = t ^ (n + 1) * t by rw [hn]; ring]
  exact (mul_le_mul_of_nonneg_left (d.trans k) (by positivity)).trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ l t0.le n.succ_ne_zero) (t0.trans l))
theorem inertial_fixes_root_of_valuation_pow_sub_one_le (z : IsPrimitiveRoot ζ p) (δ : F ≃ₐ[L] F) (i : isInertialMap v δ) (h : v (a ^ p - 1) ≤ ‖ζ - 1‖ ^ p) (e : δ (a ^ p) = a ^ p) : δ a = a := by
  obtain ⟨t0, t1⟩ := norm_sub_one_pos_and_lt_one z
  have k := o2_nr na vc z le_rfl h
  obtain ⟨c, c1, e⟩ := exists_rootOfUnity_smul_of_pow_eq_pow (k := Qb p) hp.out.ne_zero ((map_pow δ a p).symm.trans e)
  by_cases c0 : c = 1
  · rw [e, c0, one_smul]
  have zc := IsPrimitiveRoot.orderOf c
  rw [orderOf_eq_prime c1 c0] at zc
  have l := o2_nr na vc zc le_rfl (a := algebraMap _ F ζ) (by rw [← map_pow, z.pow_eq_one]; simp)
  have := i ((ζ - 1)⁻¹ • (a - 1)) (by rwa [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ t0])
  rw [show δ ((ζ - 1)⁻¹ • (a - 1)) = (ζ - 1)⁻¹ • δ (a - 1) from map_smul (δ.restrictScalars (Qb p)) _ _, ← smul_sub, map_sub, map_one, e, sub_sub_sub_cancel_right, show c • a - a = (c - 1) • a by rw [sub_smul, one_smul], abv_smul_eq_norm_mul vc, abv_smul_eq_norm_mul vc,
    g2_one na (k.trans_lt t1) (map_one v), mul_one, norm_inv, inv_mul_lt_one₀ t0] at this
  rw [← map_one (algebraMap (Qb p) F), ← map_sub, vc] at l
  exact absurd l this.not_ge
omit vc
variable {k E : Type} [Field k] [Field E] [Algebra k E] {ρ : Qb p → k} {d : Derivation k E E} {r : F → E} (re : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r)
include re
theorem o2_eq (m : a ∈ L) (n : b ∈ L) (h : v a ≤ 1) (l : v b ≤ 1) : r a = r b ↔ v (a - b) < 1 := by
  obtain ⟨e, -, o, -⟩ := re.1 _ (sub_mem m n) b n (abv_sub_le_of_le_of_le na h l) l
  rw [sub_add_cancel] at e
  rw [e, add_eq_right, o]
theorem o2_sum {I : Type} (s : Finset I) {f : I → F} (h : ∀ i, f i ∈ L ∧ v (f i) ≤ 1) : r (∑ i ∈ s, f i) = ∑ i ∈ s, r (f i) := by
  have := map_sum (CurvesPositiveChar.absValueResidueHom na re) (fun i => ⟨f i, h i⟩) s
  rwa [CurvesPositiveChar.absValueResidueHom_apply, AddSubmonoidClass.coe_finsetSum] at this
omit na re
theorem logarithmic_form_mem_of_mem_span (ln : CurvesPositiveChar.LogarithmicFormsIndependent) [IsAlgClosed k] [CharP k p] {T : CurvesPositiveChar.Fn k} {d : Derivation k T.F T.F} {x ω : T.F} (dx : d x = 1) (M : AddSubmonoid T.F) (h : ∀ w ∈ M, ∃ f, w = d f / f) (o : ∃ f, ω = d f / f)
    (m : ω ∈ Submodule.span k (M : Set T.F)) : ω ∈ M := by
  obtain ⟨b, bM, e, li⟩ := exists_linearIndependent k (M : Set T.F)
  obtain ⟨s, sb, m⟩ := Submodule.mem_span_finite_of_mem_span (e ▸ m)
  let w : Fin s.card → T.F := fun i => (s.equivFin.symm i).1
  have wM : ∀ i, w i ∈ M := fun i => bM (sb (s.equivFin.symm i).2)
  replace li : LinearIndependent k w := li.comp (fun i => ⟨w i, sb (s.equivFin.symm i).2⟩) fun i j e => s.equivFin.symm.injective (Subtype.ext (Subtype.mk.inj e))
  choose f hf using show ∀ i, ∃ f, (Fin.cons ω w : Fin (s.card + 1) → T.F) i = d f / f from Fin.cases o fun i => h _ (wM i)
  have := mt (ln p k T d x dx _ f) (by
    rw [← funext hf, linearIndependent_finCons]
    exact fun n => n.2 (Submodule.span_mono (fun z q => Set.mem_range.2 ⟨s.equivFin ⟨z, q⟩, by simp [w]⟩) m))
  push Not at this
  obtain ⟨c, e, i, n⟩ := this
  simp only [← hf, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at e
  have : CharP T.F p := charP_of_injective_algebraMap (algebraMap k T.F).injective p
  have n0 : ¬ p ∣ c 0 := fun q => by
    rw [(CharP.cast_eq_zero_iff T.F p _).2 q, zero_mul, zero_add] at e
    refine n (Fin.cases q (fun j => (CharP.cast_eq_zero_iff k p _).1 (Fintype.linearIndependent_iff.1 li (fun j => c j.succ) ?_ j)) i)
    simpa only [Algebra.smul_def, map_natCast] using e
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.out.coprime_iff_not_dvd.2 n0).symm hp.out.one_lt
  have e1 : ((c 0 * u : ℕ) : T.F) = 1 := by rw [CharP.cast_eq_mod T.F p, hu, Nat.cast_one]
  have e2 : ((p - 1 : ℕ) : T.F) = -1 := by rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero]; simp
  convert nsmul_mem (sum_mem (t := Finset.univ) fun j _ => nsmul_mem (wM j) (c j.succ)) ((p - 1) * u) using 1
  simp only [nsmul_eq_mul, Nat.cast_mul, e2] at e1 ⊢
  linear_combination u * e - ω * e1
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
