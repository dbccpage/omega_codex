import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A MulAction Module
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open Finset Polynomial in
theorem exists_fixed_function_field_trdeg_one (V : OpenSubgroup X.F) (h : IsUnramifiedOrdinaryGenusOne X) : ∃ K : IntermediateField X.k X.E, (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ Algebra.EssFiniteType X.k K ∧ Algebra.trdeg X.k K = 1 := by
  classical
  obtain ⟨-, -, -, -, dx, -, ⟨L, fd, hL⟩, -⟩ := h
  have ht : Transcendental X.k X.x := fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    rw [← e, X.d.map_algebraMap] at dx
    exact zero_ne_one dx
  let K : IntermediateField L X.E := (FixedPoints.subfield V.toSubgroup X.E).toIntermediateField fun a γ => (hL a).1 a.2 γ trivial
  have e : L.toSubfield = FixedPoints.subfield X.F X.E := SetLike.ext fun a => (hL a).trans ⟨fun o γ => o γ trivial, fun o γ _ => o γ⟩
  have := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
  have : Module.Finite L K := Module.rank_lt_aleph0_iff.1 ((rank_le (n := Fintype.card (X.F ⧸ V.toSubgroup)) fun s li => by
    have l1 : LinearIndepOn L.toSubfield id (Subtype.val '' (s : Set K)) := LinearIndepOn.id_image (LinearIndependent.map' li K.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    rw [e, ← coe_image] at l1
    have l2 : LinearIndependent X.E fun (a : s.image Subtype.val) (q : X.F ⧸ V.toSubgroup) => q.out • a.1 := by
      refine .of_comp (LinearMap.funLeft X.E X.E (QuotientGroup.mk : X.F → _)) ?_
      convert FixedPoints.linearIndependent_smul_of_linearIndependent X.F X.E l1 using 0
      refine iff_of_eq (congrArg (fun v : s.image Subtype.val → X.F → X.E => LinearIndependent X.E v) (_root_.funext fun a => _root_.funext fun g => ?_))
      obtain ⟨b, -, hb⟩ := mem_image.1 a.2
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
      change (g : X.F ⧸ V.toSubgroup).out • a.1 = g • a.1
      rw [hu, mul_smul, ← hb]
      exact congrArg _ (b.2 u)
    simpa [card_image_of_injective _ Subtype.val_injective] using l2.fintype_card_le_finrank).trans_lt Cardinal.natCast_lt_aleph0)
  have : Module.Finite X.k⟮X.x⟯ K := .trans L K
  have : IsScalarTower X.k L X.E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower X.k X.k⟮X.x⟯ K := .of_algebraMap_eq fun _ => rfl
  refine ⟨K.restrictScalars X.k, fun a => ⟨fun o γ m => o ⟨γ, m⟩, fun o γ => o γ γ.2⟩, (?_ : Algebra.EssFiniteType X.k K), (?_ : Algebra.trdeg X.k K = 1)⟩
  · have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := X.k) (Set.finite_singleton X.x))
    exact .comp _ X.k⟮X.x⟯ _
  · have := IsLocalization.isAlgebraic (RatFunc X.k) (nonZeroDivisors X.k[X])
    have := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap X.k⟮X.x⟯ K).injective
    rw [← trdeg_add_eq X.k X.k⟮X.x⟯, trdeg_eq_zero (A := K), add_zero, ← (RatFunc.algEquivOfTranscendental _ ht).trdeg_eq, ← trdeg_add_eq X.k X.k[X], trdeg_eq_zero (R := X.k[X])]
    simp
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coordinate_isAlgebraic_and_action_hypothesis (ok : IsUnramifiedOrdinaryGenusOne X) : ∀ y ∈ ({X.x, X.x⁻¹} : Set X.E), groupActionHypothesis X.k X.F y ∧ Algebra.IsAlgebraic X.k⟮y⟯ X.E ∧ subsetConditionOverSubfield X.k⟮y⟯ {a | ∀ γ : X.F, γ • a = a} := by
  obtain ⟨-, -, ho, hx, dx, -, ⟨L, fd, hL⟩, st, -⟩ := ok
  have t : Transcendental X.k X.x := fun a => by
    obtain ⟨c, e⟩ := p1_con (k := X.k) fun W h => h.2 _ a
    simp [e] at dx
  have H : groupActionHypothesis X.k X.F X.x := ⟨t, ho, fun γ => hx γ trivial, st⟩
  have H' : groupActionHypothesis X.k X.F X.x⁻¹ := ⟨fun a => t (IsAlgebraic.inv_iff.1 a), ho, fun γ => by rw [smul_inv'', H.2.2.1], st⟩
  have e : X.k⟮X.x⁻¹⟯ = X.k⟮X.x⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self _ _))) (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _)))
  have d : subsetConditionOverSubfield X.k⟮X.x⟯ {a | ∀ γ : X.F, γ • a = a} := (p1_D L).imp fun d r g m => r g fun i => (hL _).2 fun γ _ => m i γ
  have d' : subsetConditionOverSubfield X.k⟮X.x⁻¹⟯ {a | ∀ γ : X.F, γ • a = a} := by rwa [e]
  have : Algebra.IsAlgebraic L X.E := ⟨fun a => IsIntegral.isAlgebraic (by
    have := (stabilizer X.F a).quotient_finite_of_isOpen (ho a)
    have := Fintype.ofFinite (X.F ⧸ stabilizer X.F a)
    let f : Polynomial X.E := ∏ q : X.F ⧸ stabilizer X.F a, (Polynomial.X - Polynomial.C (q.out • a))
    have s : ∀ γ : X.F, γ • f = f := fun γ => by
      rw [Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm γ) _ _ fun q => by rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C, p1_out fun _ => id]; rfl
    obtain ⟨g, u, -, v⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap L X.E) (p := f)
      ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, (hL _).2 fun γ _ => by rw [← Polynomial.coeff_smul, s]⟩, rfl⟩) (Polynomial.monic_prod_X_sub_C _ _)
    refine ⟨g, v, ?_⟩
    rw [← Polynomial.eval_map, u, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : X.F) : X.F ⧸ stabilizer X.F a)) (by rw [p1_mk fun _ => id]; simp))⟩
  have : Algebra.IsAlgebraic X.k⟮X.x⟯ X.E := .trans _ L _
  have : Algebra.IsAlgebraic X.k⟮X.x⁻¹⟯ X.E := by rwa [e]
  rintro y (rfl | rfl)
  exacts [⟨H, ‹_›, d⟩, ⟨H', ‹_›, d'⟩]
theorem valuation_eq_one_iff_mem_and_inv_mem₇ {E : Type} [Field E] {W : ValuationSubring E} {a : E} (a0 : a ≠ 0) : W.valuation a = 1 ↔ a ∈ W ∧ a⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0)), le_antisymm_iff]
theorem valuation_eq_of_extendsImageOnConstants {W : ValuationSubring X.E} {s s' : X.E} (h : X.IsParameterAtPlace W s) (h' : X.IsParameterAtPlace W s') : W.valuation s' = W.valuation s := le_antisymm (h.2.2.2 _ h'.2.2.1) (h'.2.2.2 _ h.2.2.1)
theorem exists_place_in_each_orbit (V : Subgroup X.F) {I : Type} {S : I → ValuationSubring X.E} (h : PlacesInDistinctOrbits X V S) : ∃ (Q : Type) (W : Q → ValuationSubring X.E) (ι : I → Q), W ∘ ι = S ∧ PlacesInDistinctOrbits X V W ∧ ∀ U, ¬ PlaceCondition X V W U := by
  let R : Setoid {W : ValuationSubring X.E // IsPlaceTrivialOnConstants X.k W} := (orbitRel V (ValuationSubring X.E)).comap Subtype.val
  let ι : I → Quotient R := fun i => ⟦⟨S i, (h i).1⟩⟧
  have j : Function.Injective ι := fun i j e => let ⟨γ, o⟩ := Quotient.exact e; ((h j).2 i γ γ.2 o).symm
  let T := Function.extend ι (fun i => (⟨S i, (h i).1⟩ : {W // IsPlaceTrivialOnConstants X.k W})) Quotient.out
  have t : ∀ q, ⟦T q⟧ = q := fun q => by
    by_cases c : ∃ i, ι i = q
    · obtain ⟨i, rfl⟩ := c
      exact congrArg _ (j.extend_apply _ _ i)
    · exact (congrArg _ (Function.extend_apply' _ _ _ c)).trans q.out_eq
  refine ⟨_, fun q => T q, ι, funext fun i => congrArg Subtype.val (j.extend_apply _ _ i), fun q => ⟨(T q).2, fun q' γ m e => ?_⟩, fun U ⟨u, o⟩ => ?_⟩
  · rw [← t q, ← t q']
    exact (Quotient.sound (s := R) (a := T q') (b := T q) ⟨⟨γ, m⟩, e⟩).symm
  · obtain ⟨γ, e⟩ := Quotient.exact (t ⟦⟨U, u⟩⟧).symm
    exact o _ γ γ.2 e
variable [Fact p.Prime] (ok : IsUnramifiedOrdinaryGenusOne X)
include ok
theorem exists_dense_zpowers : ∃ γ : X.F, Dense (Subgroup.zpowers γ : Set X.F) := by
  obtain ⟨γ, l, -, h⟩ := p2_grp (k := ZMod p) (n := 1) ((ok.2.2.2.2.2.2.2.2 ⊤).1.trans (pow_one p).symm)
  refine ⟨γ 0, dense_iff_inter_open.2 fun O o ⟨g, m⟩ => ?_⟩
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul g)) (by simpa using m)
  obtain ⟨e, he⟩ := ok.2.1 N.toOpenSubgroup
  have : (Subgroup.zpowers (γ 0).1).map (QuotientGroup.mk' N.toSubgroup) = ⊤ := by_contra fun t => by
    obtain ⟨φ, a, b⟩ := HyperbolicCurves.gr_char (IsPGroup.of_card (G := X.F ⧸ N.toSubgroup) he) t
    refine b (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have := h (fun y => (φ y.1).toAdd) (by simp) (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)).comp fun y => (φ y).toAdd) ⟨x, trivial⟩
    simpa [show φ (γ 0).1 = 1 from a ⟨_, Subgroup.mem_zpowers _, rfl⟩] using this
  obtain ⟨z, a, b⟩ := this.ge (Subgroup.mem_top (g : X.F ⧸ N.toSubgroup))
  exact ⟨z, by simpa using n (QuotientGroup.eq.1 b.symm), a⟩
theorem place_local_properties {W : ValuationSubring X.E} (h : IsPlaceTrivialOnConstants X.k W) : (∃ s, X.IsParameterAtPlace W s) ∧ (∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) ∧ (∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) ∧ ∀ a b, ∃ a', X.IsFixedBySubgroup₆ ⊤ a' ∧ (a - a') / b ∈ W := by
  obtain ⟨y, u, m⟩ : ∃ y ∈ ({X.x, X.x⁻¹} : Set X.E), y ∈ W := by simpa using W.mem_or_inv_mem X.x
  obtain ⟨H, _, d⟩ := coordinate_isAlgebraic_and_action_hypothesis ok y u
  obtain ⟨s, v⟩ : ∃ s, X.IsParameterAtPlace W s := (p1_uni p H h m d).imp fun s u => ⟨h, fun γ _ => u.1 γ, u.2⟩
  refine ⟨⟨s, v⟩, fun a => place_exists_residue y h, fun a a0 => ?_, fun a b => (p1_dense p H h m a b).imp fun s u => ⟨fun γ _ => u.1 γ, u.2⟩⟩
  obtain ⟨r, l⟩ := p2_loc v fun a => place_exists_residue y h
  obtain ⟨i, f⟩ := p1_arc y a h v.2.2.1
  obtain ⟨j, g⟩ := p1_arc y a⁻¹ h v.2.2.1
  exact (exists_valuation_eq_zpow_uniformizer l a0 (mul_comm a _ ▸ f i le_rfl) (mul_comm a⁻¹ _ ▸ g j le_rfl)).imp fun n e s' v' => by rw [e, valuation_eq_of_extendsImageOnConstants v v']
variable (V : OpenSubgroup X.F)
theorem exists_function_with_two_principal_parts (U : Fin 2 → ValuationSubring X.E) (a : Fin 2 → X.E) (h : ∀ i, X.IsFixedBySubgroup₆ V (a i)) :
    ∃ c : Fin 2 → X.k, c ≠ 0 ∧ ∃ φ, X.IsFixedBySubgroup₆ V φ ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → φ - ∑ i, c i • (if ∃ γ ∈ V.toSubgroup, W = γ • U i then a i else 0) ∈ W := by
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have : ∀ y ∈ ({X.x, X.x⁻¹} : Set X.E), ∀ i, ∃ φ, (∀ γ : V.toSubgroup, γ • φ = φ) ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → y ∈ W → φ - (if ∃ γ ∈ V.toSubgroup, W = γ • U i then a i else 0) ∈ W := fun y u i => by
    obtain ⟨H, _, d⟩ := coordinate_isAlgebraic_and_action_hypothesis ok y u
    refine exists_invariant_principal_parts p (p1_sub H V.toSubgroup) (p1_fs (p1_fin p H d) V.isOpen) _ {U i} fun W => ⟨fun γ => ?_, fun γ => if_congr (p2_orb γ.2 W) rfl rfl, ?_⟩
    · split_ifs
      exacts [h i γ γ.2, smul_zero _]
    · split_ifs with o
      · obtain ⟨γ, m, rfl⟩ := o
        exact .inr ⟨⟨γ⁻¹, inv_mem m⟩, Finset.mem_singleton.2 (inv_smul_smul γ _)⟩
      · exact .inl (zero_mem _)
  choose φ u v using this X.x (by simp)
  choose φ' u' v' using this X.x⁻¹ (by simp)
  obtain ⟨H, _, -⟩ := coordinate_isAlgebraic_and_action_hypothesis ok X.x (by simp)
  choose j hj using fun i => eventually_pow_mul_mem_regularWhereRegularSubring (k := X.k) (x := X.x) (a := φ i - φ' i) fun W w m m' => by simpa using sub_mem (v i W w m) (v' i W w m')
  obtain ⟨J, hJ⟩ := Finite.exists_le j
  obtain ⟨c, c0, b, ⟨b1, b2⟩, b', ⟨-, b2'⟩, s⟩ := (ok.2.2.2.2.2.2.2.2 V).2 (fun i => φ i - φ' i) J fun i => ⟨fun γ m => by
    rw [smul_mul', smul_pow', H.2.2.1, smul_sub, show γ • φ i = _ from u i ⟨γ, m⟩, show γ • φ' i = _ from u' i ⟨γ, m⟩], p1_int.2 (hj i J (hJ i))⟩
  refine ⟨c, c0, ∑ i, c i • φ i - b, fun γ m => ?_, fun W q => (W.mem_or_inv_mem X.x).elim (fun m => ?_) fun m => ?_⟩
  · simp only [smul_sub, b1 γ m, Finset.smul_sum, smul_comm γ, show ∀ i, γ • φ i = _ from fun i => u i ⟨γ, m⟩]
  · convert sub_mem (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (place_algebraMap_mem q (c i)) (v i W q m)) (p1_R.1 (p1_int.1 b2) W q m) using 1
    simp only [← Algebra.smul_def, smul_sub, Finset.sum_sub_distrib]; ring
  · convert add_mem (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (place_algebraMap_mem q (c i)) (v' i W q m)) (p1_R.1 (p1_int.1 b2') W q m) using 1
    simp only [← Algebra.smul_def, smul_sub, Finset.sum_sub_distrib] at s ⊢
    linear_combination -s
variable {V} in
theorem level_degree_zero_and_riemannRoch {t : X.E} (tM : t ∈ X.M ⊤) (t0 : t ≠ 0) {Q : Type} {W : Q → ValuationSubring X.E} (ds : PlacesInDistinctOrbits X V W) (cov : ∀ U, ¬ PlaceCondition X V W U) {s : Q → X.E} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q)) :
    (∀ q, (W q).valuation (t / X.d (s q)) = 1) ∧ (∀ a, X.IsFixedBySubgroup₆ V a → a ≠ 0 → (∃ A : Q →₀ ℤ, ∀ q, HasOrderAt₂ X (W q) a (A q)) ∧ ∀ A : Q →₀ ℤ, (∀ q, HasOrderAt₂ X (W q) a (A q)) → A.degree = 0) ∧
      ∀ D : Q →₀ ℤ, 0 < D.degree → finrank X.k (Submodule.span X.k {a | X.IsFixedBySubgroup₆ V a ∧ ∀ q, a * s q ^ D q ∈ W q}) = D.degree := by
  obtain ⟨K, hK, _, td⟩ := exists_fixed_function_field_trdeg_one V ok
  choose r hL using fun q => p2_loc (pa q) (place_local_properties ok (ds q).1).2.1
  have fK : ∀ a, X.IsFixedBySubgroup₆ ⊤ a → a ∈ K := fun a o => (hK _).2 fun γ _ => o γ trivial
  have dK : ∀ a ∈ K, X.d a ∈ K := fun a o => (hK _).2 fun γ u => by rw [← ok.2.2.2.2.2.1, (hK _).1 o γ u]
  have hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap X.k X.E c := fun a m o => p1_con fun U u => by_contra fun n =>
    cov U ⟨u, fun q γ g e => n (e ▸ (p2_mem ((hK a).1 m) g).2 (o q))⟩
  obtain ⟨⟨f, f1, rfl⟩, tW⟩ := tM
  obtain ⟨fi, ng, pp, tz⟩ := principalPartsGlobal_of_residue_sum hL p td (fun q => fK _ (pa q).2.1) (fK _ ok.2.2.2.1) ok.2.2.2.2.1 dK hc (div_mem (dK _ (fK _ f1)) (fK _ f1)) t0 (fun q => tW _ _ (pa q)) fun y z a m b n => by
    obtain ⟨c, c0, φ, u, v⟩ := exists_function_with_two_principal_parts ok V ![W y, W z] ![a, b] (Fin.forall_fin_two.2 ⟨(hK a).1 m, (hK b).1 n⟩)
    have w : ∀ q q', (∃ γ ∈ V.toSubgroup, W q = γ • W q') ↔ q = q' := fun q q' => ⟨fun ⟨γ, g, e⟩ => ((ds q').2 q γ g e.symm).symm, fun e => ⟨1, one_mem _, by rw [e, one_smul]⟩⟩
    refine ⟨c 0, c 1, not_and_or.1 fun o => c0 (funext (Fin.forall_fin_two.2 o)), φ, (hK φ).2 u, fun q => ?_⟩
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w, Pi.add_apply, Pi.smul_apply, Pi.single_apply] using v _ (ds q).1
  have dv : ∀ a ∈ K, a ≠ 0 → ∃ A : Q →₀ ℤ, ∀ q, HasOrderAt₂ X (W q) a (A q) := fun a m a0 => by
    choose e he using fun q => (place_local_properties ok (ds q).1).2.2.1 a a0
    refine ⟨.ofSupportFinite (fun q => if a ∈ W q ∧ a⁻¹ ∈ W q then 0 else e q) (((fi a m).union (fi _ (inv_mem m))).subset fun q o => not_and_or.1 fun c => o (if_pos c)), fun q => ?_⟩
    change HasOrderAt₂ X _ _ (ite _ _ _)
    split_ifs with c
    exacts [fun _ _ => by rw [zpow_zero, (valuation_eq_one_iff_mem_and_inv_mem₇ a0).2 c], he q]
  refine ⟨fun q => (((W q).valuation_le_one_iff _).2 (tW _ _ (pa q))).eq_of_not_lt fun l => tz q ?_, fun a m a0 => ⟨dv a ((hK a).2 m) a0, fun A e => degree_principal_divisor_eq_zero hL hc ng pp ((hK a).2 m) a0 fun q => e q _ (pa q)⟩,
    fun D l => ?_⟩
  · rw [← (W q).valuation_le_one_iff, ← div_eq_inv_mul, map_div₀]
    exact div_le_one_of_le₀ ((pa q).2.2.2 _ l) zero_le
  rw [← finrank_riemannRochSpace_of_degree_pos hL hc ng pp (fun a m a0 => (dv a m a0).imp fun A e q => e q _ (pa q)) l, ← (riemannRochSpaceOfDivisor K hL D).span_eq]
  exact congrArg (fun T : Set X.E => (finrank X.k (Submodule.span X.k T) : ℤ)) (Set.ext fun a => and_congr_left' (hK a).symm)
omit ok [Fact p.Prime] in
theorem l0_holds : L0 := by
  intro p X t hp _ ok tM t0
  have := Fact.mk hp
  refine ⟨fun U u => ?_, fun a => p1_con, exists_dense_zpowers ok, fun V => ⟨fun a a0 m => ?_, fun n S d h => ?_⟩⟩
  · obtain ⟨a, b, c, d⟩ := place_local_properties ok u
    refine ⟨a, fun s h => ?_, b, c, fun a b _ => d a b⟩
    obtain ⟨Q, W, ι, e, ds, cov⟩ := exists_place_in_each_orbit (⊤ : OpenSubgroup X.F).toSubgroup (S := fun _ : Unit => U) fun _ => ⟨u, fun _ _ _ _ => rfl⟩
    obtain rfl : W (ι ()) = U := congrFun e ()
    choose σ pa using fun q => (place_local_properties ok (ds q).1).1
    have := (level_degree_zero_and_riemannRoch ok tM t0 ds cov (s := Function.update σ (ι ()) s) fun q => by
      by_cases c : q = ι ()
      · rwa [c, Function.update_self]
      · rw [Function.update_of_ne c]; exact pa q).1 (ι ())
    rwa [Function.update_self] at this
  · obtain ⟨Q, W, -, -, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup (I := Empty) (S := nofun) nofun
    choose s pa using fun q => (place_local_properties ok (ds q).1).1
    obtain ⟨A, e⟩ := ((level_degree_zero_and_riemannRoch ok tM t0 ds cov pa).2.1 a m a0).1
    let j := A.support.equivFin.symm
    refine ⟨_, fun i => W (j i), fun i => A (j i), fun i => ⟨(ds _).1, fun i' γ g o => j.injective (Subtype.ext ((ds _).2 _ γ g o))⟩, m, fun i => e _, fun U ⟨u, o⟩ => by_contra fun n => cov U ⟨u, ?_⟩⟩
    rintro q γ g rfl
    have : A q = 0 := by_contra fun z => o (j.symm ⟨q, Finsupp.mem_support_iff.2 z⟩) γ g (by simp)
    rw [valuation_eq_one_iff_mem_and_inv_mem₇ a0, p2_mem m g, p2_mem (fun δ i => by rw [smul_inv'', m δ i]) g, ← valuation_eq_one_iff_mem_and_inv_mem₇ a0, e q _ (pa q), this, zpow_zero] at n
    exact n rfl
  obtain ⟨Q, W, ι, rfl, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup h
  choose s pa using fun q => (place_local_properties ok (ds q).1).1
  obtain ⟨-, dg, rr⟩ := level_degree_zero_and_riemannRoch ok tM t0 ds cov pa
  have j : Function.Injective ι := fun i i' e => (h i).2 i' 1 (one_mem _) (by simp [e])
  let D : Q →₀ ℤ := ∑ i, .single (ι i) (d i)
  have D1 : ∀ i, D (ι i) = d i := fun i => by simp [D, Finsupp.single_apply, j.eq_iff]
  have D2 : ∀ q, (∃ i, ι i = q) ∨ D q = 0 ∧ PlaceCondition X V (W ∘ ι) (W q) := fun q => (em _).imp_right fun n =>
    ⟨by simp [D, not_exists.1 n], (ds q).1, fun i γ g e => n ⟨i, (ds _).2 _ γ g e⟩⟩
  have D3 : ∑ i, d i = D.degree := by simp [D]
  refine ⟨fun a ⟨m, u, v⟩ => ?_, fun l => ?_⟩
  · obtain rfl | a0 := eq_or_ne a 0
    · refine Finset.sum_eq_zero fun i _ => absurd (u i _ (pa _)).symm ?_
      rw [map_zero]
      exact zpow_ne_zero _ ((map_ne_zero _).2 (p2_loc (pa _) (place_local_properties ok (ds _).1).2.1).choose_spec.ne)
    refine D3 ▸ (dg a m a0).2 D fun q => ?_
    obtain ⟨i, rfl⟩ | ⟨z, o⟩ := D2 q
    exacts [D1 i ▸ u i, fun _ _ => by rw [z, zpow_zero, v _ o]]
  rw [D3, ← rr D (D3 ▸ l)]
  refine congrArg (fun T : Set X.E => (finrank X.k (Submodule.span X.k T) : ℤ)) (Set.ext fun a => and_congr_right fun m => ⟨fun ⟨u, v⟩ q => ?_, fun u => ⟨fun i s' v => ?_, fun U ⟨v, o⟩ => by_contra fun n => cov U ⟨v, ?_⟩⟩⟩)
  · obtain ⟨i, rfl⟩ | ⟨z, o⟩ := D2 q
    exacts [D1 i ▸ u i _ (pa _), by simpa [z] using v _ o]
  · have := u (ι i)
    rwa [← ValuationSubring.valuation_le_one_iff, map_mul, map_zpow₀, D1, ← valuation_eq_of_extendsImageOnConstants (pa _) v, ← map_zpow₀, ← map_mul, ValuationSubring.valuation_le_one_iff] at this
  · rintro q γ g rfl
    obtain ⟨i, rfl⟩ | ⟨z, -⟩ := D2 q
    exacts [o i γ g rfl, n ((p2_mem m g).2 (by simpa [z] using u q))]
end ProPGrothendieck.CurveTowers.A.H
