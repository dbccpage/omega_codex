import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.FiniteNormalLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FamilyConstruction

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField ProPGrothendieck.NodalCurveReduction ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Classical
variable {K Ω k Ψ : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field k] [CharZero k] [IsAlgClosed k] [Field Ψ] [Algebra k Ψ]
  {O : ValuationSubring K} {π : K → k}
theorem exists_residue_ratFunc_eq_algebraMap (hπ : NodalCurveReduction.IsResidueMap₂ O π) {M : CoordinatisedFunctionField K} (Φ : NodalCurveReduction.Fa O π M (fun _ : Unit => 0) fun _ => 1) (v : Φ.V) (u : RatFunc K) (m : algebraMap _ M.F u ∈ Φ.R v) :
    ∃ u', Φ.r v (algebraMap _ M.F u) = algebraMap (RatFunc k) _ u' := by
  rcases eq_or_ne u 0 with rfl | n
  · exact ⟨0, by rw [map_zero, map_zero, (Φ.rs v).zero]⟩
  obtain ⟨a, a0, w, w0, g⟩ := hπ.g0_scale 0 one_ne_zero n
  obtain ⟨g1, g2⟩ := ((gaussValueGroupApproximation_holds K k O π hπ M _ _ _ Φ fun _ => one_ne_zero).2.2.2 v _ _).1 g
  rw [map_mul, algebraMap_ratFunc_C_eq_const₂] at g1 g2
  have h := ((Φ.rs v).div m g1 (by rw [g2]; exact (_root_.map_ne_zero _).2 w0)).1
  rw [div_mul_cancel_right₀ ((_root_.map_ne_zero _).2 n), ← map_inv₀] at h
  refine ⟨RatFunc.C (π a⁻¹) * w, ?_⟩
  rw [map_mul, algebraMap_ratFunc_C_eq_const₂, ← g2, ← Φ.cs v _ (((Φ.ga v).1 _).1 h), ← (Φ.rs v).mul _ h _ g1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ a0, map_one, one_mul]
theorem residue_automorphism_lift_and_inertia_trivial (hπ : NodalCurveReduction.IsResidueMap₂ O π) {x z : Ω} (n : Transcendental K x) [Algebra.IsAlgebraic K⟮x⟯ Ω] {B : Finset K} (hB : ∀ b ∈ B, b ∈ O) (hI : Set.InjOn π B) {R : ValuationSubring Ω} {r : Ω → Ψ}
    (hR : LiesOverGaussPoint O x R) (hr : NodalCurveReduction.IsResidueMap₂ R r) (hc : ∀ a ∈ O, r (algebraMap K Ω a) = algebraMap k Ψ (π a)) (m : z ∈ R)
    (hz : ∀ P : ValuationSubring Ω, P ≠ ⊤ → (∀ a, algebraMap K Ω a ∈ P) → (∀ b ∈ B, P.valuation (x - algebraMap K Ω b) = 1) → ∀ γ : Ω ≃ₐ[K] Ω, γ x = x → CurveFamilyReduction.Ine γ P → γ z = z)
    (σ : Ψ ≃ₐ[k] Ψ) (e : σ (r x) = r x) : (∃ s : Ω ≃ₐ[K] Ω, s x = x ∧ ∀ n, σ^[n] (r z) = r (s^[n] z)) ∧
      ∀ V : ValuationSubring Ψ, V ≠ ⊤ → (∀ a, algebraMap k Ψ a ∈ V) → (∀ a ∈ insert 0 (B.image π), V.valuation (r x - algebraMap k Ψ a) = 1) → CurveFamilyReduction.Ine σ V → σ (r z) = r z := by
  have : CharZero Ψ := charZero_of_injective_algebraMap (algebraMap k Ψ).injective
  obtain ⟨M, i, L, et⟩ := HyperbolicCurves.exists_finiteNormalLevel_et B (MulAction.stabilizer _ z) n ⟨{z}, fun γ _ h => h z (by simp)⟩ hz
  obtain rfl := L.hx
  obtain ⟨f, rfl⟩ := L.fix z fun γ h => h
  obtain ⟨Φ⟩ := gaussFamilyFirstStatement_holds K k O π hπ M Unit (fun _ => 0) (fun _ => 1) fun _ => one_ne_zero
  obtain ⟨hs, hv⟩ := openImage_v_one_holds K k O π hπ M B Φ hB hI et
  have h1 : ∀ R', LiesOverGaussPoint O (i M.x) R' → ∃ v, Φ.R v = R'.comap i := fun R' h =>
    (Φ.all () (R'.comap i) ((ga_zero_one_iff_gs O M _).2 ((gs_map_iff (e := (i : M.F →+* Ω)) (fun _ => Iff.rfl) i.commutes O M.x).1 h))).exists.imp fun _ h => h.2
  obtain ⟨v, h2⟩ := h1 R hR
  have h3 : ∀ f, (i : M.F →+* Ω) f ∈ R ↔ f ∈ Φ.R v := fun f => h2 ▸ Iff.rfl
  have kp : ∀ s : Ω ≃ₐ[K] Ω, s (i M.x) = i M.x → ∃ θ : M.F ≃+* M.F, (∀ f, i (θ f) = s (i f)) ∧ ∀ f, θ f ∈ Φ.R v ↔ f ∈ Φ.R v := fun s h => by
    obtain ⟨θ, -, t⟩ := L.res s h
    obtain ⟨w, o⟩ := h1 (R.comap (s : Ω →+* Ω)) ((gs_map_iff (e := (s : Ω →+* Ω)) (fun _ => Iff.rfl) s.commutes O _).1 (by rwa [RingHom.coe_coe, h]))
    refine ⟨θ, t, fun f => ?_⟩
    rw [← h3, RingHom.coe_coe, t, Subsingleton.elim v w, o]
    rfl
  obtain ⟨j, ji, hj⟩ := CurveFamilyReduction.exists_integral_residueField_hom (Φ.rs v) hr h3 L.int
  simp only [RingHom.coe_coe] at hj h3
  have jc : ∀ a, j ((Φ.F v).κ a) = algebraMap k Ψ a := fun a => by
    obtain ⟨a, h, rfl⟩ := hπ.sur a
    rw [← Φ.cs v a h, hj _ (((Φ.ga v).1 a).2 h), i.commutes, hc a h]
  have jx : j (Φ.F v).x = r (i M.x) := by
    rw [← hj _ ((h3 _).1 ((R.valuation_le_one_iff _).1 (by simpa using (hR.2 0 O.zero_mem).le))), ← Φ.tx v]
    simp
  let _ : Algebra M.F Ω := (i : M.F →+* Ω).toAlgebra
  let _ : Algebra (RatFunc K) Ω := ((i : M.F →+* Ω).comp (algebraMap (RatFunc K) M.F)).toAlgebra
  have : IsScalarTower (RatFunc K) M.F Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K (RatFunc K) Ω := .of_algebraMap_eq fun a => (i.commutes a).symm.trans (congrArg i (IsScalarTower.algebraMap_apply K (RatFunc K) M.F a))
  have : Algebra.IsIntegral M.F Ω := ⟨L.int⟩
  have : Algebra.IsAlgebraic (RatFunc K) Ω := .trans _ M.F _
  have := (isGalois_and_compactSpace_of_isAlgClosed (RatFunc K) Ω).1
  let S := (Φ.R v).toSubring.map (i : M.F →+* Ω)
  have l : S ≤ R.toSubring := by
    rintro _ ⟨g, o, rfl⟩
    exact (h3 g).2 o
  let φ : S →+* Ψ := hr.hom.comp (Subring.inclusion l)
  obtain ⟨s, hs⟩ := SurfaceActionLimitTower.A.homs_conjugate_of_agree_on_invariants (K := RatFunc K) S (by
    rintro s _ ⟨g, o, rfl⟩
    obtain ⟨θ, t, q⟩ := kp (s.restrictScalars K) (s.commutes RatFunc.X)
    exact ⟨θ g, (q g).2 o, t g⟩) φ ((σ : Ψ →+* Ψ).comp φ) (by
    rintro ⟨_, g, o, rfl⟩ h
    obtain ⟨u, q⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := RatFunc K) _).2 h
    obtain rfl : algebraMap _ M.F u = g := i.toRingHom.injective q
    obtain ⟨u', w⟩ := exists_residue_ratFunc_eq_algebraMap hπ Φ v u o
    change σ (r (i _)) = r (i _)
    rw [← hj _ o, w]
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors k[X]) (j := ((σ : Ψ →+* Ψ).comp j).comp (algebraMap (RatFunc k) _)) (k := j.comp (algebraMap (RatFunc k) _))
      (Polynomial.ringHom_ext (fun a => ?_) ?_)) u'
    · simp [algebraMap_ratFunc_C_eq_const₂, jc]
    · rw [← jx] at e
      simpa [CoordinatisedFunctionField.x] using e)
  obtain ⟨θ, t, q⟩ := kp (s.restrictScalars K) (s.commutes RatFunc.X)
  replace hs : ∀ g ∈ Φ.R v, σ (r (i g)) = r (i (θ g)) := fun g o => (hs ⟨_, g, o, rfl⟩).trans (congrArg r (t g).symm)
  rw [h3] at m
  refine ⟨⟨s.restrictScalars K, s.commutes RatFunc.X, fun n => ?_⟩, fun V a b c d => ?_⟩
  · clear hz L
    induction n generalizing f with
    | zero => rfl
    | succ n h => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hs f m, h _ ((q f).2 m), t]
  obtain ⟨τ, hτ⟩ := exists_residueField_equiv_of_mem_iff θ (Φ.rs v) (Φ.rs v) q
  have w : ∀ y, j (τ y) = σ (j y) := fun y => by
    obtain ⟨g, o, rfl⟩ := (Φ.rs v).sur y
    rw [hτ g o, hj _ o, hj _ ((q g).2 o), hs g o]
  let P : (Φ.F v).FunctionFieldPlace := ⟨V.comap j, fun a => show j _ ∈ V from jc a ▸ b a, fun e => a (top_unique fun y _ => CurveFamilyReduction.mem_of_isIntegral_of_range_le ji (fun f => (e.ge (ValuationSubring.mem_top f) : f ∈ V.comap j)) y)⟩
  have xm : (Φ.F v).x ∈ P.1 := show j _ ∈ V from jx ▸ (V.valuation_le_one_iff _).1 (by simpa using (c 0 (by simp)).le)
  have lt := valuation_sub_ev_lt_one P xm
  have := eq_one_of_fixes_place_of_uniformizer (x := (Φ.F v).x) (fun y => ⟨Φ.F v, .id _ _, y, rfl, rfl, (hv v).2.2⟩) P _ (fun o => by
    have := (valuation_map_lt_one_iff_of_mem_iff₂ (e := j) (V := V) (U := P.1) (fun _ => Iff.rfl) _).2 lt
    rw [map_sub, jx, jc, c _ o] at this
    exact this.false) lt τ (fun a => j.injective (by rw [w, jc, σ.commutes])) (j.injective (by rw [w, jx, e])) fun y o => show j _ ∈ V by
      rw [w]
      simpa using add_mem ((V.valuation_le_one_iff _).1 (d _ o).le) o
  rw [← hj f m, ← w, this]
  rfl
omit [CharZero K] [IsAlgClosed K] [IsAlgClosed Ω] in
theorem valuation_aeval_eq_one_iff_forall_valuation_sub {V : ValuationSubring Ω} (c : ∀ a, algebraMap K Ω a ∈ V) (t : Ω) (B : Finset K) :
    (V.comap (algebraMap K⟮t⟯ Ω)).valuation (aeval (AdjoinSimple.gen K t) (pb B)) = 1 ↔ ∀ b ∈ B, V.valuation (t - algebraMap K Ω b) = 1 := by
  rw [(valuation_comap_isEquiv _ V).eq_one_iff_eq_one, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, pb, map_prod, map_prod]
  simp only [map_sub, aeval_X, aeval_C]
  by_cases m : t ∈ V
  · exact Finset.prod_eq_one_iff_of_le_one' fun b _ => (V.valuation_le_one_iff _).2 (sub_mem m (c b))
  · exact Finset.prod_eq_one_iff_of_one_le' fun b _ => (not_le.1 fun h => m (by simpa using add_mem ((V.valuation_le_one_iff _).1 h) (c b))).le
omit [CharZero K] [IsAlgClosed Ω] in
theorem exists_algebraMap_eq_of_isAlgebraic₂ {y : Ω} (h : IsAlgebraic K y) : ∃ a, algebraMap K Ω a = y :=
  mem_bot.1 ((eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K Ω)).le (mem_algebraicClosure_iff.2 h))
omit [CharZero K] [IsAlgClosed Ω] in
theorem exists_geometric_coe_eq_of_apply_eq {t : Ω} (γ : Ω ≃ₐ[K] Ω) (h : γ t = t) : ∃ s : ProPGrothendieck.Ge K⟮t⟯, ⇑s.1 = γ :=
  ⟨⟨.ofRingEquiv (f := γ.toRingEquiv) fun x => ringEquiv_fixes_adjoin_of_fixes_generators _ {t} γ.commutes (by rintro _ rfl; exact h) x x.2, (mem_Ge_iff_fixes_algebraic ..).2 fun y a => by
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic₂ a
    exact γ.commutes c⟩, rfl⟩
omit [IsAlgClosed K] in
theorem exists_pow_fixes_of_fixed_maxProPUnramifiedKernel (p : ℕ) (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (C) {z : Ω} (h : ∀ s ∈ MaxProPUnramifiedKernel L C p, s.1 z = z) : ∃ e, ∀ s : ProPGrothendieck.Ge L, (s ^ p ^ e).1 z = z := by
  have := compactSpace_Ge L
  obtain ⟨T, t⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (((isOpen_stabilizer_algEquiv L z).preimage (continuous_subtype_val (p := (· ∈ ProPGrothendieck.Ge L)))).isClosed_compl.isCompact)
    (fun U : {U : Subgroup (ProPGrothendieck.Ge L) | U.Normal ∧ IsOpen (U : Set (ProPGrothendieck.Ge L)) ∧ (∃ e, U.index = p ^ e) ∧ ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : ProPGrothendieck.Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U} =>
      (U.1 : Set (ProPGrothendieck.Ge L))) (fun U => U.1.isClosed_of_isOpen U.2.2.1)
    (Set.eq_empty_of_forall_notMem fun s m => m.1 (h s (Subgroup.mem_sInf.2 fun U u => Set.mem_iInter.1 m.2 ⟨U, u⟩)))
  refine ⟨∑ U ∈ T, U.2.2.2.1.choose, fun s => by_contra fun n => (t.le ⟨n, Set.mem_iInter₂.2 fun U u => ?_⟩ :)⟩
  have := U.2.1
  rw [← Finset.add_sum_erase _ _ u, pow_add, pow_mul, ← U.2.2.2.1.choose_spec]
  exact pow_mem (U.1.pow_index_mem s) _
theorem g3_holds : G3 := by
  rintro p _ K Ω _ _ _ _ _ t B - - n al _ _ k Ψ _ _ _ _ _ _ B₀ - - - a₀ O π - _ _ hπ hB bij ⟨b, hb⟩ R r hR hr rfl hc _ ⟨z, ⟨hz, m⟩, rfl⟩ _ ⟨σ, o, rfl⟩
  replace hz : ∀ s ∈ MaxProPUnramifiedKernel K⟮t⟯ _ p, s.1 z = z := fun s u => hz _ ⟨s, u, rfl⟩
  obtain ⟨e, he⟩ := exists_pow_fixes_of_fixed_maxProPUnramifiedKernel p _ _ hz
  have tm : t ∈ R := (R.valuation_le_one_iff _).1 (by simpa using (hR.2 0 O.zero_mem).le)
  have rx : r (t - algebraMap K Ω b) = r t - algebraMap k Ψ (π b) := by rw [hr.sub tm ((hR.1 b).2 (hB b hb)), hc b (hB b hb)]
  have ps : ∀ c ∈ B, π (c - b) = π c - π b := fun c u => hπ.sub (hB c u) (hB b hb)
  have : Algebra.IsAlgebraic K⟮t - algebraMap K Ω b⟯ Ω := hs_alg (adjoin_simple_le_iff.2 (by simpa using add_mem (mem_adjoin_simple_self K (t - algebraMap K Ω b)) (IntermediateField.algebraMap_mem _ b)) : K⟮t⟯ ≤ _)
  have fx : ∀ γ : Ω ≃ₐ[K] Ω, γ (t - algebraMap K Ω b) = t - algebraMap K Ω b → γ t = t := fun γ h => by rwa [map_sub, γ.commutes, sub_left_inj] at h
  have H := fun σ : ProPGrothendieck.Ge k⟮r t⟯ => residue_automorphism_lift_and_inertia_trivial hπ (x := t - algebraMap K Ω b) (fun a => n (by simpa using a.add (isAlgebraic_algebraMap b))) (B := B.image (· - b))
    (Finset.forall_mem_image.2 fun c u => sub_mem (hB c u) (hB b hb)) (by
      rw [Finset.coe_image]
      rintro _ ⟨c, u, rfl⟩ _ ⟨d, v, rfl⟩ h
      rw [ps c u, ps d v, sub_left_inj] at h
      rw [bij.2.1 u v h]) ⟨hR.1, fun a u => by rw [sub_sub, ← map_add, hR.2 _ (add_mem (hB b hb) u)]⟩ hr hc m (fun P u v w γ g i => by
      obtain ⟨s, q⟩ := exists_geometric_coe_eq_of_apply_eq γ (fx γ g)
      rw [← q] at i ⊢
      refine hz s (Subgroup.mem_sInf.2 fun U h => h.2.2.2 P ⟨u, fun y a => let ⟨a, e⟩ := exists_algebraMap_eq_of_isAlgebraic₂ a; e ▸ v a⟩ (· ((valuation_aeval_eq_one_iff_forall_valuation_sub v t B).2 fun c l => ?_)) s i)
      simpa using w _ (Finset.mem_image_of_mem _ l)) (σ.1.restrictScalars k) (by rw [rx, map_sub, AlgEquiv.commutes]; exact congrArg (· - _) (σ.1.commutes (AdjoinSimple.gen k _)))
  have := compactSpace_Ge k⟮r t⟯
  let Z := MulAction.stabilizer (ProPGrothendieck.Ge k⟮r t⟯) (r z)
  have op : IsOpen (Z : Set (ProPGrothendieck.Ge k⟮r t⟯)) := (isOpen_stabilizer_algEquiv _ _).preimage continuous_subtype_val
  have := Z.quotient_finite_of_isOpen op
  have := Z.finiteIndex_of_finite_quotient
  refine Z.normalCore_le (Subgroup.mem_sInf.1 o _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Z.normalCore_isClosed (Z.isClosed_of_isOpen op)),
    IsPGroup.iff_card.1 fun y => ?_, (klI _ _).2 fun j u g => ?_⟩)
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨e, (QuotientGroup.eq_one_iff _).2 fun g => ?_⟩
    obtain ⟨s, u, v⟩ := (H (g * y * g⁻¹)).1
    obtain ⟨s, q⟩ := exists_geometric_coe_eq_of_apply_eq s (fx s u)
    have := v (p ^ e)
    rw [← q, ← AlgEquiv.coe_pow s.1, ← Subgroup.coe_pow, he] at this
    rw [← conj_pow]
    change ((g * y * g⁻¹).1 ^ p ^ e) (r z) = r z
    rwa [AlgEquiv.coe_pow]
  obtain ⟨V, v, w, i⟩ := klS (u := g * j * g⁻¹) g.1 rfl u
  have c := fun a => v.2 _ (isAlgebraic_algebraMap a)
  replace w := (valuation_aeval_eq_one_iff_forall_valuation_sub c _ _).1 (not_not.1 w)
  refine (H (g * j * g⁻¹)).2 V v.1 c (Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, Finset.forall_mem_image.2 (Finset.forall_mem_image.2 fun d l => ?_)⟩) i
  · simpa [rx] using w _ (bij.1 hb)
  · simpa [rx, ps d l] using w _ (bij.1 l)
theorem g3_of (_ : NormalClosedSubgroupCover) (_ : G2) : G3 := g3_holds
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
