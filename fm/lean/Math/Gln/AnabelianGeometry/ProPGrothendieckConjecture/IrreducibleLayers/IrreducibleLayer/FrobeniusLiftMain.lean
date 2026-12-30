import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FrobeniusLift

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap gaussPoints_holds gaussPoint_valuation_algebraMap_lt_one_iff)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
theorem rc_core (du : DiscHasNoDegreePCover) (sd : GeometricMapExtendsByFrobenius) {p : ℕ} [Fact p.Prime] {k Ω B : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {x z : Ω} [Algebra.IsAlgebraic k⟮x⟯ Ω] [IsAlgClosed Ω]
    [Group B] [TopologicalSpace B] [Pf B] (ρ : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →ₜ* B) (ht : Transcendental k x) (pp : ∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e)
    {c : Finset k} {L : IntermediateField ℚ k} [Algebra.IsAlgebraic L k] {l : ℕ} {O : ValuationSubring k} {R : ValuationSubring Ω} (hl : l.Prime) (l1 : O.valuation l < 1)
    (l2 : ∀ a ∈ L, a ∈ O → ∃ m : ℕ, O.valuation (a - m) < 1) (cO : (c : Set k) ⊆ O) (gs : LiesOverGaussPoint O x R) (p1 : O.valuation p = 1)
    (dn : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, ∃ d : Ω ≃ₐ[k⟮x⟯] Ω, SurfaceActionWeightCriterion.PreservesValuationSubring₃ d R ∧ d⁻¹ * g ∈ ρ.toMonoidHom.ker.map (Subgroup.subtype _)) (zi : IsIntegral (Subring.closure (insert x (algebraMap k Ω '' O))) z)
    (un : ∀ W : ValuationSubring Ω, x ∈ W → (∀ a ∈ c, algebraMap k Ω a ∈ W ∧ W.valuation (x - algebraMap k Ω a) = 1) → z ∈ W ∧ (∀ g : Ω ≃ₐ[k⟮x⟯] Ω, W.valuation (g z - z) < 1 → g z = z) ∧
      (IsPlaceTrivialOnConstants k W → ∀ s, IsInertiaMap W s.1 → ρ s = 1)) (S : Finset Ω) : ∃ s : RingAut Ω, (∀ y ∈ S, s y = y) ∧ (∀ a ∈ L, s (algebraMap k Ω a) = algebraMap k Ω a) ∧
      ∀ a, (∀ g g', (∀ y, g'.1 (s y) = s (g.1 y)) → ρ g' * a = a * ρ g) → IsWeightedBase p ρ.toMonoidHom.range a := by
  classical
  obtain ⟨f0, s, σ, n, n0, s1, s2, s3, s4, s5⟩ := rc_fr ht gs hl l1 l2 (insert z S)
  refine ⟨s, fun y m => s2 y (Finset.mem_insert_of_mem m), fun a m => (s3 a).trans (congrArg _ (σ.commutes ⟨a, m⟩)), fun b hb => ?_⟩
  replace s2 := s2 z (Finset.mem_insert_self _ _)
  have : IsAlgClosure k⟮x⟯ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨K, E, D, _, _, _, _, _, _, _, π, i, r, p0, p2, p3, p4, p5, p6, -, p8, -⟩ := MarkedExtensions₂.M.decompositionGroupResidueField_holds k⟮x⟯ Ω R
  have := Fact.mk hl
  let j : O →+* R := ((algebraMap k Ω).comp O.subtype).codRestrict R fun a => (gs.1 _).2 a.2
  have pj : ∀ a : O, π (j a) = 0 ↔ O.valuation a < 1 := fun a => (p2 _).trans (gaussPoint_valuation_algebraMap_lt_one_iff gs _)
  have : CharP E l := (CharP.charP_iff_prime_eq_zero hl).2 (by simpa using (pj l).2 l1)
  have := IsAlgClosure.isAlgClosed K (K := E)
  let _ := ZMod.algebra E l
  let _ : Algebra (GaloisField l n) E := (IsAlgClosed.lift : GaloisField l n →ₐ[ZMod l] E).toRingHom.toAlgebra
  obtain ⟨φ, hφ⟩ := rc_red π p0 p2 s s4
  let τ : R := ⟨x, (R.valuation_le_one_iff _).1 (by simpa using (gs.2 0 (zero_mem _)).le)⟩
  obtain ⟨u1, u2, -⟩ := un R τ.2 fun a m => ⟨(gs.1 a).2 (cO m), gs.2 a (cO m)⟩
  have kp := fun d => (p4 _).1 ⟨d, rfl⟩
  have cs : ∀ a, π (j a) = 0 ∨ IsOfFinOrder (π (j a)) := fun a => (MarkedExtensions₂.B.exists_pow_prime_pow_eq_iff_zero_or_isOfFinOrder hl _).1 ((f0 a a.2).imp fun m u => ⟨u.1, by
    have := (pj (a - a ^ l ^ m)).2 u.2
    rwa [map_sub, map_sub, map_pow, map_pow, sub_eq_zero, eq_comm] at this⟩)
  have mu : ∀ y, y = 0 ∨ IsOfFinOrder y → ∃ a, π (j a) = y := by
    rintro y (rfl | u)
    · exact ⟨0, by simp⟩
    obtain ⟨y, u', rfl⟩ := p8 y u
    obtain ⟨n, n0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 u'
    obtain ⟨w, v⟩ := MarkedExtensions₂.exists_eq_algebraMap_mul_of_pow_eq_pow (k := k) n0 (x := y.1) (y := 1) (by simpa using congrArg Subtype.val u) one_ne_zero
    rw [mul_one] at v
    exact ⟨⟨w, (gs.1 w).1 (v ▸ y.2)⟩, congrArg π (Subtype.ext v.symm)⟩
  have nz : ∀ a, π (τ - j a) ≠ 0 := fun a e => ((p2 _).1 e).ne (gs.2 a a.2)
  have kM : ∀ M : Subfield E, π τ ∈ M → (∀ y, IsOfFinOrder y → y ∈ M) → ∀ a, algebraMap K E a ∈ M := fun M a b y => by
    obtain ⟨y, ⟨u, v⟩, e⟩ := (p3 _).1 ⟨y, rfl⟩
    obtain ⟨w, o, q⟩ := MarkedExtensions₂.M.gm_ind gaussPoints_holds ht gs (z := x) (fun u m o => ⟨C ⟨u, by simpa using m⟩, fun i => by rw [coeff_C]; split_ifs; exacts [o, zero_mem _], by simp⟩)
      ((M.toSubring.comap π).map R.subtype) (fun c m => ⟨j ⟨c, m⟩, (cs _).elim (fun e => show π _ ∈ M from e ▸ zero_mem M) (b _), rfl⟩) ⟨τ, a, rfl⟩ ⟨τ, a, rfl⟩ (fun f e ⟨w, o, q⟩ => by
        obtain ⟨h', e⟩ := MarkedExtensions₂.M.exists_inv_mem_map_eq_inv R π p2 w fun u => ((p2 _).1 u).ne ((congrArg _ q).trans e)
        exact ⟨⟨_, h'⟩, show π _ ∈ M from e ▸ inv_mem o, congrArg (·⁻¹) q⟩) y (by simpa using v ▸ u.2) y.2
    exact e ▸ (Subtype.ext q : w = y) ▸ o
  let D' := (MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z).comap i.toMonoidHom
  have := CuspidalExtension.profinite_of_isClosed_subgroup D' ((Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)).preimage i.continuous)
  let i' : D' →ₜ* MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z := ⟨(i.toMonoidHom.comp D'.subtype).codRestrict _ fun d => d.2, (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have fx : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g x = x ∧ ∀ a, g (algebraMap k Ω a) = algebraMap k Ω a := fun g => ⟨g.commutes (AdjoinSimple.gen k x), (g.restrictScalars k).commutes⟩
  have := rc_sd sd p (GaloisField l n) E B D' (π τ) (π ⟨z, u1⟩) (insert (π τ) (c.attach.image fun a : c => (π (τ - j ⟨a, cO a.2⟩))⁻¹)) (.mk' (fun d => (r d.1).toRingEquiv) fun a b => RingEquiv.ext fun y => by simp)
    (ρ.comp i') φ b (fun e => ((pj p).1 (by simpa using congrArg (algebraMap _ E) e)).ne p1) (fun a => ?_) ?_
    (fun y => ((stabilizer_isOpen_of_isIntegral (K := K) y).preimage (r.continuous.comp continuous_subtype_val)).mem_nhds (by simp)) (fun g => ⟨?_, fun ⟨a, b, e⟩ => ?_⟩) (fun d A m v => ?_)
    (hφ τ τ s1.symm).symm (hφ _ _ s2.symm).symm (fun y u => ?_) fun d => ?_
  · convert this using 1
    refine Subgroup.ext fun b => ⟨?_, fun ⟨d, u⟩ => ⟨_, u⟩⟩
    rintro ⟨g, rfl⟩
    obtain ⟨d, u, t, v, w⟩ := dn g
    obtain ⟨d, rfl⟩ := (p4 d).2 u
    have e : i d = (g * t⁻¹).1 := by rw [Subgroup.coe_mul, Subgroup.coe_inv, show t.1 = _ from w]; simp
    exact ⟨⟨d, show i d ∈ MulAction.stabilizer _ z from e ▸ (g * t⁻¹).2⟩, (congrArg ρ (Subtype.ext e)).trans (by rw [map_mul, map_inv, show ρ t = 1 from v]; simp)⟩
  · have := adjoin.finiteDimensional a.isIntegral
    have : Finite (GaloisField l n)⟮π τ⟯ := Module.finite_of_finite (GaloisField l n)
    obtain ⟨u, v⟩ := mu _ (rc_fin (algebraMap _ E) (AdjoinSimple.gen (GaloisField l n) (π τ)))
    exact nz u (by rw [map_sub, v]; exact sub_self _)
  · let M := algebraicClosure (GaloisField l n)⟮π τ⟯ E
    have : Algebra.IsAlgebraic M E := ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic (R := K) y).ringHom_of_comp_eq ((algebraMap K E).codRestrict M (kM M.toSubfield (M.algebraMap_mem (AdjoinSimple.gen _ _)) fun y u => by
      obtain ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 u
      exact mem_algebraicClosure_iff'.2 (.of_pow a (b ▸ isIntegral_one)))) (RingHom.id E) (RingHom.injective _) rfl⟩
    exact .trans _ M E
  · rintro ⟨d, rfl⟩
    exact ⟨(p6 d τ τ (fx _).1.symm).symm, (p6 d ⟨z, u1⟩ ⟨z, u1⟩ (Eq.symm d.2)).symm, fun y u => (mu y (.inr u)).elim fun a e => e ▸ (p6 d (j a) _ ((fx _).2 _).symm).symm⟩
  · obtain ⟨d, u⟩ := p5 (.ofRingEquiv (f := g) (kM ((g : E →+* E).eqLocusField (.id E)) a e))
    refine ⟨⟨d, u2 _ ((p2 (⟨_, (kp d z).2 u1⟩ - ⟨z, u1⟩)).1 ?_)⟩, congrArg AlgEquiv.toRingEquiv u⟩
    rw [map_sub, p6 d ⟨z, u1⟩ _ rfl, u, sub_eq_zero]; exact b
  · let V := MarkedExtensions₂.M.compositePlace₂ R π p2 A
    have iv : IsInertiaMap V (i d) := by
      rintro _ ⟨y, u, rfl⟩
      exact MarkedExtensions₂.M.compositePlace_valuation_lt_one R π p2 A (⟨_, (kp d y).2 y.2⟩ - y) (by rw [map_sub, p6 d y _ rfl]; exact v _ u)
    have vo : ∀ a, algebraMap k Ω a ∈ V ↔ a ∈ O := fun a => ⟨fun ⟨y, _, e⟩ => (gs.1 a).1 (e ▸ y.2), fun u => ⟨j ⟨a, u⟩, rc_mu A (cs _), rfl⟩⟩
    by_cases h : ∀ a ∈ O, V.valuation (x - algebraMap k Ω a) = 1
    · exact rc_tame ht ⟨vo, h⟩ ρ pp p1 (i' d) iv
    push Not at h
    obtain ⟨a, aO, h⟩ := h
    have xv : x ∈ V := ⟨τ, m (by simp), rfl⟩
    replace h := ((V.valuation_le_one_iff _).2 (sub_mem xv ((vo a).2 aO))).lt_of_ne h
    have vc : ∀ a ∈ c, V.valuation (x - algebraMap k Ω a) = 1 := fun a u => by
      obtain ⟨h', e⟩ := MarkedExtensions₂.M.exists_inv_mem_map_eq_inv R π p2 _ (nz ⟨a, cO u⟩)
      exact (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).2 ⟨((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).1 (gs.2 a (cO u))).1, sub_mem xv ((vo a).2 (cO u)), ⟨_, h'⟩, show π _ ∈ A from e ▸ m
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, u⟩))), rfl⟩
    obtain ⟨t, u, e⟩ := du p k Ω B x z ρ _ O R V a ht pp rfl p1 gs dn (ValuationSubring.ext _ _ vo) aO h zi (un V xv fun a u => ⟨(vo a).2 (cO u), vc a u⟩).2.1 (fun P a' pl o q g w => by
      have kP : ∀ a, algebraMap k Ω a ∈ P := fun a => pl.2 _ (isAlgebraic_algebraMap a)
      obtain ⟨v1, v2, v3⟩ := un P (by simpa using add_mem ((P.valuation_le_one_iff _).1 q.le) (kP a')) fun y u => ⟨kP y, by
        have e : P.valuation (algebraMap k Ω (a' - y)) = 1 := (NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).2 ⟨(_root_.map_ne_zero _).2 (sub_ne_zero.2 (by
          rintro rfl
          have : V.valuation (algebraMap k Ω (a' - a)) < 1 := by rwa [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, vo, _root_.map_eq_zero, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
          exact (V.valuation.map_sub_lt h this).ne (by rw [map_sub (algebraMap k Ω), sub_sub_sub_cancel_right]; exact vc _ u))), kP _, map_inv₀ (algebraMap k Ω) _ ▸ kP _⟩
        refine (P.valuation.map_eq_of_sub_lt ?_).trans e
        rwa [e, map_sub (algebraMap k Ω), sub_sub_sub_cancel_right]⟩
      exact ⟨⟨g, v2 g (w z v1)⟩, v3 pl _ w, rfl⟩) _ iv
    exact (congrArg ρ (Subtype.ext e)).symm.trans u
  · obtain ⟨a, rfl⟩ := mu y (.inr u)
    have m := (gs.1 _).1 (s3 a ▸ (s4 _).2 (j a).2)
    have := (pj (⟨_, m⟩ - a ^ l ^ n)).2 (s5 a a.2)
    rwa [map_sub, map_sub, map_pow, map_pow, sub_eq_zero, hφ (j a) _ (s3 a).symm, ← GaloisField.card l n n0] at this
  · have w : ∀ y, s (i d y) = s y → s (i d (s.symm (s y))) = s y := fun y u => by rwa [s.symm_apply_apply]
    obtain ⟨e, u⟩ := (p4 (.ofRingEquiv (f := s * (i d).toRingEquiv * s⁻¹) fun y => rc_eq (s * (i d).toRingEquiv * s⁻¹ : RingAut Ω) (σ.surjective.forall.2 fun c => s3 c ▸ w _ (congrArg s ((fx _).2 c)))
      (S := {x}) (fun _ (e : _ = x) => (e.trans s1.symm).symm ▸ w x (congrArg s (fx _).1)) y y.2)).2 fun y => (s4 _).trans ((kp d _).trans ((s4 _).symm.trans (iff_of_eq (congrArg _ (s.apply_symm_apply y)))))
    have v : ∀ y, i e (s y) = s (i d y) := fun y => (DFunLike.congr_fun u _).trans (congrArg (fun y => s (i d y)) (s.symm_apply_apply y))
    refine ⟨⟨e, show i e z = z by simpa only [s2] using (v z).trans (congrArg s d.2)⟩, p0.forall.2 fun y => ?_, hb _ _ v⟩
    have a := (kp d y).2 y.2
    exact (congrArg (r e) (hφ y ⟨_, (s4 _).2 y.2⟩ rfl).symm).trans ((p6 e _ ⟨_, (s4 _).2 a⟩ (v y).symm).symm.trans ((hφ ⟨_, a⟩ _ rfl).trans (congrArg φ (p6 d y _ rfl))))
theorem exists_adjoin_simple_eq_adjoin_finset {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (A : Finset Ω) : ∃ z, K⟮z⟯ = adjoin K (A : Set Ω) := by
  have := finiteDimensional_adjoin (K := K) (S := (A : Set Ω)) fun y _ => Algebra.IsIntegral.isIntegral y
  obtain ⟨z, hz⟩ := Field.exists_primitive_element K (adjoin K (A : Set Ω))
  exact ⟨z, by rw [← lift_adjoin_simple, hz, lift_top]⟩
theorem exists_maximal_integralClosure_of_valuation {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (d : Algebra.trdeg k Ω = 1) {W : ValuationSubring Ω} (pl : IsPlaceTrivialOnConstants k W) {A : Set Ω} (h : A ⊆ W) :
    ∃ m : Ideal (integralClosure (Algebra.adjoin k A) Ω), m.IsMaximal ∧ ∀ y, y.1 ∈ W ∧ (W.valuation y.1 < 1 → y ∈ m) := by
  have kP : ∀ a, algebraMap k Ω a ∈ W := fun a => pl.2 _ (isAlgebraic_algebraMap a)
  have a : ∀ y : integralClosure (Algebra.adjoin k A) Ω, y.1 ∈ W := fun ⟨y, g, m, e⟩ => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral W y from isIntegral_subring_of_monic_coeff_mem W.toSubring (m.map (algebraMap _ Ω)) (by rw [eval_map]; exact e) fun n => by
      rw [coeff_map]; exact Algebra.adjoin_le (S := ⟨W.toSubring.toSubsemiring, kP⟩) h (g.coeff n).2)
    exact w.2
  let f := (IsLocalRing.residue W).comp ((integralClosure (Algebra.adjoin k A) Ω).val.toRingHom.codRestrict W a)
  refine ⟨_, RingHom.ker_isMaximal_of_surjective f (IsLocalRing.residue_surjective.forall.2 fun y => ?_), fun y => ⟨a y, fun u => (IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 u)⟩⟩
  obtain ⟨c, e⟩ : ∃ c, W.valuation (y - algebraMap k Ω c) < 1 := by
    by_cases t : IsAlgebraic k y.1
    · obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k y.1 (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible t.isIntegral))
      exact ⟨c, by simp [e]⟩
    by_contra! n
    refine pl.1 (top_unique fun w _ => ?_)
    obtain ⟨c, e⟩ := rc_l1 ((trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k _) t).2.1 w)
    exact e W y.2 fun a _ => ⟨kP a, ((W.valuation_le_one_iff _).2 (sub_mem y.2 (kP a))).antisymm (n a)⟩
  refine ⟨algebraMap k _ c, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((IsLocalRing.residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 e)))).symm⟩
theorem rc_of (fg : CurveCaseImageFinitelyGenerated) (cq : SpecializationOfConstantField) (du : DiscHasNoDegreePCover) (sd : GeometricMapExtendsByFrobenius) : WeightedBaseCurveCase := by
  classical
  intro k Ω B _ _ _ _ _ _ F _ A _ _ _ ρ hk hF un p hp T S d tb pp
  obtain ⟨z1, h1⟩ := fg k Ω B F A ρ hk hF un p d pp
  obtain ⟨⟨x, xF⟩, ht⟩ := (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero)).1
  replace ht : Transcendental k x := fun a => ht (isAlgebraic_iff.2 a)
  replace d : Algebra.trdeg k Ω = 1 := ((MarkedExtensions₂.trdeg_eq_of_isAlgebraic_tower k F Ω).1 ‹_›).symm.trans d
  have al := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self k x) ht).2
  obtain ⟨z0, h0⟩ := exists_adjoin_simple_eq_adjoin_finset (K := k⟮x⟯) A
  obtain ⟨u, um, u0, c2, h2⟩ := rc_int (al.1 z0)
  have le : k⟮x⟯ ≤ F := adjoin_simple_le_iff.2 xF
  have zF : u * z0 ∈ F := mul_mem (le um) ((adjoin_le_iff (T := extendScalars le)).2 (hF ▸ subset_adjoin k _ : (A : Set Ω) ⊆ F) (h0.le (mem_adjoin_simple_self _ _)))
  have fz : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, g (u * z0) = u * z0 → ∀ y : F, g y = y := fun g e y => rc_eq (g : Ω →+* Ω) (g.restrictScalars k).commutes (fun a m => rc_eq (g : Ω →+* Ω) g.commutes (S := {z0})
    (fun _ (o : _ = z0) => o ▸ mul_left_cancel₀ u0 (by rw [← e, map_mul]; exact congrArg (· * _) (g.commutes ⟨u, um⟩).symm)) a (h0.ge (subset_adjoin _ _ m))) y (hF.le y.2)
  generalize u * z0 = z at h2 zF fz
  let i0 : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →* Ω ≃ₐ[F] Ω := .mk' (fun g => .ofRingEquiv (f := g.1.toRingEquiv) (fz _ g.2)) fun _ _ => rfl
  let i : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →ₜ* Ω ≃ₐ[F] Ω := ⟨i0, MarkedExtensions₂.M.continuous_of_stabilizer_mem_nhds_one i0 fun y => ((stabilizer_isOpen_of_isIntegral (K := k⟮x⟯) y).preimage continuous_subtype_val).mem_nhds (by simp)⟩
  have si : Function.Surjective i := fun g => ⟨⟨.ofRingEquiv (f := g.toRingEquiv) fun y => g.commutes ⟨y, le y.2⟩, g.commutes ⟨z, zF⟩⟩, rfl⟩
  have ri : (ρ.comp i).toMonoidHom.range = ρ.toMonoidHom.range := Subgroup.ext fun b => ⟨fun ⟨g, u⟩ => ⟨_, u⟩, fun ⟨g, u⟩ => (si g).elim fun d v => ⟨d, (congrArg ρ v).trans u⟩⟩
  obtain ⟨w, hw⟩ := exists_adjoin_simple_eq_adjoin_finset (K := k⟮x⟯) {z, z1}
  obtain ⟨c3, h3⟩ := MarkedExtensions₂.M.exists_finset_gaussPoint_unique_on_adjoin gaussPoints_holds (MarkedExtensions₂.M.powerBasisAtGaussPoints_of_gaussPoints gaussPoints_holds MarkedExtensions₂.M.irreducibilitySpreadsOut_holds) ht (al.1 w)
  choose c hc using fun y => rc_l1 (al.1 y)
  let Y := insert z (A ∪ ((minpoly k⟮x⟯ z).aroots Ω).toFinset.image fun y => (y - z)⁻¹)
  obtain ⟨l, O, hl, m, l1, l2⟩ := cq k T (insert (p : k)⁻¹ (Y.biUnion c ∪ (c2 ∪ c3))) hk tb
  simp only [Finset.coe_insert, Finset.coe_union, Set.insert_subset_iff, Set.union_subset_iff] at m
  obtain ⟨R, gs⟩ := (gaussPoints_holds k Ω x ht O).1
  have := tb.isAlgebraic_field
  rw [Subtype.range_coe] at this
  have dd : ∀ g : Ω ≃ₐ[k⟮x⟯] Ω, ∃ d : Ω ≃ₐ[k⟮x⟯] Ω, SurfaceActionWeightCriterion.PreservesValuationSubring₃ d R ∧ d z = g z ∧ d z1 = g z1 := fun g => by
    have g' := condition_comap_of_semilinear gs g.toRingEquiv 1 (g.commutes (AdjoinSimple.gen k x)) (g.restrictScalars k).commutes fun _ => Iff.rfl
    have := isGalois_of_isAlgClosed_of_charZero k⟮x⟯⟮w⟯
    obtain ⟨v, hv⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := k⟮x⟯⟮w⟯) R (R.comap (g.toRingEquiv : Ω →+* Ω)) (ValuationSubring.ext _ _ fun y => have := (adjoin_simple_adjoin_simple _ x w).le y.2
      ⟨h3 O _ _ m.2.2.2 gs g' _ this, h3 O _ _ m.2.2.2 g' gs _ this⟩)
    exact ⟨g * v.restrictScalars k⟮x⟯, fun y => hv y, congrArg g (v.commutes ⟨z, hw.ge (subset_adjoin _ _ (by simp))⟩), congrArg g (v.commutes ⟨z1, hw.ge (subset_adjoin _ _ (by simp))⟩)⟩
  have e := h1 ⟨⟨⟨{s | SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R}, fun a b w => (a _).trans (b w)⟩, fun _ => Iff.rfl⟩, fun {s} a w => (a _).symm.trans (congrArg (· ∈ R) (AlgEquiv.apply_symm_apply s w)).to_iff⟩
    (isClosed_iff_nhds.2 fun s h w => by
      obtain ⟨_, ⟨v, a, rfl⟩, b⟩ := h _ (((stabilizer_isOpen_of_isIntegral (K := F) w).leftCoset s).mem_nhds (mem_own_leftCoset _ s))
      exact (congrArg s a : s (v w) = s w) ▸ b w) (si.forall.2 fun g => (dd g).elim fun d u => ⟨i ⟨d, u.2.1.trans g.2⟩, u.1, u.2.2⟩)
  have co := rc_core du sd (p := p) (ρ.comp i) ht (ri ▸ pp) hl l1 l2 m.2.1 gs ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).2 ⟨Nat.cast_ne_zero.2 hp.out.ne_zero, natCast_mem O p, m.1⟩) (fun g => ?_) (h2 O m.2.2.1)
    (fun W xW n => ?_) S
  · obtain ⟨s, s1, s2, s3⟩ := co
    exact ⟨s, s1, fun y o => s2 y (subset_adjoin _ _ o), fun a h => ri ▸ s3 a fun g g' o => h (i g) (i g') o⟩
  · obtain ⟨d, a, b, -⟩ := dd g
    let h : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z := ⟨d⁻¹ * g, d.symm_apply_eq.2 b.symm⟩
    obtain ⟨t, o, q⟩ := e.ge ⟨i h, rfl⟩
    obtain ⟨t, rfl⟩ := si t
    exact ⟨d * t, fun y => (a _).trans (o y), t⁻¹ * h, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact q, by simp [h, mul_assoc]⟩
  have hY : ∀ y ∈ Y, y ∈ W := fun y o => hc y W xW fun a e => n a (Finset.mem_biUnion.2 ⟨y, o, e⟩)
  refine ⟨hY z (Finset.mem_insert_self _ _), fun g o => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 o).resolve_right (not_not.2 (hY _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)))))), fun pl s o => ?_⟩
  · rw [Multiset.mem_toFinset, mem_aroots, aeval_algEquiv]
    exact ⟨minpoly.ne_zero (al.1 z).isIntegral, by simp⟩
  obtain ⟨M, a, b⟩ := exists_maximal_integralClosure_of_valuation d pl (A := A) fun y o => hY y (Finset.mem_insert_of_mem (Finset.mem_union_left _ o))
  exact un M a (i s) fun y v e => (b _).2 (by rw [AddSubgroupClass.coe_sub, e]; exact o _ (b y).1)
end ProPGrothendieck.IR.SingleIrreducibleLayer
