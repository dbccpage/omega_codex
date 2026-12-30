import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.BoundedMonicPolynomials
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.FieldOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open IntermediateField ProPGrothendieck.MarkedExtensions₂.M
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)
theorem map_mem_maxProPUnramifiedKernel₂ {p : ℕ} [Fact p.Prime] {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
    (h : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K' V → IsPlaceTrivialOnConstants K V) (r : Ge L' →* Ge L) (hc : Continuous r) (hr : ∀ s x, (r s).1 x = s.1 x) {u} (o : u ∈ MaxProPUnramifiedKernel L' ∅ p) : r u ∈ MaxProPUnramifiedKernel L ∅ p := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, h3⟩, h4⟩ =>
    Subgroup.mem_sInf.1 o (U.comap r) ⟨h1.comap r, h2.preimage hc, ?_, fun V a _ s b => h4 V (h V a) id _ fun x y => hr s x ▸ b x y⟩
  obtain ⟨i, -, k⟩ := (Nat.dvd_prime_pow Fact.out).1 (h3 ▸ U.relIndex_dvd_index_of_normal r.range)
  exact ⟨i, (U.index_comap r).trans k⟩
section
variable {κ F : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] {C : IntermediateField κ F}
omit [CharZero κ] [IsAlgClosed F] in
theorem exists_galois_eq_ringAut (s : RingAut F) (h : ∀ z ∈ C, s z = z) : ∃ g : Ge C, ∀ z, g.1 z = s z :=
  ⟨⟨.ofRingEquiv (f := s) fun z => h z.1 z.2, (mem_Ge_iff_fixes_algebraic C _).2 fun x a => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one κ x (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible a.isIntegral))
    exact h _ (C.algebraMap_mem c)⟩, fun _ => rfl⟩
omit [IsAlgClosed κ] in
theorem mem_closed_subgroup_of_fixes_via_galois [Algebra.IsAlgebraic C F] (U : Subgroup (Ge C)) (c : IsClosed (U : Set (Ge C))) (w : Ge C) (h : ∀ z, (∀ u ∈ U, u.1 z = z) → w.1 z = z) : w ∈ U := by
  have := isGalois_of_isAlgClosed_of_charZero C
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨U.map (Ge C).subtype, (isClosed_Ge C).isClosedMap_subtype_val _ c⟩ : ClosedSubgroup (F ≃ₐ[C] F))
  exact (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (e.le fun z => h z.1 fun u m => (mem_fixedField_iff _ _).1 z.2 _ ⟨u, m, rfl⟩)
omit [IsAlgClosed κ] [IsAlgClosed F] in
theorem exists_primitive_element_finset (x : F) [Algebra.IsAlgebraic κ⟮x⟯ F] (S : Finset F) : ∃ z ∈ adjoin κ (insert x (S : Set F)), (S : Set F) ⊆ κ⟮x, z⟯ := by
  have : FiniteDimensional κ⟮x⟯ (adjoin κ⟮x⟯ (S : Set F)) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  obtain ⟨z, hz⟩ := Field.exists_primitive_element κ⟮x⟯ (adjoin κ⟮x⟯ (S : Set F))
  have f : adjoin κ⟮x⟯ (S : Set F) = κ⟮x⟯⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, (adjoin_adjoin_left κ {x} (S : Set F)).le z.2, fun u m => ?_⟩
  rw [← adjoin_simple_adjoin_simple]
  exact f.le (subset_adjoin _ _ m)
omit [CharZero κ] [IsAlgClosed κ] [IsAlgClosed F] in
theorem exists_transcendental_isAlgebraic_adjoin₂ (cv : Cv C ∅) : ∃ x ∈ C, Transcendental κ x ∧ Algebra.IsAlgebraic κ⟮x⟯ F := by
  have := cv.2.2.2.1
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero : Algebra.trdeg κ C ≠ 0)).transcendental
  have n : Transcendental κ t.1 := fun a => ht (isAlgebraic_iff.2 a)
  have e : Algebra.trdeg κ F = 1 := by rw [← trdeg_add_eq κ C, cv.2.1, trdeg_eq_zero, add_zero]
  have b := (algebraicIndependent_unique_type_iff (x := fun _ : Unit => t.1)).2 n |>.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [e])
  exact ⟨t, t.2, n, Set.range_const (ι := Unit) (c := t.1) ▸ b.isAlgebraic_field⟩
omit [IsAlgClosed κ] in
theorem exists_finite_level_generating_proP_quotient (q : ℕ) [hq : Fact q.Prime] [Algebra.IsAlgebraic ℚ κ] (cv : Cv C ∅) : ∃ S : Finset F, ∀ D : Subgroup (Ge C), IsClosed (D : Set (Ge C)) →
    (∀ g, ∃ n : Ge C, (∀ z ∈ S, n.1 z = z) ∧ g * n ∈ D) → ∀ g, ∃ d ∈ D, d⁻¹ * g ∈ MaxProPUnramifiedKernel C ∅ q := by
  have := cv.2.2.2.1
  have : IsAlgClosed (algebraicClosure κ F) := IsAlgClosure.isAlgClosed κ
  have : CharZero (algebraicClosure κ F) := charZero_of_injective_algebraMap (algebraMap κ _).injective
  have : Algebra.IsAlgebraic ℚ (algebraicClosure κ F) := .trans ℚ κ _
  obtain ⟨⟨n, hn⟩, -⟩ := geometricGroup_comparison q κ F C ∅ cv
  obtain ⟨Q, _, _, _, _, a, b, h, pre, hc, hs, hk⟩ := ProSigmaSurfaceGroups.exists_proP_surface_quotient_ker_NuS {q} cv ⟨(IsAlgClosed.lift : algebraicClosure κ F →ₐ[ℚ] PadicAlgCl q).toRingHom⟩ hn
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hq.1] at hk
  have qt : IsStableUnramifiedProPQuotient C ∅ q h := ⟨hc, hs, hk.ge, hk ▸ normal_map_Nu C ∅ q⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt C qt
  have : Pf Q := {}
  have := compactSpace_Ge C
  have : Finite {l : Q →* Multiplicative (ZMod q) // IsLocallyConstant l} :=
    Finite.of_injective (fun l => (l.1 ∘ a, l.1 ∘ b)) fun l m e => Subtype.ext
      ((pre.2 _ (fun r i j => (Nat.prime_dvd_prime_iff_eq i hq.1).1 (by simpa using j)) (m.1 ∘ a) (m.1 ∘ b) (by simp [rel])).unique
        ⟨l.2, congrArg Prod.fst e, congrArg Prod.snd e⟩ ⟨m.2, rfl, rfl⟩)
  obtain ⟨W, w1, w2⟩ := (mem_nhds_subtype _ _ _).1 (((isOpen_iInter_of_finite fun l : {l : Q →* Multiplicative (ZMod q) // IsLocallyConstant l} => l.2.isOpen_fiber 1).preimage hc).mem_nhds
    (show (1 : Ge C) ∈ _ by simp))
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 w1
  refine ⟨S, fun D cl H g => ?_⟩
  have dn := (CuspidalExtension.finite_quotients_auxiliary_lemma_holds q Q (fun U => by
    obtain ⟨M, -, -, ⟨e, he⟩, hM⟩ := exists_open_normal_prime_pow_index_subset_of_quotient C qt U U.isOpen U.one_mem
    exact exists_eq_pow_of_dvd_prime_pow hq.1 (he ▸ Subgroup.index_dvd_of_le hM)) (D.map h)).1 fun l i j => MonoidHom.ext (hs.forall.2 fun g => by
    obtain ⟨n, m, e⟩ := H g
    have := j _ ⟨_, e, rfl⟩
    rwa [map_mul, map_mul, show l (h n) = 1 from Set.mem_iInter.1 (w2 (hS _ m)) ⟨l, i⟩, mul_one] at this)
  obtain ⟨d, m, e⟩ := (cl.isCompact.image hc).isClosed.closure_subset (dn (h g))
  exact ⟨d, m, hk.le (by simp [e])⟩
theorem gauss_inertia_mem_maxProPUnramifiedKernel (q : ℕ) [hq : Fact q.Prime] [Algebra.IsAlgebraic C F] {x : F} (ht : Transcendental κ x) [Algebra.IsAlgebraic κ⟮x⟯ F] {O : ValuationSubring κ} {R : ValuationSubring F} (g : LiesOverGaussPoint O x R)
    (s : (q : κ)⁻¹ ∈ O) (w : Ge C) (i : IsInertiaMap R w.1) : w ∈ MaxProPUnramifiedKernel C ∅ q := Subgroup.mem_sInf.2 fun U ⟨_, o, ⟨e, he⟩, _⟩ => mem_closed_subgroup_of_fixes_via_galois U (U.isClosed_of_isOpen o) w fun z m => by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap κ _).injective
  refine eq_of_tame_inertia_pow_apply_eq (K := κ) R w.1.toRingEquiv (fun a => w.1.commutes (algebraMap κ C a)) i (fun y => ((gaussPoints_holds κ _ x ht O).2 R g).2.2 y (Algebra.IsAlgebraic.isAlgebraic y)) (n := q ^ e) ?_ ?_
  · have a := (R.valuation_le_one_iff _).2 ((g.1 _).2 s)
    have b : R.valuation (q : F) ≠ 0 := by simpa using hq.out.ne_zero
    rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 b)] at a
    rw [Nat.cast_pow, map_pow, le_antisymm ((R.valuation_le_one_iff _).2 (natCast_mem R q)) a, one_pow]
  · refine Eq.trans ?_ (m _ (he ▸ U.pow_index_mem w))
    exact (DFunLike.congr_fun (map_pow ((MulSemiringAction.toRingAut (F ≃ₐ[C] F) F).comp (Ge C).subtype) w _) z).symm
theorem decomposition_surjective_at_gauss_points (q : ℕ) [Fact q.Prime] [Algebra.IsAlgebraic ℚ κ] (cv : Cv C ∅) {x : F} (hx : x ∈ C) (ht : Transcendental κ x) [Algebra.IsAlgebraic κ⟮x⟯ F] : ∃ c : Finset κ,
    ∀ (O : ValuationSubring κ) R, (c : Set κ) ⊆ O → LiesOverGaussPoint O x R → ∀ g : Ge C, ∃ d : Ge C, PreservesValuationSubring₃ d.1 R ∧ d⁻¹ * g ∈ MaxProPUnramifiedKernel C ∅ q := by
  classical
  have := cv.2.2.2.1
  obtain ⟨S, hS⟩ := exists_finite_level_generating_proP_quotient q cv
  obtain ⟨t, e⟩ := cv.1
  obtain ⟨z, -, hz⟩ := exists_primitive_element_finset (κ := κ) x (S ∪ t)
  rw [Finset.coe_union, Set.union_subset_iff, ← adjoin_le_iff (S := (t : Set F)), e] at hz
  obtain ⟨c, hc⟩ := exists_finset_gaussPoint_unique_on_adjoin gaussPoints_holds (powerBasisAtGaussPoints_of_gaussPoints gaussPoints_holds irreducibilitySpreadsOut_holds) ht (Algebra.IsAlgebraic.isAlgebraic z)
  refine ⟨c, fun O R s gs => hS
      { carrier := {d | PreservesValuationSubring₃ d.1 R}
        one_mem' := fun z => Iff.rfl
        mul_mem' := fun a b z => (a _).trans (b z)
        inv_mem' := fun {d} a z => (a _).symm.trans (iff_of_eq (congrArg (· ∈ R) (d.1.apply_symm_apply z))) } ?_ fun g => ?_⟩
  · refine ⟨isOpen_iff_mem_nhds.2 fun d m => ?_⟩
    obtain ⟨z, m⟩ := not_forall.1 m
    filter_upwards [((isOpen_stabilizer_algEquiv C z).preimage (continuous_subtype_val.comp (continuous_const_mul d⁻¹))).mem_nhds (show d ∈ _ by simp)] with u a b
    exact m (((d.1.apply_symm_apply _).symm.trans (congrArg d.1 a) : u.1 z = d.1 z) ▸ b z)
  · have g' : LiesOverGaussPoint O x (R.comap (g.1 : F →+* F)) := by
      have k : ∀ a, g.1 (algebraMap κ F a) = algebraMap κ F a := fun a => g.1.commutes (algebraMap κ C a)
      refine ⟨fun a => ?_, fun a m => (SurfaceActionWeightCriterion.valuation_map_eq_one_iff (e := (g.1 : F →+* F)) (V := R) (fun _ => Iff.rfl) _).1 ?_⟩
      · rw [ValuationSubring.mem_comap, RingHom.coe_coe, k, gs.1]
      · rw [RingHom.coe_coe, map_sub, k, show g.1 x = x from g.1.commutes ⟨x, hx⟩]
        exact gs.2 a m
    have : Algebra.IsAlgebraic κ⟮x, z⟯ F := SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure C fun m => (algebraicClosure κ⟮x, z⟯ F).algebraMap_mem ⟨m, hz.2 m.2⟩
    have := isGalois_of_isAlgClosed_of_charZero κ⟮x, z⟯
    obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := κ⟮x, z⟯) R (R.comap (g.1 : F →+* F)) (SetLike.ext fun u : κ⟮x, z⟯ => ⟨hc O _ _ s gs g' u u.2, hc O _ _ s g' gs u u.2⟩)
    obtain ⟨n, hn⟩ := exists_galois_eq_ringAut (C := C) γ.toRingEquiv fun u m => γ.commutes ⟨u, hz.2 m⟩
    exact ⟨n, fun u m => (hn u).trans (γ.commutes ⟨u, hz.1 m⟩), fun u => (iff_of_eq (congrArg (g.1 · ∈ R) (hn u))).trans (hγ u)⟩
end
theorem uniformApprox_holds : CurveUnramifiedAlmostEverywhere := by
  intro q _ K κ F _ _ _ _ _ _ _ _ C _ cv
  classical
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let _ : Algebra K F := ((algebraMap κ F).comp (algebraMap K κ)).toAlgebra
  have : IsScalarTower K κ F := .of_algebraMap_eq fun _ => rfl
  have := cv.2.2.2.1
  obtain ⟨x, hx, ht, _⟩ := exists_transcendental_isAlgebraic_adjoin₂ cv
  obtain ⟨c, hc⟩ := decomposition_surjective_at_gauss_points q cv hx ht
  obtain ⟨t, e⟩ := cv.1
  obtain ⟨y, hy, xy⟩ := exists_primitive_element_finset (κ := κ) x t
  replace hy : y ∈ C := (adjoin_le_iff.2 (Set.insert_subset hx (e ▸ subset_adjoin _ _))) hy
  rw [← adjoin_le_iff, e] at xy
  obtain ⟨c', hc'⟩ := powerBasisAtGaussPoints_of_gaussPoints gaussPoints_holds irreducibilitySpreadsOut_holds κ F x ht y (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨{⟨x, hx⟩, ⟨y, hy⟩}, insert (q : κ)⁻¹ (c ∪ c'), fun O a s m hi as fx l hl u v uv => ?_⟩
  rw [Finset.coe_insert, Finset.coe_union, Set.insert_subset_iff, Set.union_subset_iff] at m
  have ax : a x = x := fx ⟨x, hx⟩ (by simp)
  have ay : a y = y := fx ⟨y, hy⟩ (by simp)
  obtain ⟨R, gs⟩ := (gaussPoints_holds κ F x ht O).1
  clear fx e t
  obtain ⟨t, e, rfl⟩ : ∃ t : Finset F, (t : Set F) = {x, y} ∧ adjoin κ (t : Set F) = C :=
    ⟨{x, y}, by simp, by simpa using le_antisymm (adjoin_le_iff.2 (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))) xy⟩
  let E := adjoin K (t : Set F)
  have : Algebra.IsAlgebraic E F := SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure (adjoin κ (t : Set F)) fun z => (adjoin_le_iff (T := (algebraicClosure E F).toSubfield.toIntermediateField fun b : κ =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) b).algebraMap (A := F)).tower_top E))).2 (fun w h => (algebraicClosure E F).algebraMap_mem ⟨w, subset_adjoin _ _ h⟩) z.2
  have := isGalois_of_isAlgClosed_of_charZero E
  obtain ⟨ρ, ρ', c1, c2, e1, e2⟩ := AbsoluteGenusZero.geometric_group_eq_of_algebraic_constants (k := K) (k' := κ) (t := t) (M := E) rfl
  have pl : ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants κ V := fun V => and_congr_right fun _ => forall_congr' fun x => imp_congr_left (SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base x).symm
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R ((adjoin κ (t : Set F)).toSubfield.toIntermediateField (K := E) fun z =>
      (adjoin_le_iff (T := (adjoin κ (t : Set F)).restrictScalars K)).2 (subset_adjoin κ _) z.2)
    (AlgEquiv.ofRingEquiv (f := a) fun z => ringEquiv_fixes_adjoin_of_fixes_generators a _ (fun b : K => (as _).trans (congrArg _ (s.commutes b))) (by rw [e]; rintro _ (rfl | rfl) <;> assumption) z.1 z.2)
    fun w b => valuation_sub_lt_one_of_isInertiaMap_adjoin gaussPoints_holds ht gs (hc' O R m.2.2 gs).2 (hc' O R m.2.2 gs).1 a s as hi ax ay w (xy b)
  obtain ⟨g, hg⟩ := exists_galois_eq_ringAut (C := adjoin κ (t : Set F)) (a⁻¹ * (τ : RingAut F)) fun z h => (congrArg a.symm (t2 z h)).trans (a.symm_apply_apply z)
  replace hg (z) : τ z = a (g.1 z) := by rw [hg]; exact (a.apply_symm_apply _).symm
  obtain ⟨d, hd, n⟩ := hc O R m.2.1 gs (g⁻¹ * u * g⁻¹⁻¹)
  obtain ⟨n', n1, n2⟩ := (normal_map_Nu E ∅ q).conj_mem _ ⟨_, map_mem_maxProPUnramifiedKernel₂ (fun V => (pl V).2) ρ c1 e1 n, rfl⟩ τ
  have k : ∀ z, (v * (ρ' n')⁻¹).1 (τ z) = τ (d.1 z) := fun z => by
    obtain ⟨z, rfl⟩ := (d⁻¹ * (g⁻¹ * u * g⁻¹⁻¹)).1.surjective z
    have : (ρ' n').1 (τ z) = τ ((d⁻¹ * (g⁻¹ * u * g⁻¹⁻¹)).1 z) := by
      rw [e2, show n'.1 = _ from n2, ← e1]
      exact congrArg (fun w => τ ((ρ _).1 w)) (τ.symm_apply_apply z)
    rw [← this]
    simp [hg, uv]
  have i := gauss_inertia_mem_maxProPUnramifiedKernel q ht gs m.1 (d⁻¹ * (v * (ρ' n')⁻¹)) fun w b => by
    obtain ⟨z, rfl⟩ := τ.surjective w
    have zm := (MarkedExtensions₂.B.apply_mem_iff_of_valuation_sub_pow_lt_one one_ne_zero (by simpa using t1) z).1 b
    have j := @SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp _ _ R d.1.toRingEquiv hd
    refine j.1 ?_
    rw [map_sub, show d.1.toRingEquiv ((d⁻¹ * (v * (ρ' n')⁻¹)).1 (τ z)) = τ (d.1 z) from (d.1.apply_symm_apply _).trans (k z), ← sub_sub_sub_cancel_right _ _ (d.1.toRingEquiv z), ← map_sub]
    exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) (j.2 (t1 z zm))
  have a1 := hl.2.2 _ (mul_mem i (map_mem_maxProPUnramifiedKernel₂ (fun V => (pl V).1) ρ' c2 e2 n1))
  have a2 := hl.2.2 _ n
  rw [mul_assoc, inv_mul_cancel_right, hl.2.1] at a1
  rw [hl.2.1, conj_invariant_of_hasTopPowerWeightCofinally hl] at a2
  exact add_left_cancel (a1.trans a2.symm)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
