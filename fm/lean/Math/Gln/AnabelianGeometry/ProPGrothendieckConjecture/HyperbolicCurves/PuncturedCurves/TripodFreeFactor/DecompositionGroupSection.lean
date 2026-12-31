import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.ResidueField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.BaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CuspDetection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CoordinateAllLevels

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurveFamilyReduction (Ine)
theorem le_of_comap_le_and_exists_comap_eq {Ω Ω' : Type} [Field Ω] [Field Ω'] {J : Ω →+* Ω'} {R : ValuationSubring Ω'} (t : ∀ a, J a ∈ R) (s : ∀ z ∈ R, ∃ a, R.valuation (z - J a) < 1) :
    (∀ W ≤ R, ∀ W' ≤ R, (∀ a, J a ∈ W → J a ∈ W') → W ≤ W') ∧ ∀ V₀ : ValuationSubring Ω, ∃ W ≤ R, ∀ a, J a ∈ W ↔ a ∈ V₀ := by
  refine ⟨fun W w W' w' h z m => ?_, fun V₀ => ?_⟩
  · obtain ⟨a, e⟩ := s z (w m)
    have k : ∀ W ≤ R, z - J a ∈ W := fun W w => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).elim (· ▸ W.zero_mem) fun n => (W.mem_or_inv_mem _).resolve_right fun o => n (w o)
    simpa using add_mem (k W' w') (h a (by simpa using sub_mem m (k W w)))
  · obtain ⟨r, hr⟩ := CurveFamilyReduction.exists_residue_allPlacesRational R
    obtain ⟨P, hP⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (hr.hom.comp (J.codRestrict R t)) V₀
    obtain ⟨W, hW⟩ := CurveFamilyReduction.exists_composite_valuationSubring₂ hr P
    exact ⟨W, fun z m => ((hW z).1 m).1, fun a => (hW _).trans ((and_iff_right (t a)).trans (hP a))⟩
theorem valuation_lt_one_of_subring_le {Ω : Type} [Field Ω] {R W : ValuationSubring Ω} (h : W ≤ R) {z : Ω} (e : R.valuation z < 1) : W.valuation z < 1 :=
  (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e).imp_right (mt (h ·)))
theorem kp_of_ine {Ω : Type} [Field Ω] {W : ValuationSubring Ω} (τ : Ω →+* Ω) (h : Ine τ W) : SurfaceActionWeightCriterion.PreservesValuationSubring₃ τ W := fun z => u1_st W τ z fun w _ => h w
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
  {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {V : ValuationSubring Ω}
theorem isOpen_subgroup_iff_exists_finset_fixing (U : Subgroup (ProPGrothendieck.Ge L)) : IsOpen (U : Set (ProPGrothendieck.Ge L)) ↔ ∃ S : Finset Ω, ∀ s : ProPGrothendieck.Ge L, (∀ x ∈ S, s.1 x = x) → s ∈ U := by
  refine ⟨fun ⟨W, o, e⟩ => ?_, fun ⟨S, h⟩ => U.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (((isOpen_fixing_finset S).preimage continuous_subtype_val).mem_nhds fun _ _ => rfl) h)⟩
  obtain ⟨S, h⟩ := hs_fin (IsOpen.mem_nhds o (e.ge U.one_mem))
  exact ⟨S, fun s m => e.le (h _ m)⟩
theorem trdeg_algebraicClosure_eq_one (d : Algebra.trdeg K L = 1) : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 := by
  rw [← d, hs_tr, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add]
theorem eq_zero_of_isAlgebraic_of_valuation_lt_one (v : IsPlaceTrivialOnConstants K V) {x : Ω} (a : IsAlgebraic K x) (h : V.valuation x < 1) : x = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 h).resolve_right (· (v.2 _ a.inv))
omit [Algebra.IsAlgebraic L Ω] in
theorem ringHom_eq_on_closure_union {E : Type} [Field E] {S : Set Ω} (φ ψ : Ω →+* E) (a : ∀ f ∈ L, φ f = ψ f) (b : ∀ f ∈ S, φ f = ψ f) {x : Ω} (h : x ∈ Subfield.closure ((L : Set Ω) ∪ S)) : φ x = ψ x :=
  RingHom.eqOn_field_closure (fun f o => o.elim (a f) (b f)) h
theorem transcendental_map_of_pu (d : Algebra.trdeg K L = 1) (h : IsGenericPuncture L C F J M D) {y : Ω} (n : Transcendental K y) : Transcendental Ω (J y) := fun o => by
  obtain ⟨-, x, -, t⟩ := isGenericPuncture_trdeg_and_transcendental h
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField L).trans d) y n
  refine t (IsAlgebraic.restrictScalars Ω (S := algebraicClosure Ω Ω') (IsIntegral.isAlgebraic
    (u1_int (A := K⟮y⟯) (algebraicClosure Ω Ω').toSubfield J (fun a => (Subfield.closure_le (t := (algebraicClosure Ω Ω').toSubfield.comap J)).2 ?_ a.2) x)))
  rintro _ (⟨c, rfl⟩ | rfl)
  · exact mem_algebraicClosure_iff.2 (h.2.1 _ (isAlgebraic_algebraMap c) ▸ isAlgebraic_algebraMap _)
  · exact mem_algebraicClosure_iff.2 o
variable [IsAlgClosed Ω]
theorem exists_valuation_sub_algebraicClosure_lt_one (d : Algebra.trdeg K L = 1) (v : IsPlaceTrivialOnConstants K V) : ∀ x ∈ V, ∃ b, V.valuation (x - algebraMap (algebraicClosure K Ω) Ω b) < 1 := fun _ m =>
  have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  exists_valuation_sub_algebraMap_lt_one (trdeg_algebraicClosure_eq_one d) v.1 (fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2)) m
theorem pl_iff_ne_top_and_mem_of_pu (h : IsGenericPuncture L C F J M D) {P : ValuationSubring Ω'} : IsPlaceTrivialOnConstants F P ↔ P ≠ ⊤ ∧ ∀ a, algebraMap Ω Ω' a ∈ P :=
  and_congr_right' ⟨fun o a => o _ ((isAlgebraic_iff_mem_range_algebraMap h.1 _).2 ⟨a, rfl⟩), fun o z q => let ⟨y, w⟩ := (isAlgebraic_iff_mem_range_algebraMap h.1 z).1 q; w ▸ o y⟩
theorem exists_monoidHom_algEquiv_of_pu (h : IsGenericPuncture L C F J M D) : ∃ ε : ProPGrothendieck.Ge M →* (Ω' ≃ₐ[Ω] Ω'), ∀ u z, ε u z = u.1 z :=
  ⟨.mk' (fun u => .ofRingEquiv (f := u.1.toRingEquiv) (fixes_constants_and_image_of_pu h u).1) fun _ _ => rfl, fun _ _ => rfl⟩
theorem fixes_map_of_mem_closure_of_pu (h : IsGenericPuncture L C F J M D) (u : ProPGrothendieck.Ge M) {S : Set Ω} (a : ∀ f ∈ S, IsAlgebraic K f) {x : Ω} (m : x ∈ Subfield.closure ((L : Set Ω) ∪ S)) : u.1 (J x) = J x :=
  ringHom_eq_on_closure_union ((u.1 : Ω' →+* Ω').comp J) J (fixes_constants_and_image_of_pu h u).2 (fun f o => show u.1 (J f) = _ by rw [h.2.1 f (a f o), (fixes_constants_and_image_of_pu h u).1]) m
variable [CharZero K]
theorem exists_place_containing_range_of_pu (d : Algebra.trdeg K L = 1) (h : IsGenericPuncture L C F J M D) : ∃ P, IsPlaceTrivialOnConstants F P ∧ P.comap (algebraMap M Ω') ∈ D ∧ ∀ z, J z ∈ P := by
  let k := algebraicClosure K Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero k := algebraRat.charZero _
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have hk : ∀ z : k, J (algebraMap k Ω z) = algebraMap Ω Ω' (algebraMap k Ω z) := fun z => h.2.1 _ (mem_algebraicClosure_iff.1 z.2)
  obtain ⟨-, x, -, ht⟩ := isGenericPuncture_trdeg_and_transcendental h
  have xa : Algebra.IsAlgebraic k⟮x⟯ Ω := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (trdeg_algebraicClosure_eq_one d) _ fun o => ht (h.2.1 _ (o.restrictScalars K) ▸ isAlgebraic_algebraMap _)
  obtain ⟨J', cx, ej⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental (algebraMap k Ω) J hk _ rfl x xa ht
  obtain ⟨φ, i, g⟩ := exists_injective_tensorProduct_ringHom (algebraMap Ω Ω') J hk fun n z li g o => Fintype.linearIndependent_iff.1 (cx.ld n z li) g (Subtype.ext (by simpa [ej, Algebra.smul_def] using o))
  obtain ⟨P, h₀⟩ := exists_valuationSubring_diagonal i g
  have p₀ : IsPlaceTrivialOnConstants F P := (pl_iff_ne_top_and_mem_of_pu h).2 ⟨fun z => (P.mem_nonunits_iff_or.1 (h₀ x).2.2).elim (fun o => ht (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap _)) fun o => o (z ▸ trivial), fun z => (h₀ z).1⟩
  exact ⟨P, p₀, (h.2.2.2.2.2.2 P p₀).2 (.inr fun z _ => P.mem_nonunits_iff.1 (h₀ z).2.2), fun z => (h₀ z).2.1⟩
omit [CharZero K] in
theorem exists_ringEquiv_restrict_fixing_algebraic (d : Algebra.trdeg K L = 1) {I : Ω →+* Ω'} (i : ∀ x, IsAlgebraic K x → I x = algebraMap Ω Ω' x) {y : Ω} (n : Transcendental K y) (γ : Ω' ≃ₐ[Ω] Ω') (f : γ (I y) = I y) :
    ∃ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) ∧ σ y = y ∧ ∀ z, γ (I z) = I (σ z) := by
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField L).trans d) y n
  obtain ⟨σ, h⟩ := exists_algEquiv_restrict_of_fixes_base₂ (A := K⟮y⟯) I γ.toRingEquiv fun a => ringHom_eq_on_adjoin (K := K) (S := {y}) (f := (γ : Ω' →+* Ω').comp I) (g := I)
    (fun c => show γ (I _) = _ by rw [i _ (isAlgebraic_algebraMap c), γ.commutes]) (fun _ e => e ▸ f) a.1 a.2
  exact ⟨σ.toRingEquiv, fun a o => I.injective ((h a).symm.trans (by rw [i a o]; exact γ.commutes a)), I.injective ((h y).symm.trans f), h⟩
variable [IsAlgClosed Ω'] (d : Algebra.trdeg K L = 1) (h : IsGenericPuncture L C F J M D) (v : IsPlaceTrivialOnConstants K V) {I : Ω →+* Ω'} (i : ∀ x, IsAlgebraic K x → I x = algebraMap Ω Ω' x) {y : Ω} {R : ValuationSubring Ω'}
  (g : SurfaceActionWeightCriterion.LiesOverGaussPoint V (I y) R)
include d h v i g
theorem decompositionGroupSection_properties : (∀ a, I a ∈ R) ∧ (∀ z ∈ R, ∃ a, R.valuation (z - I a) < 1) ∧ (∀ σ : Ω ≃+* Ω, (∀ a, IsAlgebraic K a → σ a = a) → σ y = y → ∃ γ : Ω' ≃ₐ[Ω] Ω', SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R ∧ ∀ a, γ (I a) = I (σ a)) ∧
    (∀ z, ∃ S : Set Ω, S.Finite ∧ ∀ γ : Ω' ≃ₐ[Ω] Ω', SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R → (∀ a ∈ S, γ (I a) = I a) → γ z = z) ∧ ∀ R', SurfaceActionWeightCriterion.LiesOverGaussPoint V (I y) R' → ∃ γ : Ω' ≃ₐ[Ω] Ω', γ (I y) = I y ∧ ∀ z, γ z ∈ R' ↔ z ∈ R := by
  let k := algebraicClosure K Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have j : ∀ z : k, I (algebraMap k Ω z) = algebraMap Ω Ω' (algebraMap k Ω z) := fun z => i _ (mem_algebraicClosure_iff.1 z.2)
  have c : ∀ z : k, algebraMap k Ω z ∈ V := fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2)
  have r := exists_valuation_sub_algebraicClosure_lt_one d v
  have ht := SurfaceActionWeightCriterion.transcendental_of_liesOverGaussPoint g
  have : Algebra.IsAlgebraic k⟮y⟯ Ω := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (trdeg_algebraicClosure_eq_one d) _ fun o => ht (i _ (o.restrictScalars K) ▸ isAlgebraic_algebraMap _)
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one (isGenericPuncture_trdeg_and_transcendental h).1 _ ht
  exact ⟨mem_of_isAlgebraic_over_adjoin c j g, (residue_surjective_and_exists_lift c r j g).1, fun σ a b => (residue_surjective_and_exists_lift c r j g).2 (.ofRingEquiv (f := σ) fun z => ringHom_eq_on_adjoin (K := k) (S := {y}) (f := σ) (g := .id _)
    (fun c => a _ (mem_algebraicClosure_iff.1 c.2)) (fun _ e => e ▸ b) z.1 z.2), exists_finite_fixes_of_kp c r j g, fun _ => exists_algEquiv_conj_of_gs c r j g⟩
theorem exists_decomposition_group_section (N : IntermediateField K Ω) [Algebra.IsAlgebraic N Ω] (a : ∀ s : ProPGrothendieck.Ge N, s.1 y = y) (b : ∀ γ : Ω' ≃ₐ[Ω] Ω', SurfaceActionWeightCriterion.PreservesValuationSubring₃ γ R → (∀ f ∈ N, γ (I f) = I f) → ∀ f ∈ L, γ (J f) = J f)
    (c : ∀ u : ProPGrothendieck.Ge M, ∀ f ∈ N, u.1 (I f) = I f) : ∃ j : ProPGrothendieck.Ge N →* ProPGrothendieck.Ge M, (∀ s, SurfaceActionWeightCriterion.PreservesValuationSubring₃ (j s).1 R ∧ ∀ z, (j s).1 (I z) = I (s.1 z)) ∧ (∀ u : ProPGrothendieck.Ge M, SurfaceActionWeightCriterion.PreservesValuationSubring₃ u.1 R → ∃ s, j s = u) ∧
      (∀ U : Subgroup (ProPGrothendieck.Ge M), IsOpen (U : Set (ProPGrothendieck.Ge M)) → IsOpen (U.comap j : Set (ProPGrothendieck.Ge N))) ∧
      ∀ V₀, IsPlaceTrivialOnConstants K V₀ → ∃ W < R, (∀ z, I z ∈ W ↔ z ∈ V₀) ∧ W.comap (algebraMap Ω Ω') = V ∧ ∀ s, SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 V₀ → SurfaceActionWeightCriterion.PreservesValuationSubring₃ (j s).1 W := by
  classical
  obtain ⟨a1, a2, a3, a4, -⟩ := decompositionGroupSection_properties d h v i g
  obtain ⟨ε, e⟩ := exists_monoidHom_algEquiv_of_pu h
  have := h.2.2.2.2.1
  have ex : ∀ s : ProPGrothendieck.Ge N, ∃ u : ProPGrothendieck.Ge M, SurfaceActionWeightCriterion.PreservesValuationSubring₃ u.1 R ∧ ∀ z, u.1 (I z) = I (s.1 z) := fun s => by
    obtain ⟨γ, k, f⟩ := a3 s.1.toRingEquiv ((hs_mem _).1 s.2) (a s)
    obtain ⟨u, e⟩ := exists_geometric_eq_of_genericPuncture h γ.toRingEquiv γ.commutes (b γ k fun z m => (f z).trans (congrArg I (s.1.commutes ⟨z, m⟩)))
    exact ⟨u, fun z => e z ▸ k z, fun z => (e _).trans (f z)⟩
  choose j j1 j2 using ex
  choose S S1 S2 using a4
  have un : ∀ s (u : ProPGrothendieck.Ge M), SurfaceActionWeightCriterion.PreservesValuationSubring₃ u.1 R → (∀ z, u.1 (I z) = I (s.1 z)) → j s = u := fun s u k f => Subtype.ext (AlgEquiv.ext fun z => by
    have := S2 z (ε (u⁻¹ * j s)) (fun w => by rw [e, ← k]; exact (u.1.apply_symm_apply _).symm ▸ j1 s w) fun w _ => by rw [e]; exact u.1.symm_apply_eq.2 ((j2 s w).trans (f w).symm)
    rw [e] at this
    exact u.1.symm_apply_eq.1 this)
  refine ⟨.mk' j fun s t => un _ _ (fun z => (j1 s _).trans (j1 t z)) fun z => (congrArg (j s).1 (j2 t z)).trans (j2 s _), fun s => ⟨j1 s, j2 s⟩, fun u k => ?_, fun U o => ?_, fun V₀ p => ?_⟩
  · obtain ⟨σ, f⟩ := exists_algEquiv_restrict_of_fixes_base₂ (A := N) I u.1.toRingEquiv fun z => c u _ z.2
    exact ⟨⟨σ, (hs_mem _).2 fun z o => I.injective ((f z).symm.trans (by rw [i z o]; exact (fixes_constants_and_image_of_pu h u).1 z))⟩, un _ _ k f⟩
  · obtain ⟨A, f⟩ := (isOpen_subgroup_iff_exists_finset_fixing U).1 o
    refine (isOpen_subgroup_iff_exists_finset_fixing _).2 ⟨A.biUnion fun z => (S1 z).toFinset, fun s m => f _ fun z o => (e _ z).symm.trans (S2 z _ (fun w => by rw [e]; exact j1 s w) fun w q => ?_)⟩
    exact (e _ _).trans ((j2 s w).trans (congrArg I (m w (Finset.mem_biUnion.2 ⟨z, o, by simpa using q⟩))))
  · obtain ⟨b1, b2⟩ := le_of_comap_le_and_exists_comap_eq a1 a2
    obtain ⟨W, w, f⟩ := b2 V₀
    refine ⟨W, w.lt_of_ne fun o => p.1 (top_unique fun z _ => (f z).1 (o ▸ a1 z)), f, SetLike.ext fun z => ⟨fun m => (g.1 z).1 (w m), fun m => ?_⟩, fun s k z => ?_⟩
    · obtain ⟨⟨t, o⟩, q⟩ := exists_valuation_sub_algebraicClosure_lt_one d v z m
      replace q : V.valuation (z - t) < 1 := q
      replace o := mem_algebraicClosure_iff.1 o
      have := add_mem (mem_valuationSubring_of_valuation_le_one (valuation_lt_one_of_subring_le w ((SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_mem_iff₂ g.1 _).2 q)).le) (i t o ▸ (f t).2 (p.2 t o))
      rwa [← map_add, sub_add_cancel] at this
    · have q : W.comap ((j s).1 : Ω' →+* Ω') ≤ R := fun z m => (j1 s z).1 (w m)
      have r : ∀ z, I z ∈ W.comap ((j s).1 : Ω' →+* Ω') ↔ I z ∈ W := fun z => show (j s).1 (I z) ∈ W ↔ I z ∈ W by rw [j2, f, f, k]
      exact ⟨fun m => b1 _ q _ w (fun z => (r z).1) m, fun m => b1 _ w _ q (fun z => (r z).2) m⟩
end ProPGrothendieck.HyperbolicCurves
