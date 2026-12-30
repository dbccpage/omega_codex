import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₃ {V : ValuationSubring Ω} {z : Ω} : V.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ V := by
  rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or]
theorem comap_valuation_lt_one_iff₇ {K : Type} [Field K] (f : K →+* Ω) {V : ValuationSubring Ω} {z : K} : (V.comap f).valuation z < 1 ↔ V.valuation (f z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₃, valuation_lt_one_iff_eq_zero_or_inv_not_mem₃, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem isIntegral_subring_of_algebraMap_mem {R S : Type} [CommRing R] [Algebra R Ω] [SetLike S Ω] [SubringClass S Ω] (M : S) (h : ∀ r, algebraMap R Ω r ∈ M) {z : Ω} (i : IsIntegral R z) : IsIntegral M z :=
  i.map_of_comp_eq ((algebraMap R Ω).codRestrict M h) (.id Ω) rfl
theorem mem_valuationSubring_of_isIntegral₅ {R : Type} [CommRing R] [Algebra R Ω] (V : ValuationSubring Ω) (h : ∀ r, algebraMap R Ω r ∈ V) {z : Ω} (i : IsIntegral R z) : z ∈ V := by
  obtain ⟨w, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 (isIntegral_subring_of_algebraMap_mem V h i)
  exact w.2
theorem isAlgebraic_adjoin_of_transcendental₃ {t z : Ω} (ht : Transcendental κ t) (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) (hz : Transcendental κ z) : Algebra.IsAlgebraic κ⟮z⟯ Ω := by
  have d : IsTranscendenceBasis κ ![t] := (show AlgebraicIndependent κ ![t] from algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 (by rwa [Matrix.range_cons_empty]))
  have i : AlgebraicIndependent κ ![z] := algebraicIndependent_unique_type_iff.2 hz
  have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite d.cardinalMk_eq_trdeg.ge).isAlgebraic_field
  rwa [Matrix.range_cons_empty] at b
theorem isAlgebraic_of_generator_mem {t : Ω} (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) {F : IntermediateField κ Ω} (m : t ∈ F) : Algebra.IsAlgebraic F Ω :=
  ⟨fun z => (isIntegral_subring_of_algebraMap_mem (R := κ⟮t⟯) F (fun r => adjoin_simple_le_iff.2 m r.2) (Algebra.IsIntegral.isIntegral z)).isAlgebraic⟩
theorem isGalois_of_generator_mem [CharZero κ] [IsAlgClosed Ω] {t : Ω} (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) {F : IntermediateField κ Ω} (m : t ∈ F) : IsGalois F Ω :=
  have := isAlgebraic_of_generator_mem al m
  isGalois_of_isAlgClosed_of_charZero F
theorem exists_place_pole_of_transcendental {t : Ω} (ht : Transcendental κ t) : ∃ V : ValuationSubring Ω, ReductionFieldCondition κ V ∧ t ∉ V := by
  have : IsIntegrallyClosedIn (integralClosure κ Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure κ Ω) Ω)
  obtain ⟨V, a, b⟩ := (integralClosure κ Ω).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := t) fun m => ht (IsIntegral.isAlgebraic m)
  exact ⟨V, fun c => a (isIntegral_algebraMap (x := c)), b⟩
theorem exists_const_valuation_sub_lt_one₈ [IsAlgClosed κ] {t : Ω} (ht : Transcendental κ t) (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) {V : ValuationSubring Ω} (c : ReductionFieldCondition κ V) (n : V ≠ ⊤) {z : Ω} (m : z ∈ V) :
    ∃ u, V.valuation (z - algebraMap κ Ω u) < 1 := by
  by_contra o
  simp only [not_exists, valuation_lt_one_iff_eq_zero_or_inv_not_mem₃, not_or, not_not] at o
  have := isAlgebraic_adjoin_of_transcendental₃ ht al (z := z) fun a => by
    obtain ⟨u, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    exact (o u).1 (sub_eq_zero.2 e.symm)
  let M : Submonoid Ω := ⟨⟨{z | z ∈ V ∧ z⁻¹ ∈ V}, fun a b => ⟨mul_mem a.1 b.1, mul_inv (α := Ω) _ _ ▸ mul_mem a.2 b.2⟩⟩, one_mem _, by simp⟩
  have e : ∀ q : Polynomial κ, Polynomial.aeval z q ∈ M := fun q => by
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
    refine mul_mem ⟨by simpa using c _, by simpa using c q.leadingCoeff⁻¹⟩ (multiset_prod_mem _ fun z h => ?_)
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 h
    exact ⟨by simpa using sub_mem m (c u), by simpa using (o u).2⟩
  refine n (eq_top_iff.2 fun w _ => mem_valuationSubring_of_isIntegral₅ (R := κ⟮z⟯) V (fun a => ?_) (Algebra.IsIntegral.isIntegral w))
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff _ _).1 a.2
  change a.1 ∈ V
  rw [h, div_eq_mul_inv]; exact mul_mem (e r).1 (e s).2
theorem isInertiaOfPlace_of_fixes_constants [IsAlgClosed κ] {t : Ω} (ht : Transcendental κ t) (al : Algebra.IsAlgebraic κ⟮t⟯ Ω) {V : ValuationSubring Ω} (c : ReductionFieldCondition κ V) (n : V ≠ ⊤) (τ : Ω ≃+* Ω)
    (f : ∀ u, τ (algebraMap κ Ω u) = algebraMap κ Ω u) (k : ∀ z ∈ V, τ z ∈ V) : IsInertiaOfPlace V τ := fun z m => by
  obtain ⟨u, e⟩ := exists_const_valuation_sub_lt_one₈ ht al (V := V.comap (τ : Ω →+* Ω)) (fun u => k _ (c u)) (fun e => n (eq_top_iff.2 fun w _ => by
    have : τ (τ.symm w) ∈ V := (e ▸ trivial : τ.symm w ∈ V.comap (τ : Ω →+* Ω))
    simpa using this)) (k z m)
  have e1 : V.valuation (τ (z - algebraMap κ Ω u)) < 1 := (comap_valuation_lt_one_iff₇ _).1 e
  have e2 : V.valuation (z - algebraMap κ Ω u) < 1 := valuation_lt_one_iff_eq_zero_or_inv_not_mem₃.2 ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₃.1 e).imp_right (mt (k _)))
  rw [map_sub, f] at e1
  simpa using V.valuation.map_sub_lt e1 e2
theorem map_mem_valuationSubring_of_ie {V : ValuationSubring Ω} {τ : Ω → Ω} (h : IsInertiaOfPlace V τ) : ∀ z ∈ V, τ z ∈ V := fun z m => by
  simpa using add_mem ((V.valuation_le_one_iff _).1 (h z m).le) m
theorem exists_conj_valuationSubring_of_eq_on_subfield {F : Type} [Field F] [Algebra F Ω] [IsGalois F Ω] (M : IntermediateField F Ω) {V W : ValuationSubring Ω} (e : ∀ z ∈ M, z ∈ V ↔ z ∈ W) :
    ∃ δ : Ω ≃ₐ[F] Ω, (∀ z ∈ M, δ z = z) ∧ ∀ z, δ z ∈ W ↔ z ∈ V := by
  obtain ⟨δ, a, rfl⟩ := SenTheoryCharts.exists_fixing_smul_valuationSubring_eq M V W e
  exact ⟨δ, a, fun _ => ValuationSubring.smul_mem_pointwise_smul_iff (g := δ)⟩
theorem exists_conj_places_of_agree_on_unramifiedTwoExtension (F : IntermediateField κ Ω) [IsGalois F Ω] (A : Set Ω) {V W : ValuationSubring Ω} (e : ∀ z ∈ MaximalUnramifiedTwoExtension F A, z ∈ V ↔ z ∈ W) :
    ∃ δ : Ω ≃ₐ[F] Ω, (∀ z ∈ MaximalUnramifiedTwoExtension F A, δ z = z) ∧ ∀ z, δ z ∈ W ↔ z ∈ V := exists_conj_valuationSubring_of_eq_on_subfield _ e
theorem fixed_on_adjoin_of_fixed {S : Set Ω} (g : Ω ≃+* Ω) (a : ∀ c, g (algebraMap κ Ω c) = algebraMap κ Ω c) (b : ∀ z ∈ S, g z = z) : ∀ z ∈ adjoin κ S, g z = z :=
  fun _ m => (adjoin_le_iff (T := ((g : Ω →+* Ω).eqLocusField (.id Ω)).toIntermediateField a).2 b) m
theorem isAlgClosed_algebraicClosure_subfield [IsAlgClosed Ω] : IsAlgClosed (algebraicClosure κ Ω) := IsAlgClosure.isAlgClosed κ
theorem transcendental_algebraicClosure_of_transcendental {x : Ω} (t : Transcendental κ x) : Transcendental (algebraicClosure κ Ω) x := t.extendScalars _
theorem isAlgebraic_of_isIntegral_algebraicClosure {z : Ω} (h : IsIntegral (algebraicClosure κ Ω) z) : IsAlgebraic κ z := (isIntegral_trans z h).isAlgebraic
theorem transcendental_and_isAlgebraic_adjoin_of_weierstrass {x y : Ω} {a b : ℤ} (t : Transcendental κ x) (al : Algebra.IsAlgebraic κ⟮x, y⟯ Ω) (e : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    Transcendental (algebraicClosure κ Ω) x ∧ Algebra.IsAlgebraic (algebraicClosure κ Ω)⟮x⟯ Ω := by
  refine ⟨transcendental_algebraicClosure_of_transcendental t, ⟨fun z => ?_⟩⟩
  let M := algebraicClosure (algebraicClosure κ Ω)⟮x⟯ Ω
  have m : x ∈ M := M.algebraMap_mem ⟨x, mem_adjoin_simple_self _ x⟩
  have n : y ∈ M := IsIntegral.of_pow two_pos (show y ^ 2 ∈ M from e ▸ mul_mem m (add_mem (add_mem (pow_mem m 2) (mul_mem (intCast_mem M a) m)) (intCast_mem M b)))
  have l : κ⟮x, y⟯ ≤ (M.restrictScalars (algebraicClosure κ Ω)).restrictScalars κ := adjoin_le_iff.2 (by rintro _ (rfl | rfl) <;> assumption)
  exact isAlgebraic_of_isIntegral_algebraicClosure (isIntegral_subring_of_algebraMap_mem (R := κ⟮x, y⟯) M (fun r => l r.2) (Algebra.IsIntegral.isIntegral z))
theorem exists_algEquiv_coe_eq_of_fixes (F : IntermediateField κ Ω) (τ : Ω ≃+* Ω) (h : ∀ z ∈ F, τ z = z) : ∃ δ : Ω ≃ₐ[F] Ω, ⇑δ = τ :=
  ⟨.ofRingEquiv (f := τ) fun z => h z z.2, rfl⟩
theorem commutesWithGaloisGroupOn_mono {F F' : IntermediateField κ Ω} (le : F ≤ F') {τ : Ω → Ω} {T : Set Ω} (h : CommutesWithGaloisGroupOn F τ T) : CommutesWithGaloisGroupOn F' τ T := fun δ => by
  obtain ⟨ε, e⟩ := exists_algEquiv_coe_eq_of_fixes F δ.toRingEquiv fun z m => δ.commutes ⟨z, le m⟩
  have := h ε
  rwa [e] at this
end
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {x y : Ω}
theorem galois_fixes_generators (γ : AuxiliaryObject₇ x y) : γ x = x ∧ γ y = y := ⟨γ.commutes ⟨x, subset_adjoin _ _ (by simp)⟩, γ.commutes ⟨y, subset_adjoin _ _ (by simp)⟩⟩
theorem exists_ga_coe_eq (τ : Ω ≃+* Ω) (a : τ x = x) (b : τ y = y) : ∃ γ : AuxiliaryObject₇ x y, ⇑γ = τ :=
  exists_algEquiv_coe_eq_of_fixes _ τ (fixed_on_adjoin_of_fixed τ (τ : Ω →+* Ω).map_rat_algebraMap (by rintro _ (rfl | rfl) <;> assumption))
theorem mem_geometricGalois_iff_fixes_algebraicClosure (γ : AuxiliaryObject₇ x y) : γ ∈ Ge ℚ⟮x, y⟯ ↔ ∀ c, γ (algebraMap (algebraicClosure ℚ Ω) Ω c) = algebraMap (algebraicClosure ℚ Ω) Ω c :=
  (mem_Ge_iff_fixes_algebraic _ γ).trans ⟨fun h c => h _ (mem_algebraicClosure_iff.1 c.2), fun h z a => h ⟨z, mem_algebraicClosure_iff.2 a⟩⟩
theorem exists_geometricGalois_coe_eq_of_fixes {F : IntermediateField (algebraicClosure ℚ Ω) Ω} (δ : Ω ≃ₐ[F] Ω) (a : δ x = x) (b : δ y = y) : ∃ γ ∈ Ge ℚ⟮x, y⟯, ⇑γ = δ := by
  obtain ⟨γ, e⟩ := exists_ga_coe_eq δ.toRingEquiv a b
  exact ⟨γ, (mem_geometricGalois_iff_fixes_algebraicClosure γ).2 fun c => by rw [e]; exact δ.commutes ⟨_, F.algebraMap_mem c⟩, e⟩
theorem exists_geometricGalois_coe_eq_of_mem {F : IntermediateField (algebraicClosure ℚ Ω) Ω} (a : x ∈ F) (b : y ∈ F) (δ : Ω ≃ₐ[F] Ω) : ∃ γ ∈ Ge ℚ⟮x, y⟯, ⇑γ = δ :=
  exists_geometricGalois_coe_eq_of_fixes δ (δ.commutes ⟨x, a⟩) (δ.commutes ⟨y, b⟩)
theorem ga_image_range_algebraicClosure (γ : AuxiliaryObject₇ x y) : γ '' Set.range (algebraMap (algebraicClosure ℚ Ω) Ω) = Set.range (algebraMap (algebraicClosure ℚ Ω) Ω) := by
  have h : ∀ (γ : AuxiliaryObject₇ x y) (c : algebraicClosure ℚ Ω), γ c ∈ Set.range (algebraMap (algebraicClosure ℚ Ω) Ω) := fun γ c =>
    ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply _ γ (mem_algebraicClosure_iff.1 c.2))⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact h γ c
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, h γ.symm c, γ.apply_symm_apply _⟩
theorem pl_rat_iff_ne_top_and_ov {V : ValuationSubring Ω} : IsPlaceTrivialOnConstants ℚ V ↔ V ≠ ⊤ ∧ ReductionFieldCondition (algebraicClosure ℚ Ω) V :=
  and_congr_right' ⟨fun h c => h _ (mem_algebraicClosure_iff.1 c.2), fun h z a => h ⟨z, mem_algebraicClosure_iff.2 a⟩⟩
theorem inv_two_mem_place {V : ValuationSubring Ω} (h : IsPlaceTrivialOnConstants ℚ V) : 2⁻¹ ∈ V := by
  simpa using h.2 _ (isAlgebraic_algebraMap (2⁻¹ : ℚ))
theorem charZero_algebraicClosure_rat : CharZero (algebraicClosure ℚ Ω) := inferInstance
theorem nt_normal : (GeometricProTwoKernel x y).Normal := normal_map_Nu _ _ _
theorem nt_le_ge_adjoin_pair : GeometricProTwoKernel x y ≤ Ge ℚ⟮x, y⟯ := Subgroup.map_subtype_le _
theorem centralizesGeometricGroup_of_mem_geometricProTwoKernel {γ : AuxiliaryObject₇ x y} (h : γ ∈ GeometricProTwoKernel x y) : CentralizesGeometricGroup γ := fun u _ => by
  simpa [mul_assoc] using mul_mem h (nt_normal.conj_mem _ (inv_mem h) u)
theorem zc_mul₂ {γ γ' : AuxiliaryObject₇ x y} (h : CentralizesGeometricGroup γ) (h' : CentralizesGeometricGroup γ') : CentralizesGeometricGroup (γ * γ') := fun u m => by
  simpa [mul_assoc] using mul_mem (nt_normal.conj_mem _ (h' u m) γ) (h u m)
theorem zc_inv₂ {γ : AuxiliaryObject₇ x y} (h : CentralizesGeometricGroup γ) : CentralizesGeometricGroup γ⁻¹ := fun u m => by
  simpa [mul_assoc] using nt_normal.conj_mem _ (inv_mem (h u m)) γ⁻¹
theorem zc_conj₂ {γ : AuxiliaryObject₇ x y} (h : CentralizesGeometricGroup γ) (g : AuxiliaryObject₇ x y) : CentralizesGeometricGroup (g * γ * g⁻¹) := fun u m => by
  simpa [mul_assoc] using nt_normal.conj_mem _ (h _ ((Ge_normal₃ _).conj_mem u m g⁻¹)) g
end
end ProPGrothendieck.ProTwoSectionsEllipticCurve
