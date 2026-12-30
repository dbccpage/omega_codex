import Gln.AnabelianGeometry.CoveringTowers.Example.Hilbert
import Gln.AnabelianGeometry.CoveringTowers.Example.Hyperelliptic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve.Moduli

open Function Polynomial IntermediateField Tower.Example AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
  AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves

variable {K k Ω : Type} [Field K] [Field k] [Field Ω]

theorem exists_stabilizer_eq [Algebra K Ω] [IsGalois K Ω] {H : Subgroup (Ω ≃ₐ[K] Ω)}
    (hH : IsOpen (H : Set (Ω ≃ₐ[K] Ω))) : ∃ θ : Ω, ∀ γ, γ ∈ H ↔ γ θ = θ := by
  obtain ⟨F, rfl⟩ : ∃ F : IntermediateField K Ω, F.fixingSubgroup = H :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite F).1 hH
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K F
  replace hθ := congrArg lift hθ
  rw [lift_adjoin_simple, lift_top] at hθ
  exact ⟨θ, fun γ => ⟨fun h => h θ, fun h x => apply_eq_of_mem_adjoin γ (by simpa) x (hθ.ge x.2)⟩⟩

variable [Algebra K k] [Algebra k[X] Ω] {σ : k ≃ₐ[K] k} {e : Ω ≃+* Ω}

theorem isDecomposition_top (he : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)) :
    Hilbert.IsDecomposition ⊤ σ e := ⟨he, by simp⟩

section Invariants

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]

variable (K) in
theorem semilinear_geometric (γ : Ω ≃ₐ[RatFunc k] Ω) :
    Semilinear ((1 : k ≃ₐ[K] k).toRingEquiv : k →+* k) (γ.toRingEquiv : Ω →+* Ω) :=
  fun p => (apply_algebraMap γ p).trans (congrArg _ Polynomial.map_id.symm)

variable [IsAlgClosure (RatFunc k) Ω] [CharZero K] [IsGalois K k]

omit [CharZero K] in
variable (k) in
theorem trdeg_of_mem [Algebra K Ω] [IsScalarTower K k[X] Ω] (F : IntermediateField K Ω)
    (hF : algebraMap k[X] Ω X ∈ F) : Algebra.trdeg K F = 1 ∧ Algebra.IsAlgebraic F Ω := by
  obtain ⟨one, algebraic⟩ := Hyperelliptic.trdeg_functionField K k (0 : Ω)
  have le : Hyperelliptic.functionField K k (0 : Ω) ≤ F := adjoin_le_iff.2 (Set.pair_subset hF (zero_mem _))
  have : Algebra.IsAlgebraic F Ω :=
    .ringHom_of_comp_eq (inclusion le) (RingHom.id Ω) (inclusion le).injective surjective_id rfl
  have sum := (trdeg_add_eq K F (A := Ω)).trans (trdeg_add_eq K (Hyperelliptic.functionField K k (0 : Ω))).symm
  rw [one, trdeg_eq_zero (A := Ω), trdeg_eq_zero (A := Ω), add_zero, add_zero] at sum
  exact ⟨sum, this⟩

variable (K k) in
theorem finite_conjugates (x : Ω) : Set.Finite
    {z | ∃ (σ : k ≃ₐ[K] k) (e : Ω ≃+* Ω), Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω) ∧ e x = z} := by
  obtain ⟨θ, f, monic, hθ, primitive⟩ := Hilbert.exists_primitive K k {x}
  refine ((finite_setOfPred_isRoot (monic.map (Hilbert.ofPolynomial K k Ω)).ne_zero).biUnion (t := fun y =>
    {z | ∃ e : Ω →+* Ω, e.comp (Hilbert.ofPolynomial K k Ω) = Hilbert.ofPolynomial K k Ω ∧ e θ = y ∧ e x = z})
    fun y _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨e, he, hy, rfl⟩ _ ⟨e', he', hy', rfl⟩
    exact primitive e e' (he.trans he'.symm) (hy.trans hy'.symm) x (by simp)
  · rintro _ ⟨σ, e, he, rfl⟩
    have fixed := (isDecomposition_top he).comp_ofPolynomial
    refine Set.mem_biUnion (x := (e : Ω →+* Ω) θ) ?_ ⟨e, fixed, rfl, rfl⟩
    rw [Set.mem_ofPred_eq, IsRoot, eval_map, ← fixed, ← hom_eval₂, hθ, map_zero]

variable [CharZero k]

variable (K) in
theorem exists_invariants {H : Subgroup (Ω ≃ₐ[RatFunc k] Ω)} (hH : IsOpen (H : Set (Ω ≃ₐ[RatFunc k] Ω)))
    (rigid : ∀ δ, (∀ γ, δ * γ * δ⁻¹ ∈ H ↔ γ ∈ H) → δ ∈ H) :
    ∃ T : Finset Ω, (∀ γ, γ ∈ H ↔ ∀ x ∈ T, γ x = x) ∧ ∀ (σ : k ≃ₐ[K] k) (e : Ω ≃+* Ω)
      (he : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)), (∀ γ, γ ∈ H ↔ he.restrict γ ∈ H) →
      ∀ x ∈ T, e x = x := by
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨θ, hθ⟩ := exists_stabilizer_eq hH
  obtain ⟨I, hI⟩ := ((finite_conjugates K k θ).inter_of_left {z | ∀ γ, γ ∈ H ↔ γ z = z}).exists_finset
  refine ⟨_, fun δ => .trans ⟨fun h z hz => ?_, fun h => rigid δ fun γ => ?_⟩
    (Hilbert.mapsTo_iff_coeffs (δ : Ω →+* Ω) I),
    fun σ e he h => (Hilbert.mapsTo_iff_coeffs (e : Ω →+* Ω) I).1 fun z hz => ?_⟩
  · simpa [(((hI z).1 hz).2 δ).1 h]
  · rw [((hI _).1 (h θ ((hI θ).2 ⟨⟨1, _, semilinear_geometric K 1, rfl⟩, hθ⟩))).2, hθ γ]
    simp
  · obtain ⟨⟨σ', e', he', rfl⟩, hz⟩ := (hI z).1 hz
    refine (hI _).2 ⟨⟨_, _, ((isDecomposition_top he).mul (isDecomposition_top he')).semilinear, rfl⟩, fun γ => ?_⟩
    rw [h, hz, ← he.apply_restrict, (e : Ω →+* Ω).injective.eq_iff]

variable [IsAlgClosed k]

variable (K k) in
theorem exists_finset_lift (T : Finset Ω) : ∃ s : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ c ∈ s, σ c = c) →
    ∃ e : Ω ≃+* Ω, Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω) ∧ ∀ x ∈ T, e x = x := by
  classical
  have : IsGalois (RatFunc k) Ω := {}
  obtain ⟨θ, f, monic, hθ, primitive⟩ := Hilbert.exists_primitive K k T
  have integral : IsIntegral k[X] θ := ⟨f.map (mapRingHom (algebraMap K k)), monic.map _, (eval₂_map ..).trans hθ⟩
  refine ⟨(minpoly k[X] θ).coeffs.biUnion coeffs, fun σ hσ => ?_⟩
  obtain ⟨e, he⟩ := Line.exists_semilinear_equiv Ω σ.toRingEquiv
  have fixed {R : Type} [CommRing R] (φ : R →+* R) (P : R[X]) (h : ∀ c ∈ P.coeffs, φ c = c) : P.map φ = P := by
    ext n
    by_cases hn : P.coeff n = 0
    · simp [hn]
    · rw [coeff_map, h _ (coeff_mem_coeffs hn)]
  have root := map_aeval_eq_aeval_map (φ := mapRingHom (σ.toRingEquiv : k →+* k)) (ψ := (e : Ω →+* Ω))
    (RingHom.ext fun p => (he p).symm) (minpoly k[X] θ) θ
  rw [minpoly.aeval, map_zero,
    fixed _ _ fun p hp => fixed _ p fun c hc => hσ c (Finset.mem_biUnion.2 ⟨p, hp, hc⟩)] at root
  obtain ⟨γ, hγ⟩ := minpoly.exists_algEquiv_of_root (K := RatFunc k) (x := (e : Ω →+* Ω) θ)
    (Algebra.IsAlgebraic.isAlgebraic θ)
    (by rw [minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) integral, aeval_map_algebraMap, root])
  have h := (isDecomposition_top (semilinear_geometric K γ)).mul (isDecomposition_top he)
  exact ⟨_, h.semilinear, primitive _ (.id Ω) h.comp_ofPolynomial hγ⟩

end Invariants

variable [Algebra K Ω] {T : Finset Ω}

variable (K k T) in
def functionField : IntermediateField K Ω := adjoin K (insert (algebraMap k[X] Ω X) T)

theorem apply_eq_of_mem_functionField [IsScalarTower K k[X] Ω]
    (he : Semilinear (σ.toRingEquiv : k →+* k) (e : Ω →+* Ω)) (hT : ∀ x ∈ T, e x = x) :
    ∀ x ∈ functionField K k T, e x = x :=
  apply_eq_of_mem_adjoin (F := K) (.ofRingEquiv (f := e) fun a => by
    simpa [IsScalarTower.algebraMap_apply K k[X] Ω] using he (C (algebraMap K k a)))
    (Set.forall_mem_insert.2 ⟨by simpa using he X, hT⟩)

variable (K k T) [Algebra k Ω] [IsScalarTower K k Ω]

def constantField : IntermediateField K k := (functionField K k T).comap (IsScalarTower.toAlgHom K k Ω)

def overConstants : IntermediateField (constantField K k T) Ω :=
  (functionField K k T).toSubfield.toIntermediateField fun x => x.2

theorem fg_overConstants : (overConstants K k T).FG :=
  .of_restrictScalars (K := K) <| show (functionField K k T).FG from fg_adjoin_of_finite (T.finite_toSet.insert _)

theorem algebraicClosure_overConstants [IsAlgClosed k] :
    algebraicClosure (constantField K k T) (overConstants K k T) = ⊥ := by
  refine eq_bot_iff.2 fun ⟨x, mem⟩ hx => ?_
  obtain ⟨a, rfl : algebraMap k Ω a = x⟩ := (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)).isIntegral
    |>.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) (IsScalarTower.toAlgHom _ k Ω)
  exact mem_bot.2 ⟨⟨a, mem⟩, rfl⟩

variable [IsScalarTower k k[X] Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]
  [IsAlgClosure (RatFunc k) Ω] [IsGalois K k] [IsAlgClosed k]

theorem finiteDimensional_constantField [CharZero K] [CharZero k] [IsScalarTower K k[X] Ω] :
    FiniteDimensional K (constantField K k T) := by
  obtain ⟨s, hs⟩ := exists_finset_lift K k T
  refine (InfiniteGalois.isOpen_iff_finite _).1 <| Subgroup.isOpen_of_mem_nhds _ <|
    (s.eventually_all.2 fun c _ => (AnabelianReciprocityLaw.Layers.Places.isLocallyConstant_apply (F := K) c).eventually_eq 1).mono
      fun σ hσ c => (algebraMap k Ω).injective ?_
  obtain ⟨e, he, hT⟩ := hs σ hσ
  refine .trans ?_ (apply_eq_of_mem_functionField he hT (algebraMap k Ω c) c.2)
  simpa [IsScalarTower.algebraMap_apply k k[X] Ω] using (he (C c.1)).symm

variable [IsAlgClosed Ω]

abbrev curve : AnabelianReciprocityLaw.FieldCurve (constantField K k T) where
  Ω := Ω
  F := overConstants K k T
  fg := fg_overConstants K k T
  trdeg := (trdeg_of_mem k (overConstants K k T) (subset_adjoin K _ (.inl rfl))).1
  constants := algebraicClosure_overConstants K k T
  algebraic := (trdeg_of_mem k (overConstants K k T) (subset_adjoin K _ (.inl rfl))).2
  cusps := ∅
  finite := Set.finite_empty

theorem isProjection : IsProjection (Y := curve K k T) (Hyperelliptic.constants _ k Ω) :=
  ⟨fun _ => rfl, subset_adjoin K _ (.inl rfl)⟩

theorem mem_range_toLine [IsScalarTower K k[X] Ω] (γ : Ω ≃ₐ[RatFunc k] Ω) :
    γ ∈ (isProjection K k T).toLine.range ↔ ∀ x ∈ T, γ x = x :=
  ⟨fun ⟨s, hs⟩ x hx => hs ▸ s.1.commutes ⟨x, subset_adjoin K _ (.inr hx)⟩, fun h =>
    ⟨⟨.ofRingEquiv (f := γ.toRingEquiv) fun x => apply_eq_of_mem_functionField (semilinear_geometric K γ) h x x.2,
      ((curve K k T).mem_geometric _).2 <| (forall_isAlgebraic (Y := curve K k T) (Hyperelliptic.constants _ k Ω)).2
        fun a => apply_algebraMap γ (C a)⟩, rfl⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve.Moduli
